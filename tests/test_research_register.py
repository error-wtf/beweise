"""Gegenproben für das Register-Tor (tools/build_research_register.py): die echten Daten bestehen, und jede
Abweichung, die das Tor verspricht zu erkennen, wird abgewiesen (veränderter Quelltext, geänderte Modulliste,
unregistrierte Lean-Datei, unvollständiger Lauf, grünes Tor, veränderte oder widersprüchliche Rohbelege,
unaufgelöste Axiom-Abfrage, veraltete Zählung und Seiten)."""
import importlib.util
import json
import shutil
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('build_research_register', ROOT / 'tools/build_research_register.py')
assert spec is not None and spec.loader is not None
reg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reg)


def kopie(wert):
    return json.loads(json.dumps(wert))


class ResearchRegisterTests(unittest.TestCase):
    def setUp(self):
        self.liste = reg.load_liste()
        self.receipt = reg.load_receipt()

    def test_real_data_pass(self):
        reg.verify_receipt(self.receipt, self.liste)
        reg.verify_sources(self.receipt['module'])
        reg.verify_coverage(self.liste, self.receipt)
        belege, namen = reg.verify_evidence(self.receipt)
        self.assertGreater(belege, 0)
        self.assertGreater(len(namen), 0)
        reg.verify_queries(self.receipt, namen)
        self.assertGreater(reg.verify_provenanz(self.receipt), 0)
        reg.verify_marker(self.receipt['zahlen'])
        self.assertEqual(reg.OUTPUT.read_text(encoding='utf-8'), reg.render(self.receipt, self.liste))
        self.assertEqual(reg.SAETZE.read_text(encoding='utf-8'), reg.render_saetze(namen, self.liste, self.receipt))
        self.assertEqual(reg.INDEX.read_text(encoding='utf-8'), reg.render_index(namen, self.receipt))

    def test_tampered_source_hash_rejected(self):
        rows = kopie(self.receipt['module'])
        rows[0]['source_sha256'] = ('0' if rows[0]['source_sha256'][0] != '0' else '1') + rows[0]['source_sha256'][1:]
        with self.assertRaisesRegex(SystemExit, 'source bytes differ from receipt'):
            reg.verify_sources(rows)

    def test_missing_source_rejected(self):
        rows = kopie(self.receipt['module'])
        rows[0]['pfad'] = 'forschung/nirgendwo.lean'
        with self.assertRaisesRegex(SystemExit, 'source missing'):
            reg.verify_sources(rows)

    def test_module_list_changed_after_replay_rejected(self):
        with self.assertRaisesRegex(SystemExit, 'module.json changed after the replay'):
            reg.verify_receipt(self.receipt, self.liste, '0' * 64)

    def test_replay_list_drift_rejected(self):
        liste = kopie(self.liste)
        liste['gruppen'][0]['module'].append('Nirgendwo')
        with self.assertRaisesRegex(SystemExit, 'replay/list drift'):
            reg.verify_receipt(self.receipt, liste)
        receipt = kopie(self.receipt)
        receipt['module'].pop()
        with self.assertRaisesRegex(SystemExit, 'replay/list drift'):
            reg.verify_receipt(receipt, self.liste)

    def test_role_drift_rejected(self):
        receipt = kopie(self.receipt)
        naechster = next(r for r in receipt['module'] if r['rolle'] == 'forschung')
        naechster['rolle'] = 'ausgenommen'
        with self.assertRaisesRegex(SystemExit, 'replay/list drift'):
            reg.verify_receipt(receipt, self.liste)

    def test_incomplete_or_failed_replay_rejected(self):
        for aenderung, meldung in ((lambda r: r.update(status='FEHLGESCHLAGEN'), 'not complete'),
                                   (lambda r: r.update(fehlgeschlagen=['RH/Exclusion']), 'failed modules'),
                                   (lambda r: r['negativkontrollen'].update(sorry_rot=False), 'negative controls')):
            receipt = kopie(self.receipt)
            aenderung(receipt)
            with self.assertRaisesRegex(SystemExit, meldung):
                reg.verify_receipt(receipt, self.liste)

    def test_green_gate_rejected(self):
        receipt = kopie(self.receipt)
        tor = next(r for r in receipt['module'] if r['rolle'] == 'tor')
        tor.update(status='STRENG_NANODA')
        with self.assertRaisesRegex(SystemExit, 'not in an allowed state'):
            reg.verify_receipt(receipt, self.liste)

    def test_unregistered_lean_file_rejected(self):
        # eine eigene Datei in einer unbeschränkten Quellwurzel ihrer Gruppe (in beschränkten Wurzeln gilt nur das `nur`-Verzeichnis)
        wurzeln = {g['id']: [q['wurzel'] for q in g['quellen'] if not q.get('nur') and not q.get('ohne')] for g in self.liste['gruppen']}
        eigene = next(r['pfad'] for r in self.receipt['module'] if not r['pfad'].startswith('forschung/')
                      and any(r['pfad'].startswith(w + '/') for w in wurzeln.get(r['gruppe'], [])))
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            for row in self.receipt['module']:
                ziel = base / row['pfad']
                ziel.parent.mkdir(parents=True, exist_ok=True)
                ziel.write_text('x')
            # Die Quellwurzeln der Liste müssen vorhanden sein: Seit dem 11.12.2026 führen manche Gruppen nur noch Fassungen,
            # deren Quelle unter forschung/fassungen-korrigiert/ liegt; ihre Wurzel unter eigen/ wäre in der Kopie leer.
            for g in self.liste['gruppen']:
                for q in g['quellen']:
                    (base / q['wurzel']).mkdir(parents=True, exist_ok=True)
            reg.verify_coverage(self.liste, self.receipt, base)
            for pfad in ('forschung/Unregistriert.lean', (Path(eigene).parent / 'Unregistriert.lean').as_posix()):
                # unregistered under forschung/ and, equally, in an own source root under eigen/
                (base / pfad).write_text('theorem luecke : False := by sorry\n')
                with self.assertRaisesRegex(SystemExit, 'unregistered Lean file'):
                    reg.verify_coverage(self.liste, self.receipt, base)
                (base / pfad).unlink()
            (base / eigene).unlink()
            with self.assertRaisesRegex(SystemExit, 'listed Lean file outside'):
                reg.verify_coverage(self.liste, self.receipt, base)

    def test_proof_attempt_logs_are_bound_to_their_sources(self):
        """Beweisversuche: Das Protokoll eines Versuchs muss zum Stand seiner Datei passen und jedes erfolgreich
        übersetzte Mitmodul desselben Ordners mit seinem Stand nennen; ein älteres Protokoll ist kein Beleg."""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / reg.VERSUCHE / 'T99'
            d.mkdir(parents=True)
            (d / 'A.lean').write_text('theorem a : True := by trivial\n', encoding='utf-8')
            (d / 'B.lean').write_text('import T99.A\ntheorem b : True := by trivial\n', encoding='utf-8')
            pfade = {reg.VERSUCHE + 'T99/A.lean': 0, reg.VERSUCHE + 'T99/B.lean': 0}

            def protokoll(name, zeilen):
                (d / f'{name}.compile.log').write_text('\n'.join(zeilen) + '\n', encoding='utf-8')

            def stand(name):
                return reg.sha((d / f'{name}.lean').read_bytes())

            protokoll('A', [f'QUELLE {stand("A")}', 'ENDE 0'])
            self.assertEqual(reg.beweisversuche(tmp), {**pfade, reg.VERSUCHE + 'T99/B.lean': None})
            protokoll('B', [f'QUELLE {stand("B")}', f'MITMODUL A {stand("A")}', 'ENDE 0'])
            with self.assertRaisesRegex(SystemExit, 'does not reflect sibling module B'):
                reg.beweisversuche(tmp)                                    # A ist älter als der Bau von B
            protokoll('A', [f'QUELLE {stand("A")}', f'MITMODUL B {stand("B")}', 'ENDE 0'])
            self.assertEqual(reg.beweisversuche(tmp), pfade)
            protokoll('B', [f'QUELLE {stand("B")}', 'ENDE 0'])              # A ist übersetzt, aber nicht genannt
            with self.assertRaisesRegex(SystemExit, 'does not reflect sibling module A'):
                reg.beweisversuche(tmp)
            protokoll('B', [f'QUELLE {stand("B")}', f'MITMODUL A {stand("A")}', 'ENDE 0'])
            protokoll('A', ['ENDE 0'])                                     # ohne Quellangabe
            with self.assertRaisesRegex(SystemExit, 'does not match the source'):
                reg.beweisversuche(tmp)
            protokoll('A', [f'QUELLE {stand("A")}', f'MITMODUL B {stand("B")}', 'ENDE 0'])
            (d / 'A.lean').write_text('-- geaendert\ntheorem a : True := by trivial\n', encoding='utf-8')
            with self.assertRaisesRegex(SystemExit, 'does not match the source'):
                reg.beweisversuche(tmp)
            protokoll('A', [f'QUELLE {stand("A")}', f'MITMODUL B {stand("B")}', 'ENDE 0'])   # A neu, B noch alt
            with self.assertRaisesRegex(SystemExit, 'does not reflect sibling module A'):
                reg.beweisversuche(tmp)

    def test_translated_proof_attempts_are_audited_for_axioms(self):
        """Ein übersetzter Beweisversuch gilt erst als geprüft, wenn sein Protokoll kein sorryAx enthält, jede Axiombasis
        aus den erlaubten Axiomen besteht und jeder Satz der Datei eine Axiomzeile hat; gescheiterte Versuche bleiben ungeprüft."""
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / reg.VERSUCHE / 'T98'
            d.mkdir(parents=True)
            erlaubt = ['propext', 'Classical.choice', 'Quot.sound']

            def fall(quelle, protokoll):
                (d / 'A.lean').write_text(quelle, encoding='utf-8')
                (d / 'A.compile.log').write_text(protokoll + '\n', encoding='utf-8')

            pfad = reg.VERSUCHE + 'T98/A.lean'
            fall('namespace T98\ntheorem a : True := by trivial\n/-! kein sorry, kein axiom -/ theorem b : True := by trivial\nend T98\n',
                 "QUELLE x\n'T98.a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'T98.b' does not depend on any axioms\nENDE 0")
            self.assertEqual(reg.versuchsaxiome({pfad: 0}, erlaubt, tmp), {pfad: 2})
            self.assertEqual(reg.versuchsaxiome({pfad: 1, pfad.replace('A.lean', 'B.lean'): None}, erlaubt, tmp), {})
            schlecht = {"QUELLE x\n'T98.a' depends on axioms: [propext, sorryAx]\n'T98.b' does not depend on any axioms\nENDE 0": 'uses sorry',
                        "QUELLE x\n'T98.a' depends on axioms: [propext, Lean.trustCompiler]\n'T98.b' does not depend on any axioms\nENDE 0": 'other axioms',
                        "QUELLE x\n'T98.a' depends on axioms: [propext, Classical.choice, Quot.sound]\nENDE 0": 'without axiom audit line'}
            for protokoll, urteil in schlecht.items():
                fall('theorem a : True := by trivial\ntheorem b : True := by trivial\n', protokoll)
                with self.assertRaisesRegex(SystemExit, urteil):
                    reg.versuchsaxiome({pfad: 0}, erlaubt, tmp)
            fall('theorem a : True := by trivial\ntheorem b : True := by trivial\n',
                 "QUELLE x\n'T98.a' depends on axioms: [propext, Classical.choice, Quot.sound]\n'T98.b' does not depend on any axioms\nENDE 0")
            self.assertIn('2 Sätze in 1 Dateien', '\n'.join(reg.render_versuche({pfad: 0}, erlaubt, tmp)))
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            shutil.copytree(ROOT / 'forschung' / self.receipt['belegverzeichnis'], base / 'forschung' / self.receipt['belegverzeichnis'])
            self.assertGreater(reg.verify_evidence(self.receipt, base)[0], 0)
            zeile = next(r for r in self.receipt['module'] if r.get('theoreme', 0) > 0)
            datei = base / 'forschung' / self.receipt['belegverzeichnis'] / 'typen' / (reg.kennung(zeile['id']) + '.json')
            original = datei.read_bytes()
            datei.write_bytes(original + b' ')
            with self.assertRaisesRegex(SystemExit, 'evidence digest mismatch'):
                reg.verify_evidence(self.receipt, base)
            datei.unlink()
            with self.assertRaisesRegex(SystemExit, 'evidence file missing'):
                reg.verify_evidence(self.receipt, base)
            # Auch eine Typdatei, deren Hash zur Quittung passt, muss zur Quittung passen: ein fremdes Axiom
            # oder ein fehlender Satz wird erkannt.
            receipt = kopie(self.receipt)
            for abweichung, meldung in ((lambda satz: satz[0].update(axioms=['sorryAx']), 'contradicts the receipt'),
                                        (lambda satz: satz.pop(), 'contradicts the receipt')):
                satz = json.loads(original)
                abweichung(satz)
                roh = json.dumps(satz, ensure_ascii=False, indent=1).encode('utf-8')
                datei.write_bytes(roh)
                zeile_re = next(r for r in receipt['module'] if r['id'] == zeile['id'])
                zeile_re['typen_sha256'] = reg.sha(roh)
                with self.assertRaisesRegex(SystemExit, meldung):
                    reg.verify_evidence(receipt, base)

    def test_unresolved_axiom_query_rejected(self):
        _, namen = reg.verify_evidence(self.receipt)
        receipt = kopie(self.receipt)
        zeile = next(r for r in receipt['module'] if r['rolle'] == 'forschung')
        zeile['fremdabfragen'] = zeile.get('fremdabfragen', []) + ['Nirgendwo.satz']
        with self.assertRaisesRegex(SystemExit, 'axiom query not resolved'):
            reg.verify_queries(receipt, namen)
        receipt = kopie(self.receipt)
        zeile = next(r for r in receipt['module'] if r['rolle'] == 'forschung' and r.get('deklarationen'))
        zeile['deklarationen'] = zeile['deklarationen'] + ['Nirgendwo.satz']
        with self.assertRaisesRegex(SystemExit, 'axiom query not resolved'):
            reg.verify_queries(receipt, namen)

    def test_provenance_drift_rejected(self):
        herkunft = json.loads((reg.ROOT / self.liste['herkunft']).read_text(encoding='utf-8'))
        self.assertGreater(reg.verify_provenanz(self.receipt, herkunft=herkunft), 0)
        abweichend = kopie(herkunft)
        im_repo = next(e for e in abweichend['dateien'] if e['fundort'].startswith('Repo'))
        im_repo['sha256_original'] = ('0' if im_repo['sha256_original'][0] != '0' else '1') + im_repo['sha256_original'][1:]
        with self.assertRaisesRegex(SystemExit, 'provenance original mismatch'):
            reg.verify_provenanz(self.receipt, herkunft=abweichend)
        abweichend = kopie(herkunft)
        abweichend['dateien'].append({'repo': 'forschung/nirgendwo.lean', 'original': 'x', 'sha256_original': '0' * 64, 'fundort': 'lokale'})
        abweichend['dateien'].sort(key=lambda e: e['repo'])
        with self.assertRaisesRegex(SystemExit, 'not a replay source'):
            reg.verify_provenanz(self.receipt, herkunft=abweichend)

    def test_stale_theorem_register_rejected_by_content(self):
        _, namen = reg.verify_evidence(self.receipt)
        self.assertNotEqual(reg.render_saetze(namen, self.liste, self.receipt) + '\n', reg.SAETZE.read_text(encoding='utf-8'))

    def test_marker_must_match_receipt(self):
        z = self.receipt['zahlen']
        text = f'x\n<!-- research-register: gruppen={z["gruppen"]} module={z["module"]} deklarationen={z["deklarationen"]} theoreme={z["theoreme"]} -->\n'
        reg.verify_marker(z, text)
        with self.assertRaisesRegex(SystemExit, 'count marker missing'):
            reg.verify_marker(z, 'no marker here')
        for feld in ('gruppen', 'module', 'deklarationen', 'theoreme'):
            abweichend = dict(z)
            abweichend[feld] += 1
            with self.assertRaisesRegex(SystemExit, 'count marker .* differs from receipt'):
                reg.verify_marker(abweichend, text)


if __name__ == '__main__':
    unittest.main()
