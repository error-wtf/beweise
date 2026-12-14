"""Prüfung von tools/check_coverage.py an einer künstlichen Einheit: Aufbau, Zitatprüfung, Auflösung von Lean-Angaben
im echten Typprotokoll des Replays, Widerspruchsfreiheit von Abdeckung und Berichterzeugung."""
import hashlib
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('check_coverage', ROOT / 'tools/check_coverage.py')
cc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cc)


def claim(nr, **a):
    c = {'id': f'DTST-C{nr:03d}', 'art': 'THEOREM', 'fundstelle': {'zeile_von': 1, 'zeile_bis': 1, 'marke': 'Satz'},
         'zitat': 'Für jede reelle Zahl mit 1 + 3q = 0 gilt q = -1/3.', 'aussage': 'Aus 1 + 3q = 0 folgt q = -1/3.',
         'status_mathematik': 'PROVEN_ANALYTIC', 'beleg_mathematik': 'Umformen, Zeile 1.',
         'abdeckung': 'NOT_FORMALIZED', 'lean': [], 'luecke': 'nichts formalisiert.',
         'status_physik': 'NOT_APPLICABLE', 'beleg_physik': '', 'haengt_ab': []}
    c.update(a)
    return c


class CheckCoverageTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.alt = Path(self.tmp.name) / 'abdeckung'
        (self.alt / 'claims').mkdir(parents=True)
        self.alt_alt, cc.ABD = cc.ABD, self.alt
        text = Path(self.tmp.name) / 'text.txt'
        text.write_text('Für jede reelle Zahl mit 1 + 3q = 0 gilt q = -1/3.\nNoch eine Zeile.\n', encoding='utf-8')
        sha = hashlib.sha256(text.read_bytes()).hexdigest()
        self.einheiten = {'DTST': {'titel': 'Testeinheit', 'lean_gruppen': ['SSZ-V17'], 'audit': 'gefordert',
                                   'text': {'pfad': str(text), 'sha256': sha}}}
        (self.alt / 'EINHEITEN.json').write_text(json.dumps(self.einheiten), encoding='utf-8')
        self.index, self.quittung = cc.lean_index()

    def tearDown(self):
        cc.ABD = self.alt_alt
        self.tmp.cleanup()

    def schreibe(self, claims, saetze=None):
        d = {'schema_version': 1, 'einheit': 'DTST', 'titel': 'Testeinheit',
             'quelle': {'text': self.einheiten['DTST']['text']['pfad'], 'sha256': self.einheiten['DTST']['text']['sha256']},
             'auditor': {'roll': 'Auditor'}, 'claims': claims,
             'vollstaendigkeit': {'saetze_gezaehlt': len(claims) if saetze is None else saetze, 'begruendung': 'alles gelesen'}}
        (self.alt / 'claims/DTST.json').write_text(json.dumps(d, ensure_ascii=False), encoding='utf-8')

    def test_herkunft_der_gegenpruefung(self):
        self.schreibe([claim(1)])
        d = cc.pruefe_einheit('DTST', self.einheiten, self.index)
        d['gegenpruefung'] = {'urteile': {'DTST-C001': 'KORRIGIERT'}, 'saetze_uebersehen': [],
                              'gesamteurteil': 'KORRIGIERT'}
        for prefix, ok in [('', True), ('forschung/abdeckung/', True), ('fremd/', False)]:
            with self.subTest(prefix=prefix):
                d['claims'][0]['aenderungen'] = [{'herkunft': prefix + 'gegenpruefung/DTST.json'}]
                text = cc.berichte({'DTST': d}, self.quittung, self.einheiten)['MANUSCRIPT_PROOF_COVERAGE.md']
                self.assertIn('(eingetragen)' if ok else '(noch nicht eingetragen)', text)

    def test_valide_einheit_mit_lean_beleg(self):
        self.schreibe([claim(1, abdeckung='FULLY_FORMALIZED', lean=[
            {'name': 'SSZ.V17.equal_offdiag', 'beziehung': 'EXACT', 'erklaerung': 'gleicher Satz'}], luecke='')])
        d = cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertEqual(d['claims'][0]['verifikation'], 'LEAN_OK')
        self.assertEqual(d['claims'][0]['lean_beleg'][0]['typ'], '∀ (q : ℝ), 1 + 3 * q = 0 → q = -1 / 3')
        ber = cc.berichte({'DTST': d}, self.quittung, self.einheiten)
        self.assertIn('MANUSCRIPT_PROOF_COVERAGE.md', ber)
        self.assertIn('1 geprüften Einheiten', ber['MANUSCRIPT_PROOF_COVERAGE.md'])
        self.assertEqual(len(d['lean_ohne_claim']), len([k for k, t in self.index.items() if t['gruppe'] == 'SSZ-V17' and not cc.hilfssatz(k)]) - 1)
        # Die Coverage-Zeile trägt die Feldliste des Auftrags; Pflichtfelder sind belegt, freiwillige können leer sein.
        z = json.loads(ber['MANUSCRIPT_PROOF_COVERAGE.json'])['aussagen'][0]
        for feld in ('claim_id', 'source_id', 'source_sha256', 'archive_chain', 'version', 'page', 'section', 'equation',
                     'original_statement', 'assumptions', 'domains', 'claim_kind', 'dependencies', 'lean_module', 'lean_name',
                     'elaborated_type', 'semantic_equivalence_evidence', 'differences', 'proof_status', 'lean_status',
                     'nanoda_status', 'physical_status', 'reviewer', 'evidence_paths', 'blockers'):
            self.assertIn(feld, z)
        self.assertEqual((z['claim_id'], z['source_id'], z['proof_status'], z['lean_status']),
                         ('DTST-C001', 'DTST', d['claims'][0]['status_mathematik'], 'LEAN_OK'))
        self.assertEqual(z['lean_name'], 'SSZ.V17.equal_offdiag')
        self.assertEqual(z['archive_chain'], [self.einheiten['DTST']['text']['pfad']])
        self.assertTrue(any(p.endswith('/SSZ-V17__PhaseRelations.json') for p in z['evidence_paths']))
        self.assertIsNone(z['page'])

    def test_zitat_muss_in_der_textgrundlage_stehen(self):
        self.schreibe([claim(1, zitat='Dieser Satz steht nicht im Manuskript.')])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('zitat', str(e.exception))

    def test_vollstaendig_ohne_exakten_satz_abgelehnt(self):
        self.schreibe([claim(1, abdeckung='FULLY_FORMALIZED', lean=[
            {'name': 'SSZ.V17.centered_row_sum', 'beziehung': 'WEAKER', 'erklaerung': 'nur eine Zahl'}])])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('FULLY_FORMALIZED ohne', str(e.exception))

    def test_unbekannter_lean_name_abgelehnt(self):
        self.schreibe([claim(1, abdeckung='PARTIALLY_FORMALIZED', lean=[
            {'name': 'SSZ.V17.das_gibt_es_nicht', 'beziehung': 'PART', 'erklaerung': 'x'}])])
        with self.assertRaises(SystemExit):
            cc.pruefe_einheit('DTST', self.einheiten, self.index)

    def test_definitionen_nach_einzeiligem_kommentar(self):
        """Regression: Ein in derselben Zeile geschlossener Doku-Kommentar (/-! … -/ oder /-- … -/) durfte den Rest der
        Datei nicht verdecken; früher fand der Definitionssucher danach nichts mehr (Bericht des V21-Auditors)."""
        definitionen = cc.definitions_index(self.quittung)
        for name, art, zeile in (('SSZV21.massSq', 'def', 4), ('SSZPaper.Analytic.FlatThresholdTarget', 'def', 143),
                                 ('SSZPaper.Analytic.Parameters', 'structure', 48), ('SSZPaper.Plateau.FinitePlateauTarget', 'def', 210)):
            with self.subTest(name):
                self.assertEqual((definitionen[name]['art'], definitionen[name]['zeile']), (art, zeile))
        self.assertGreaterEqual(len(definitionen), 300)
        self.assertNotIn('SSZ.V17.variance_quarter', definitionen)       # Theoreme sind keine Definitionen

    def test_gegenpruefung_muss_alle_aussagen_beurteilen(self):
        self.schreibe([claim(1), claim(2, zitat='Noch eine Zeile.', aussage='Eine zweite Aussage.')])
        (self.alt / 'gegenpruefung').mkdir()
        (self.alt / 'gegenpruefung/DTST.json').write_text(json.dumps(
            {'einheit': 'DTST', 'gesamteurteil': 'VOLLSTAENDIG', 'urteil': {'DTST-C001': {'entscheidung': 'BESTAETIGT', 'kommentar': 'ok'}}}), encoding='utf-8')
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('decken nicht alle Aussagen', str(e.exception))

    def test_offen_im_manuskript_und_exakt_in_lean(self):
        """Die Achsen sind getrennt: Ein im Manuskript nur behaupteter Satz, der in Lean exakt bewiesen ist, ist vollständig
        formalisiert (Lean schließt die Lücke). Widerlegt, unklar oder eine physikalische Annahme darf er dann nicht heißen;
        eine exakte Zuordnung erzwingt FULLY_FORMALIZED; NOT_APPLICABLE als mathematischer Status passt nur zu Aussagen
        ohne Beweisfähigkeit."""
        exakt = [{'name': 'SSZ.V17.equal_offdiag', 'beziehung': 'EXACT', 'erklaerung': 'gleicher Satz'}]
        for status in ('OPEN', 'CONDITIONAL', 'NUMERICAL_ONLY', 'PROVEN_ANALYTIC'):
            self.schreibe([claim(1, status_mathematik=status, abdeckung='FULLY_FORMALIZED', lean=exakt, luecke='')])
            d = cc.pruefe_einheit('DTST', self.einheiten, self.index)
            self.assertEqual(d['claims'][0]['verifikation'], 'LEAN_OK')
            if status == 'OPEN':
                offen = d
        ber = cc.berichte({'DTST': offen}, self.quittung, self.einheiten)
        self.assertIn('Nur in Lean bewiesen', ber['MANUSCRIPT_PROOF_COVERAGE.md'])
        self.assertEqual(json.loads(ber['MANUSCRIPT_PROOF_COVERAGE.json'])['zahlen']['formal_ohne_manuskriptbeweis'], 1)
        for status in ('REFUTED', 'UNKLAR', 'PHYSICAL_POSTULATE'):
            self.schreibe([claim(1, status_mathematik=status, abdeckung='FULLY_FORMALIZED', lean=exakt, luecke='')])
            with self.assertRaises(SystemExit) as e:
                cc.pruefe_einheit('DTST', self.einheiten, self.index)
            self.assertIn('FULLY_FORMALIZED bei', str(e.exception))
        self.schreibe([claim(1, abdeckung='PARTIALLY_FORMALIZED', lean=exakt)])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('verlangt FULLY_FORMALIZED', str(e.exception))
        self.schreibe([claim(1, art='INTERPRETATION', status_mathematik='NOT_APPLICABLE', abdeckung='NOT_APPLICABLE')], saetze=0)
        cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.schreibe([claim(1, status_mathematik='NOT_APPLICABLE')])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('NOT_APPLICABLE nur bei', str(e.exception))

    def test_herabgestufte_aussage_braucht_angepassten_beleg(self):
        """Der Beleg muss zum Status passen: Bei OPEN ist er Pflicht (warum offen), und eine in der Gegenprüfung von
        PROVEN_ANALYTIC herabgestufte Aussage darf nicht weiter mit dem Beleg eines geführten Beweises stehen."""
        herab = [{'feld': 'status_mathematik', 'bisher': 'PROVEN_ANALYTIC', 'jetzt': 'OPEN', 'herkunft': 'gegenpruefung/DTST.json'}]
        self.schreibe([claim(1, status_mathematik='OPEN', beleg_mathematik='', aenderungen=herab)])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        for teil in ('beleg_mathematik fehlt', 'nach der Herabstufung nicht berichtigt'):
            self.assertIn(teil, str(e.exception))
        self.schreibe([claim(1, status_mathematik='OPEN', aenderungen=herab)])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('nach der Herabstufung nicht berichtigt', str(e.exception))
        self.assertNotIn('beleg_mathematik fehlt', str(e.exception))
        berichtigt = herab + [{'feld': 'beleg_mathematik', 'bisher': 'Umformen, Zeile 1.', 'jetzt': 'Im Text nur als Ergebnis genannt.'}]
        self.schreibe([claim(1, status_mathematik='OPEN', beleg_mathematik='Im Text nur als Ergebnis genannt.', aenderungen=berichtigt)])
        d = cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertEqual(d['claims'][0]['status_mathematik'], 'OPEN')
        # Eine Rückstufung innerhalb derselben Gegenprüfung vor der Berichtigung des Belegs und andere Felder stören nicht.
        anderes = [{'feld': 'beleg_mathematik', 'bisher': 'x', 'jetzt': 'y'},
                   {'feld': 'status_mathematik', 'bisher': 'OPEN', 'jetzt': 'CONDITIONAL'}]
        self.schreibe([claim(1, status_mathematik='CONDITIONAL', aenderungen=anderes)])
        cc.pruefe_einheit('DTST', self.einheiten, self.index)

    def test_formelklammern_werden_in_berichten_nicht_zu_links(self):
        """Datentexte sind kein Markdown: „d/dβ[β·I(β)](b)“ darf im Bericht kein Link „[β·I(β)](b)“ werden (Verify_archive meldet sonst einen toten Link)."""
        self.schreibe([claim(1, aussage='G(b) = d/dβ[β·I(β)](b) für |b| < 1', beleg_mathematik='Herleitung [β·I(β)](b) ausgewertet.')])
        d = cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertEqual(d['claims'][0]['aussage'], 'G(b) = d/dβ[β·I(β)](b) für |b| < 1')       # die Daten bleiben unverändert
        markdown = {name: inhalt for name, inhalt in cc.berichte({'DTST': d}, self.quittung, self.einheiten).items() if name.endswith('.md')}
        self.assertIn('SEMANTIC_EQUIVALENCE_AUDIT.md', markdown)
        for name, inhalt in markdown.items():
            self.assertNotIn('](b)', inhalt, name)
        self.assertTrue(any('[β·I(β)] (b)' in inhalt for inhalt in markdown.values()))

    def test_datei_in_arbeit_wird_nur_geprueft(self):
        """Eine Datei in Arbeit (claims/<Einheit>.json.wip) ist noch keine Auditdatei: Sie wird geprüft, aber es wird nichts
        geschrieben, und sie gehört nicht zu den Berichten. So blockiert ein laufender Auditor die Berichte nicht."""
        import contextlib
        import io
        from unittest import mock
        self.schreibe([claim(1)])
        (self.alt / 'claims/DTST.json').rename(self.alt / 'claims/DTST.json.wip')
        with mock.patch('sys.argv', ['check_coverage.py', 'DTST.json.wip']), contextlib.redirect_stdout(io.StringIO()) as aus:
            self.assertEqual(cc.main(), 0)
        self.assertIn('Datei in Arbeit, nichts geschrieben', aus.getvalue())
        self.assertFalse((self.alt / 'geprueft/DTST.json').exists())
        with mock.patch('sys.argv', ['check_coverage.py', 'DTST.json.wip']), contextlib.redirect_stdout(io.StringIO()), \
                mock.patch.object(cc, 'pruefe_einheit', side_effect=SystemExit('COVERAGE_FAIL DTST: zitat')):
            with self.assertRaises(SystemExit):
                cc.main()
        self.assertFalse((self.alt / 'geprueft').exists())

    def test_pruefung_ohne_textgrundlage_nennt_was_sie_nicht_prueft(self):
        """Fehlt die Textgrundlage auf diesem Rechner (frischer Klon, CI), kann --check die Zitate nicht nachprüfen. Die
        gespeicherte Fassung sagt, dass sie bei der Entstehung geprüft wurden: Die Prüfung besteht mit ausdrücklichem Hinweis.
        Eine gespeicherte Fassung ohne Textprüfung wird abgelehnt."""
        import contextlib
        import io
        from unittest import mock
        self.schreibe([claim(1)])
        with mock.patch('sys.argv', ['check_coverage.py']), contextlib.redirect_stdout(io.StringIO()) as aus:
            self.assertIsNone(cc.main())
        self.assertNotIn('TEXT BASIS MISSING', aus.getvalue())
        self.assertTrue(json.loads((self.alt / 'geprueft/DTST.json').read_text(encoding='utf-8'))['text_geprueft'])
        Path(self.einheiten['DTST']['text']['pfad']).unlink()
        with mock.patch('sys.argv', ['check_coverage.py', '--check']), contextlib.redirect_stdout(io.StringIO()) as aus:
            self.assertIsNone(cc.main())
        self.assertIn('TEXT BASIS MISSING FOR 1 UNITS (1 claims): quotes not re-checked on this machine', aus.getvalue())
        self.assertFalse(cc.pruefe_einheit('DTST', self.einheiten, self.index)['text_geprueft'])
        g = json.loads((self.alt / 'geprueft/DTST.json').read_text(encoding='utf-8'))
        g['text_geprueft'] = False
        (self.alt / 'geprueft/DTST.json').write_text(json.dumps(g, ensure_ascii=False), encoding='utf-8')
        with mock.patch('sys.argv', ['check_coverage.py', '--check']), contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaises(SystemExit) as e:
                cc.main()
        self.assertIn('stored copy was not checked against it', str(e.exception))

    def test_zeilen_zaehlen_zeilenumbrueche_wie_editoren(self):
        """Fundstellen zählen Zeilenumbrüche, wie Editoren, Read und grep -n. Das Seitentrennzeichen von pdftotext am Kopf
        einer neuen Seite ist kein Zeilenumbruch: Die alte Zählung mit str.splitlines() verschob jede Zeile hinter einem
        Seitentrenner um eins (D028: 284 gegen 279 Zeilen)."""
        text = Path(self.tmp.name) / 'text.txt'
        text.write_text('Erste Zeile mit dem Beginn der ersten Aussage über q.\n\x0cZweite Seite mit der zweiten Aussage: 1 + 3q = 0.\nNoch eine Zeile.\n',
                        encoding='utf-8')
        sha = hashlib.sha256(text.read_bytes()).hexdigest()
        self.einheiten['DTST']['text'] = {'pfad': str(text), 'sha256': sha}
        (self.alt / 'EINHEITEN.json').write_text(json.dumps(self.einheiten), encoding='utf-8')
        stelle = {'zeile_von': 2, 'zeile_bis': 2, 'marke': 'Seite 2'}
        self.schreibe([claim(1, fundstelle=stelle, zitat='Zweite Seite mit der zweiten Aussage: 1 + 3q = 0.')])
        self.assertTrue(cc.pruefe_einheit('DTST', self.einheiten, self.index)['claims'][0]['zitat_geprueft'])
        self.schreibe([claim(1, fundstelle={**stelle, 'zeile_von': 3, 'zeile_bis': 3},
                            zitat='Zweite Seite mit der zweiten Aussage: 1 + 3q = 0.')])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('zitat steht nicht in den genannten Zeilen', str(e.exception))
        # Drei Zeilen wie bei wc -l: kein viertes, leeres Element hinter dem letzten Zeilenumbruch.
        self.schreibe([claim(1, fundstelle={**stelle, 'zeile_von': 3, 'zeile_bis': 4}, zitat='Noch eine Zeile.')])
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('zeile_bis außerhalb der Datei', str(e.exception))


if __name__ == '__main__':
    unittest.main()
