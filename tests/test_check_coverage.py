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

    def test_valide_einheit_mit_lean_beleg(self):
        self.schreibe([claim(1, abdeckung='FULLY_FORMALIZED', lean=[
            {'name': 'SSZ.V17.equal_offdiag', 'beziehung': 'EXACT', 'erklaerung': 'gleicher Satz'}], luecke='')])
        d = cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertEqual(d['claims'][0]['verifikation'], 'LEAN_OK')
        self.assertEqual(d['claims'][0]['lean_beleg'][0]['typ'], '∀ (q : ℝ), 1 + 3 * q = 0 → q = -1 / 3')
        ber = cc.berichte({'DTST': d}, self.quittung)
        self.assertIn('MANUSCRIPT_PROOF_COVERAGE.md', ber)
        self.assertIn('1 geprüften Einheiten', ber['MANUSCRIPT_PROOF_COVERAGE.md'])
        self.assertEqual(len(d['lean_ohne_claim']), len([k for k, t in self.index.items() if t['gruppe'] == 'SSZ-V17']) - 1)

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

    def test_gegenpruefung_muss_alle_aussagen_beurteilen(self):
        self.schreibe([claim(1), claim(2, zitat='Noch eine Zeile.', aussage='Eine zweite Aussage.')])
        (self.alt / 'gegenpruefung').mkdir()
        (self.alt / 'gegenpruefung/DTST.json').write_text(json.dumps(
            {'einheit': 'DTST', 'gesamteurteil': 'VOLLSTAENDIG', 'urteil': {'DTST-C001': {'entscheidung': 'BESTAETIGT', 'kommentar': 'ok'}}}), encoding='utf-8')
        with self.assertRaises(SystemExit) as e:
            cc.pruefe_einheit('DTST', self.einheiten, self.index)
        self.assertIn('decken nicht alle Aussagen', str(e.exception))


if __name__ == '__main__':
    unittest.main()
