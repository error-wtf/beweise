"""Gegenproben für den Aussagen-Abgleich (tools/compare_statements.py): Beweisänderungen sind erlaubt, Änderungen an
Aussage, Definition oder Deklarationsmenge nur mit passendem Korrektureintrag; eine veränderte Vorlage wird erkannt."""
import importlib.util
import json
import shutil
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('compare_statements', ROOT / 'tools/compare_statements.py')
assert spec is not None and spec.loader is not None
cs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cs)


def zeile(**werte):
    basis = {'repo': 'x/Modul.lean', 'korrekturarten': [], 'bytegleich': False, 'entfernt': [], 'hinzugefuegt': [], 'abweichungen': []}
    basis.update(werte)
    return basis


class StatementCompareTests(unittest.TestCase):
    def test_real_data_passes_and_is_stored(self):
        bericht, probleme = cs.sammeln()
        self.assertEqual(probleme, [])
        self.assertEqual(cs.AUSGABE.read_text(encoding='utf-8'), json.dumps(bericht, ensure_ascii=False, indent=1) + '\n')
        z = bericht['zahlen']
        self.assertGreater(z['nur_beweisintern'], 30)
        self.assertEqual(z['entfernt'], 1)
        self.assertEqual(z['hinzugefuegt'], 2)

    def test_only_proof_changes_are_silent(self):
        a = 'theorem foo (x : ℕ) : x + 0 = x := by\n  simp\n'
        b = 'theorem foo (x : ℕ) : x + 0 = x := by\n  rw [Nat.add_zero]\n'
        self.assertEqual(cs.vergleichen(a, b)['abweichungen'], [])
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Beweis'])), [])

    def test_statement_change_needs_declaration_or_statement_correction(self):
        a = 'theorem foo (x : ℕ) (h : x > 0) : x + 0 = x := by\n  simp\n'
        b = 'theorem foo (x : ℕ) : x + 0 = x := by\n  simp\n'
        self.assertEqual(cs.vergleichen(a, b)['abweichungen'][0]['name'], 'foo')
        for arten in (['Beweis'], []):
            self.assertTrue(any('Aussage abweichend' in f for f in cs.bewerten(zeile(korrekturarten=arten, abweichungen=[{'name': 'foo'}]))))
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Beweis', 'Deklaration'], abweichungen=[{'name': 'foo'}])), [])
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Aussage'], abweichungen=[{'name': 'foo'}])), [])

    def test_declaration_set_needs_statement_correction(self):
        a = 'theorem foo : (1 : ℕ) = 1 := by rfl\ntheorem bar : (2 : ℕ) = 2 := by rfl\n'
        self.assertEqual(cs.vergleichen(a, 'theorem foo : (1 : ℕ) = 1 := by rfl\n')['entfernt'], ['bar'])
        fehler = cs.bewerten(zeile(korrekturarten=['Deklaration'], entfernt=['bar']))
        self.assertTrue(any('Deklarationsmenge' in f for f in fehler))
        self.assertEqual(cs.bewerten(zeile(korrekturarten=['Aussage'], entfernt=['bar'])), [])

    def test_definition_body_is_part_of_the_statement(self):
        a = 'def f (n : ℕ) : ℕ := ∑ i : Fin 3, n ^ 2 + n\n'
        b = 'def f (n : ℕ) : ℕ := ∑ i : Fin 3, (n ^ 2 + n)\n'
        funde = cs.vergleichen(a, b)['abweichungen']
        self.assertEqual([(x['name'], x['art']) for x in funde], [('f', 'Definition')])
        self.assertTrue(cs.bewerten(zeile(korrekturarten=['Beweis'], abweichungen=funde)))
        kommentar = '/- Erläuterung. -/\ndef f (n : ℕ) : ℕ := ∑ i : Fin 3, n ^ 2 + n  -- Summe\n'
        self.assertEqual(cs.vergleichen(a, kommentar)['abweichungen'], [])

    def test_bookkeeping_rules(self):
        self.assertTrue(cs.bewerten(zeile(bytegleich=True, korrekturarten=['Beweis'])))
        self.assertTrue(cs.bewerten(zeile()))
        self.assertEqual(cs.bewerten(zeile(bytegleich=True)), [])

    def test_tampered_original_is_rejected(self):
        bericht, _ = cs.sammeln()
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            for datei in ('forschung/module.json', 'forschung/belege/quittung.json', 'forschung/belege/herkunft-20261210.json'):
                (base / datei).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / datei, base / datei)
            for e in bericht['dateien']:
                for feld in ('repo', 'original'):
                    ziel = base / e[feld]
                    ziel.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / e[feld], ziel)
            self.assertEqual(cs.sammeln(base)[1], [])
            opfer = base / bericht['dateien'][0]['original']
            opfer.write_bytes(opfer.read_bytes() + b'\n')
            with self.assertRaisesRegex(SystemExit, 'Vorlage weicht von ihrem Hash ab'):
                cs.sammeln(base)


if __name__ == '__main__':
    unittest.main()
