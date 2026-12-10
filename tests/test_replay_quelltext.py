"""Gegenproben für forschung/replay.py am Quelltext und an der Modulliste (ohne Lean-Lauf):
  - `#print axioms` zählt nur außerhalb von Kommentaren (ohne_kommentare);
  - die Abfragezahlen der archivierten Quittung stimmen für jedes geprüfte Modul mit dem kommentarfreien Quelltext überein
    (das bindet das Kommentar-Entfernen an das, was der Kernel beim archivierten Lauf aufgelöst hat);
  - ein Import, dessen Name mehrere bauende Zeilen in fremden Gruppen trägt, ist ein Fehler statt stilles Übergehen;
  - ein Modulname mehrerer Gruppen teilt sich das Bauziel: er darf nicht importiert werden und wird einzeln geführt.
In der aktuellen Liste ist `Audit` der einzige solche Name (SSZ-Core und SSZ-V16), und er wird nirgends importiert."""
import json
import runpy
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
rp = runpy.run_path(str(ROOT / 'forschung/replay.py'))
ohne_kommentare, AXIOM_FRAGE, abhaengigkeiten, namensgleichheiten, tabelle = (
    rp['ohne_kommentare'], rp['AXIOM_FRAGE'], rp['abhaengigkeiten'], rp['namensgleichheiten'], rp['tabelle'])


def abfragen(text):
    return AXIOM_FRAGE.findall(ohne_kommentare(text))


class KommentarfreierQuelltext(unittest.TestCase):
    def test_block_zeile_und_verschachtelung(self):
        text = ('theorem a : True := by trivial\n'
                '/-- Dokumentation\n#print axioms a\n-/\n'
                '#print axioms a\n'
                '-- #print axioms b\n'
                '#print axioms c\n'
                '/- außen /- innen #print axioms g -/ weiter -/   #print axioms i\n'
                '#print axioms h\n')
        self.assertEqual(AXIOM_FRAGE.findall(text), ['a', 'a', 'c', 'h'])   # naiv: die Abfrage im Dokumentationskommentar zählt mit
        self.assertEqual(abfragen(text), ['a', 'c', 'h'])

    def test_zeichenketten_sind_keine_kommentare(self):
        self.assertEqual(abfragen('def s : String := "-- #print axioms d"\n#print axioms e\n'), ['e'])
        self.assertEqual(abfragen('def s : String := "-/ #print axioms d"\n#print axioms e\n'), ['e'])
        self.assertEqual(abfragen('def s : String := "\\\" #print axioms d"\n#print axioms e\n'), ['e'])
        self.assertEqual(abfragen('def s : String := r"-- \" #print axioms d"\n#print axioms e\n'), ['e'])
        # Wie in Lean: Innerhalb eines Blockkommentars gelten keine Zeichenketten; der erste `-/` schließt ihn.
        self.assertEqual(ohne_kommentare('/-- "-/" -/\n'), '       " -/\n')
        # Ein `-/` in einer Zeichenkette ausserhalb eines Kommentares schliesst keinen Kommentar.
        self.assertEqual(ohne_kommentare('def s : String := "-/"\n/- kommentar -/\ntheorem t : True := trivial\n'),
                         'def s : String := "-/"\n' + ' ' * len('/- kommentar -/') + '\ntheorem t : True := trivial\n')

    def test_zeilenstruktur_bleibt(self):
        text = '/- erste\nzweite -/\n#print axioms a\n'
        self.assertEqual(ohne_kommentare(text).split('\n'), [' ' * 8, ' ' * 9, '#print axioms a', ''])

    def test_abfragezahlen_der_quittung_stimmen_mit_dem_kommentarfreien_quelltext(self):
        """Für jedes geprüfte Modul des archivierten Laufs: Abfragen im Quelltext = vom Kernel aufgelöste Abfragen."""
        quittung = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
        zeilen = [r for r in quittung['module'] if r['status'] in ('STRENG_NANODA', 'STRENG_DIAGNOSE')]
        self.assertGreater(len(zeilen), 100)
        for r in zeilen:
            with self.subTest(modul=r['id']):
                text = (ROOT / r['pfad']).read_text(encoding='utf-8')
                self.assertEqual(len(abfragen(text)), len(r['deklarationen']) + len(r['fremdabfragen']))
                self.assertEqual(r['abfragen'], len(r['deklarationen']) + len(r['fremdabfragen']))


class Namensgleichheiten(unittest.TestCase):
    def zeilen(self, aufbau):
        """aufbau: [(Gruppe, Modulname, [Importe], Rolle)] -> Zeilen wie tabelle sie liefert (mit Lesen der Quelle)."""
        tmp = tempfile.TemporaryDirectory(prefix='replay-namen-')
        self.addCleanup(tmp.cleanup)
        zeilen = {}
        for n, (gruppe, modul, importe, rolle) in enumerate(aufbau):
            quelle = Path(tmp.name) / f'q{n}.lean'
            quelle.write_text(''.join(f'import {i}\n' for i in importe), encoding='utf-8')
            zeilen[f'{gruppe}/{modul}'] = {'id': f'{gruppe}/{modul}', 'gruppe': gruppe, 'modul': modul, 'rolle': rolle, 'quelle': quelle}
        return zeilen

    def test_gleicher_name_ohne_importeur_wird_einzeln_gefuehrt(self):
        z = self.zeilen([('A', 'Audit', ['CarmenCore'], 'forschung'), ('B', 'Audit', ['Correlation'], 'forschung')])
        abhaengigkeiten(z)
        self.assertEqual(namensgleichheiten(z), {'Audit': ['A/Audit', 'B/Audit']})

    def test_ausgenommene_zeile_baut_nichts(self):
        z = self.zeilen([('A', 'X', [], 'forschung'), ('B', 'X', [], 'ausgenommen')])
        abhaengigkeiten(z)
        self.assertEqual(namensgleichheiten(z), {})

    def test_gleicher_name_mit_importeur_ist_fehler(self):
        z = self.zeilen([('A', 'Audit', [], 'forschung'), ('B', 'Audit', [], 'forschung'), ('A', 'Nutzer', ['Audit'], 'forschung')])
        abhaengigkeiten(z)                                          # eigene Gruppe: eindeutig aufgeloest, aber der Name ist gleich gefuehrt
        self.assertEqual(z['A/Nutzer']['importe'], ['A/Audit'])
        with self.assertRaisesRegex(SystemExit, 'REPLAY_FAIL Modulname in mehreren Gruppen'):
            namensgleichheiten(z)

    def test_mehrdeutiger_import_ist_fehler(self):
        z = self.zeilen([('A', 'Audit', [], 'forschung'), ('B', 'Audit', [], 'forschung'), ('C', 'Nutzer', ['Audit'], 'forschung')])
        with self.assertRaisesRegex(SystemExit, 'REPLAY_FAIL mehrdeutiger Import Audit in C/Nutzer'):
            abhaengigkeiten(z)

    def test_eindeutig_unter_den_bauenden_zeilen(self):
        z = self.zeilen([('A', 'X', [], 'ausgenommen'), ('B', 'X', [], 'forschung'), ('C', 'Nutzer', ['X'], 'forschung')])
        abhaengigkeiten(z)
        self.assertEqual(z['C/Nutzer']['importe'], ['B/X'])
        self.assertEqual(namensgleichheiten(z), {})


class AktuelleListe(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(prefix='replay-liste-')
        cls.tmp = tmp
        cls.zeilen = tabelle(json.loads((ROOT / 'forschung/module.json').read_text(encoding='utf-8')), Path(tmp.name))
        abhaengigkeiten(cls.zeilen)
        cls.quittung = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_einziger_gleich_gefuehrter_name_ist_audit_und_wird_nicht_importiert(self):
        # Eine weitere Namensgleichheit oder ein Importeur von `Audit` muss auffallen, nicht still vorbeilaufen.
        self.assertEqual(namensgleichheiten(self.zeilen), {'Audit': ['SSZ-Core/Audit', 'SSZ-V16/Audit']})

    def test_importe_wie_in_der_quittung(self):
        for r in self.quittung['module']:
            with self.subTest(modul=r['id']):
                self.assertEqual(sorted(self.zeilen[r['id']]['importe']), sorted(r['importe']))


if __name__ == '__main__':
    unittest.main()
