"""Gegenproben für forschung/replay.py am Quelltext und an der Modulliste (ohne Lean-Lauf):
  - `#print axioms` zählt nur außerhalb von Kommentaren (ohne_kommentare);
  - die Abfragezahlen der archivierten Quittung stimmen für jedes geprüfte Modul mit dem kommentarfreien Quelltext überein
    (das bindet das Kommentar-Entfernen an das, was der Kernel beim archivierten Lauf aufgelöst hat);
  - ein Import, dessen Name mehrere bauende Zeilen in fremden Gruppen trägt, ist ein Fehler statt stilles Übergehen;
  - ein Modulname mehrerer Gruppen teilt sich das Bauziel: er darf nicht importiert werden und wird einzeln geführt.
In der aktuellen Liste ist `Audit` der einzige solche Name (SSZ-Core und SSZ-V16), und er wird nirgends importiert."""
import hashlib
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


class HilfsnamenUndRollen(unittest.TestCase):
    """Fassungen, Doppelgaben, Vorlagen, Prüfaufbauten und Dateien mit Ziffern am Namensanfang: Die Liste führt sie unter
    ihrem Namen, der Lauf baut sie unter einem gültigen Hilfsnamen (fassungen.f<Hash12>.<Blatt>). Aufgebaut wird ein kleiner
    Quellbaum außerhalb des Repos; ROOT des Werkzeugs zeigt für die Dauer des Tests dorthin."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix='replay-rollen-')
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        # run_path liefert eine Kopie der globalen Namen; die Funktionen lesen ihre eigene Tabelle.
        self.g = rp['tabelle'].__globals__
        self.addCleanup(self.g.__setitem__, 'ROOT', self.g['ROOT'])
        self.g['ROOT'] = self.root
        self.out = self.root / 'out'
        (self.out / 'bau').mkdir(parents=True)
        quellen = self.root / 'q'
        quellen.mkdir()
        (quellen / 'A.lean').write_text('theorem a : True := by trivial\n', encoding='utf-8')
        (quellen / 'C.lean').write_text('theorem c : True := by trivial\n', encoding='utf-8')
        (quellen / 'D.lean').write_text('theorem d : True := by trivial\n', encoding='utf-8')
        (quellen / '0abb47c1d2e3.B.lean').write_text('theorem b : True := by trivial\n', encoding='utf-8')
        (quellen / '5fee10c2b4a6.K.lean').write_text('axiom k : False\ntheorem t : True := by trivial\n', encoding='utf-8')
        self.data = {'gruppen': [{
            'id': 'G', 'titel': 'Test', 'quellen': [{'wurzel': 'q'}], 'module': ['A', '0abb47c1d2e3.B'], 'tore': [], 'ausgenommen': {},
            'korrekturen': [],
            'identisch': {'C': 'G/A'},
            'vorlagen': {'D': 'Vorlage der korrigierten Fassung'},
            'kontrollen': {'5fee10c2b4a6.K': {'erwartet': {'t': []}, 'grund': 'Prüfaufbau'}},
        }]}

    def test_hilfsnamen_fuer_ziffernanfang(self):
        z = tabelle(self.data, self.out)
        self.assertEqual(sorted(z), ['G/0abb47c1d2e3.B', 'G/5fee10c2b4a6.K', 'G/A', 'G/C', 'G/D'])
        b = z['G/0abb47c1d2e3.B']
        self.assertEqual(b['rolle'], 'forschung')
        self.assertRegex(b['modul'], r'^fassungen\.f[0-9a-f]{12}\.B$')          # der Hash ist der der Quelle
        self.assertEqual(b['modul'], 'fassungen.f' + hashlib.sha256(b['quelle'].read_bytes()).hexdigest()[:12] + '.B')
        self.assertEqual(z['G/A']['modul'], 'A')
        self.assertEqual(z['G/A']['quelle'], self.out / 'quellen/G/A.lean')       # ein gültiger Name bleibt, wie er ist
        for name in ('0abb47c1d2e3.B', '5fee10c2b4a6.K', 'C', 'D'):
            self.assertTrue(z[f'G/{name}']['quelle'].is_file(), name)
            self.assertTrue(rp['gueltiger_name'](z[f'G/{name}']['modul']), z[f'G/{name}']['modul'])

    def test_rollen_aus_der_liste(self):
        z = tabelle(self.data, self.out)
        rollen = {i: x['rolle'] for i, x in z.items()}
        self.assertEqual(rollen, {'G/A': 'forschung', 'G/0abb47c1d2e3.B': 'forschung', 'G/5fee10c2b4a6.K': 'kontrolle',
                                  'G/C': 'identisch', 'G/D': 'vorlage'})
        self.assertEqual(z['G/C']['ziel'], 'G/A')
        self.assertEqual(z['G/D']['grund'], 'Vorlage der korrigierten Fassung')
        self.assertEqual(z['G/5fee10c2b4a6.K']['ziel']['erwartet'], {'t': []})

    def test_fassung_unter_hilfsname_trotz_gueltigem_namen(self):
        # Der flache Name ist anderswo vergeben: Eine Fassung baut auch bei gültigem Namen unter dem Hilfsnamen.
        (self.root / 'q' / 'E.lean').write_text('theorem e : True := by trivial\n', encoding='utf-8')
        self.data['gruppen'][0]['fassungen'] = {'E': 'Fassung von E'}
        z = tabelle(self.data, self.out)
        self.assertRegex(z['G/E']['modul'], r'^fassungen\.f[0-9a-f]{12}\.E$')
        self.assertEqual(z['G/E']['rolle'], 'fassung')

    def test_doppelt_gefuehrt_ist_fehler(self):
        self.data['gruppen'][0]['module'].append('C')
        with self.assertRaisesRegex(SystemExit, 'Modul doppelt gefuehrt: G/C'):
            tabelle(self.data, self.out)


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
