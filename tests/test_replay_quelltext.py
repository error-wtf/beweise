"""Gegenproben für forschung/replay.py am Quelltext und an der Modulliste (ohne Lean-Lauf):
  - `#print axioms` zählt nur außerhalb von Kommentaren (ohne_kommentare);
  - die Abfragezahlen der archivierten Quittung stimmen für jedes geprüfte Modul mit dem kommentarfreien Quelltext überein
    (das bindet das Kommentar-Entfernen an das, was der Kernel beim archivierten Lauf aufgelöst hat);
  - ein Import, dessen Name mehrere bauende Zeilen in fremden Gruppen trägt, ist ein Fehler statt stilles Übergehen;
  - ein Modulname mehrerer Gruppen teilt sich das Bauziel: er darf nicht importiert werden und wird einzeln geführt.
In der aktuellen Liste teilen vier Namen ihr Bauziel: `Audit` (SSZ-Core und SSZ-V16, verschiedener Inhalt), zwei Hilfsnamen
reparierter Fassungen (mehrere Originale, eine korrigierte Datei) und `lean.NegativeControl` (Tor in zwei Gruppen); keiner wird importiert."""
import hashlib
import json
import runpy
import shutil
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
        zeilen, self.ordner = {}, Path(tmp.name) / 'bau'
        for n, (gruppe, modul, importe, rolle) in enumerate(aufbau):
            quelle = Path(tmp.name) / f'q{n}.lean'
            quelle.write_text(''.join(f'import {i}\n' for i in importe), encoding='utf-8')
            zeilen[f'{gruppe}/{modul}'] = {'id': f'{gruppe}/{modul}', 'gruppe': gruppe, 'modul': modul, 'rolle': rolle, 'quelle': quelle,
                                           'ordner': self.ordner, 'gruppenordner': self.ordner, 'gegen': None}
        return zeilen

    def test_gleicher_name_ohne_importeur_wird_einzeln_gefuehrt(self):
        z = self.zeilen([('A', 'Audit', ['CarmenCore'], 'forschung'), ('B', 'Audit', ['Correlation'], 'forschung')])
        abhaengigkeiten(z)
        self.assertEqual(namensgleichheiten(z), {(self.ordner, 'Audit'): ['A/Audit', 'B/Audit']})

    def test_ausgenommene_zeile_baut_nichts(self):
        z = self.zeilen([('A', 'X', [], 'forschung'), ('B', 'X', [], 'ausgenommen')])
        abhaengigkeiten(z)
        self.assertEqual(namensgleichheiten(z), {})

    def test_gleicher_name_mit_importeur_ist_fehler(self):
        z = self.zeilen([('A', 'Audit', [], 'forschung'), ('B', 'Audit', [], 'forschung'), ('A', 'Nutzer', ['Audit'], 'forschung')])
        abhaengigkeiten(z)                                          # eigene Gruppe: eindeutig aufgeloest, aber der Name ist gleich gefuehrt
        self.assertEqual(z['A/Nutzer']['importe'], ['A/Audit'])
        with self.assertRaisesRegex(SystemExit, 'REPLAY_FAIL Modulname in mehreren Zeilen am selben Bauziel'):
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
        self.assertEqual(z['G/5fee10c2b4a6.K']['grund'], 'Prüfaufbau')        # seit dem 14. Lauf steht der Grund auch in der Quittung

    def test_fassung_mit_gueltigem_namen_baut_unter_diesem_im_gruppenordner(self):
        (self.root / 'q' / 'E.lean').write_text('theorem e : True := by trivial\n', encoding='utf-8')
        self.data['gruppen'][0]['fassungen'] = {'E': 'Fassung von E'}
        z = tabelle(self.data, self.out)
        self.assertEqual((z['G/E']['modul'], z['G/E']['rolle'], z['G/E']['grund']), ('E', 'fassung', 'Fassung von E'))
        self.assertEqual(z['G/E']['ordner'], self.out / 'bau-G')                    # strenge Zeilen bauen in out/bau
        self.assertEqual(z['G/A']['ordner'], self.out / 'bau')
        self.assertEqual(z['G/E']['quelle'], self.out / 'quellen/G/E.lean')

    def test_pruefstueck_findet_die_geschwister_fassung_strenge_zeilen_nicht(self):
        # Ein Prüfstück importiert die Fassung unter dem im Import genannten Namen; eine strenge Zeile sieht sie nie.
        (self.root / 'q' / 'E.lean').write_text('theorem e : True := by trivial\n', encoding='utf-8')
        (self.root / 'q' / 'P.lean').write_text('import E\ntheorem p : True := by trivial\n', encoding='utf-8')
        (self.root / 'q' / 'S.lean').write_text('import E\ntheorem s : True := by trivial\n', encoding='utf-8')
        self.data['gruppen'][0]['module'].append('S')
        self.data['gruppen'][0]['fassungen'] = {'E': 'Fassung', 'P': 'Prüfstück'}
        z = tabelle(self.data, self.out)
        abhaengigkeiten(z)
        self.assertEqual(z['G/P']['importe'], ['G/E'])
        self.assertEqual(z['G/S']['importe'], [])                                   # bleibt beim alten Verhalten: Import stumm aufgelöst
        self.assertEqual(namensgleichheiten(z), {})

    def test_vorlagen_und_doppelgaben_bauen_nicht(self):
        # Anlass: Mathverify.SszItem9Unterbestimmung – für einen Importeur in einer dritten Gruppe waren eine strenge Zeile und
        # zwei Vorlagen als drei Bauende gezählt worden („mehrdeutiger Import“). Vorlagen und Doppelgaben bauen nichts.
        (self.root / 'q2').mkdir()
        (self.root / 'q2' / 'X.lean').write_text('theorem x : True := by trivial\n', encoding='utf-8')
        shutil.copyfile(self.root / 'q' / 'D.lean', self.root / 'q2' / 'D.lean')
        (self.root / 'q3').mkdir()
        (self.root / 'q3' / 'Y.lean').write_text('import X\ntheorem y : True := by trivial\n', encoding='utf-8')
        (self.root / 'q' / 'X.lean').write_text('theorem x : True := by trivial\n', encoding='utf-8')
        self.data['gruppen'][0]['module'].append('X')
        self.data['gruppen'].append({'id': 'H', 'titel': 'Zwei', 'quellen': [{'wurzel': 'q2'}], 'module': [], 'tore': [],
                                     'ausgenommen': {}, 'korrekturen': [], 'vorlagen': {'X': 'Vorlage'}, 'identisch': {'D': 'G/A'}})
        self.data['gruppen'].append({'id': 'K', 'titel': 'Drei', 'quellen': [{'wurzel': 'q3'}], 'module': ['Y'], 'tore': [],
                                     'ausgenommen': {}, 'korrekturen': []})
        z = tabelle(self.data, self.out)
        abhaengigkeiten(z)                                                            # kein „mehrdeutiger Import“
        self.assertEqual(z['K/Y']['importe'], ['G/X'])
        self.assertEqual({i: x['rolle'] for i, x in z.items() if x['name'] in ('X', 'D')},
                         {'G/X': 'forschung', 'H/X': 'vorlage', 'H/D': 'identisch', 'G/D': 'vorlage'})

    def test_eigene_gruppe_zuerst_auch_wenn_dort_nicht_gebaut(self):
        # Unverändert gegenüber früheren Läufen: In der eigenen Gruppe ist das genannte Modul die dort geführte Zeile,
        # auch wenn sie als Vorlage nicht baut. Fremd zählen nur bauende Zeilen.
        (self.root / 'q2').mkdir()
        (self.root / 'q2' / 'X.lean').write_text('theorem x : True := by trivial\n', encoding='utf-8')
        (self.root / 'q2' / 'Y.lean').write_text('import X\ntheorem y : True := by trivial\n', encoding='utf-8')
        (self.root / 'q' / 'X.lean').write_text('theorem x : True := by trivial\n', encoding='utf-8')
        self.data['gruppen'][0]['module'].append('X')
        self.data['gruppen'].append({'id': 'H', 'titel': 'Zwei', 'quellen': [{'wurzel': 'q2'}], 'module': ['Y'], 'tore': [],
                                     'ausgenommen': {}, 'korrekturen': [], 'vorlagen': {'X': 'Vorlage'}})
        z = tabelle(self.data, self.out)
        abhaengigkeiten(z)
        self.assertEqual(z['H/Y']['importe'], ['H/X'])

    def test_alias_und_gegen(self):
        # Anlass: CheckSSZProfileDisambiguation importiert SSZProfileDisambiguation, von der drei Fassungen mit Hash-Präfix geführt werden.
        for name, text in (('103b192f5603.M', 'theorem m : True := by trivial\n'), ('368a32a2c764.M', 'theorem m : True := by trivial\n'),
                           ('ca73181f4439.Check', 'import M\ntheorem c : True := by trivial\n'),
                           ('0abb47c1d2e3.N', 'import M\ntheorem n : True := by trivial\n')):
            (self.root / 'q' / f'{name}.lean').write_text(text, encoding='utf-8')
        g = self.data['gruppen'][0]
        g['fassungen'] = {'103b192f5603.M': {'grund': 'Fassung', 'als': 'M'}, '368a32a2c764.M': {'grund': 'Fassung', 'als': 'M'},
                          'ca73181f4439.Check': {'grund': 'Prüfstück', 'gegen': ['103b192f5603.M', '368a32a2c764.M']},
                          '0abb47c1d2e3.N': {'grund': 'Prüfstück', 'gegen': ['368a32a2c764.M']}}
        z = tabelle(self.data, self.out)
        abhaengigkeiten(z)
        h1, h2 = (self.out / f"bau-G--{hashlib.sha256(n.encode()).hexdigest()[:10]}" for n in ('103b192f5603.M', '368a32a2c764.M'))
        self.assertEqual(sorted(z), ['G/0abb47c1d2e3.B', 'G/0abb47c1d2e3.N@368a32a2c764.M', 'G/103b192f5603.M', 'G/368a32a2c764.M',
                                     'G/5fee10c2b4a6.K', 'G/A', 'G/C', 'G/D', 'G/ca73181f4439.Check@103b192f5603.M',
                                     'G/ca73181f4439.Check@368a32a2c764.M'])
        self.assertEqual((z['G/103b192f5603.M']['modul'], z['G/103b192f5603.M']['ordner']), ('M', h1))
        self.assertEqual((z['G/368a32a2c764.M']['ordner'], z['G/368a32a2c764.M']['quelle']), (h2, self.out / f'quellen/G--{hashlib.sha256("368a32a2c764.M".encode()).hexdigest()[:10]}/M.lean'))
        for suffix, ordner, anbieter in (('103b192f5603.M', h1, 'G/103b192f5603.M'), ('368a32a2c764.M', h2, 'G/368a32a2c764.M')):
            zeile = z['G/ca73181f4439.Check@' + suffix]
            self.assertEqual((zeile['ordner'], zeile['importe'], zeile['gegen'], zeile['name']), (ordner, [anbieter], suffix, 'ca73181f4439.Check'))
        self.assertRegex(z['G/0abb47c1d2e3.N@368a32a2c764.M']['modul'], r'^fassungen\.f[0-9a-f]{12}\.N$')   # Ziffernanfang bleibt Hilfsname
        self.assertEqual(namensgleichheiten(z), {})

    def test_pruefstueck_ohne_gegen_ist_fehler(self):
        (self.root / 'q' / '103b192f5603.M.lean').write_text('theorem m : True := by trivial\n', encoding='utf-8')
        (self.root / 'q' / 'ca73181f4439.Check.lean').write_text('import M\ntheorem c : True := by trivial\n', encoding='utf-8')
        g = self.data['gruppen'][0]
        g['fassungen'] = {'103b192f5603.M': {'grund': 'Fassung', 'als': 'M'}, 'ca73181f4439.Check': 'Prüfstück'}
        with self.assertRaisesRegex(SystemExit, '`gegen` angeben'):
            abhaengigkeiten(tabelle(self.data, self.out))
        g['fassungen']['ca73181f4439.Check'] = {'grund': 'Prüfstück', 'gegen': ['A']}
        with self.assertRaisesRegex(SystemExit, 'gegen nennt keine Fassung mit Alias'):
            tabelle(self.data, self.out)

    def test_doppelt_gefuehrt_ist_fehler(self):
        # Anlass: SSZPlateauGate stand unter module und unter tore.
        self.data['gruppen'][0]['tore'] = ['A']
        self.data['gruppen'][0]['tore_grund'] = {'A': 'muss rot bleiben'}
        with self.assertRaisesRegex(SystemExit, 'Modul doppelt gefuehrt: G/A'):
            tabelle(self.data, self.out)

    def test_tor_muss_seinen_grund_nennen(self):
        # Seit dem 11.12.2026 genuegt Rot nicht: Jedes Tor nennt das erwartete Fehlerbild (Text, Liste oder Axiome).
        (self.root / 'q' / 'T.lean').write_text('theorem t : False := by sorry\n', encoding='utf-8')
        g = self.data['gruppen'][0]
        g['tore'] = ['T']
        g['tore_grund'] = {'T': 'muss rot bleiben'}
        with self.assertRaisesRegex(SystemExit, 'tore_erwartet muss jedes Tor genau einmal nennen: G .*T'):
            tabelle(self.data, self.out)
        for schlecht in ({'T': ''}, {'T': []}, {'T': ['ok', '']}, {'T': {'axiome': []}}, {'T': {'axiome': ['a'], 'text': 'x'}}, {'T': 5}, {'A': 'x', 'T': 'x'}):
            g['tore_erwartet'] = schlecht
            with self.subTest(schlecht=schlecht), self.assertRaises(SystemExit):
                tabelle(self.data, self.out)
        g['tore_erwartet'] = {'T': 'declaration uses `sorry`'}
        z = tabelle(self.data, self.out)
        self.assertEqual((z['G/T']['tor_erwartet'], z['G/A']['tor_erwartet']), ('declaration uses `sorry`', None))
        g['tore_basis'] = ['X']
        with self.assertRaisesRegex(SystemExit, 'tore_basis nennt kein Tor'):
            tabelle(self.data, self.out)

    def test_negativkette(self):
        # Tore der Negativbasis werden nachsichtig gebaut; Kettenglieder sehen ihr Verzeichnis, andere Zeilen nicht.
        # Eine Zeile, die kein Tor ist, darf die Kette nicht importieren (sie koennte nie bestehen).
        for name, text in (('Dirty.lean', 'theorem bad : False := by sorry\n'), ('Chain.lean', 'import Dirty\ntheorem c : False := bad\n')):
            (self.root / 'q' / name).write_text(text, encoding='utf-8')
        g = self.data['gruppen'][0]
        g['tore'] = ['Dirty', 'Chain']
        g['tore_grund'] = {'Dirty': 'sorry', 'Chain': 'schlechtes Axiom'}
        g['tore_erwartet'] = {'Dirty': 'declaration uses `sorry`', 'Chain': {'axiome': ['sorryAx']}}
        g['tore_basis'] = ['Dirty']
        z = tabelle(self.data, self.out)
        abhaengigkeiten(z)
        self.assertEqual(sorted(rp['negativkette'](z, self.out)), ['G/Chain', 'G/Dirty'])
        self.assertEqual(z['G/Dirty']['negativ'], [self.out / 'negativ-G'])
        self.assertEqual(z['G/Chain']['negativ'], [self.out / 'negativ-G'])        # erbt das Verzeichnis ueber den Import
        self.assertEqual((z['G/A']['negativ'], z['G/C']['negativ']), ([], []))
        (self.root / 'q' / 'Strict.lean').write_text('import Chain\ntheorem s : True := by trivial\n', encoding='utf-8')
        g['module'].append('Strict')
        z = tabelle(self.data, self.out)
        abhaengigkeiten(z)
        with self.assertRaisesRegex(SystemExit, 'kein Tor ist, importiert die Negativbasis: G/Strict'):
            rp['negativkette'](z, self.out)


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

    def test_gleich_gefuehrte_namen_nur_audit_zwillingsfassungen_und_negativkontrollen(self):
        # Eine weitere Namensgleichheit oder ein Importeur eines geteilten Namens muss auffallen, nicht still vorbeilaufen.
        # Geteilt sind die Bauziele von (1) `Audit` (zwei Gruppen, verschiedener Inhalt, nirgends importiert), (2) reparierten
        # Fassungen, deren verschiedene Originale dieselbe korrigierte Datei erhalten haben (sie bauen dieselbe Quelle unter
        # demselben Hilfsnamen im Bauordner der Gruppe), (3) der beiden `lean.NegativeControl` (Tore: beide müssen scheitern,
        # keines wird importiert).
        tmp=Path(self.tmp.name)
        gleich=namensgleichheiten(self.zeilen)
        self.assertEqual({k[1] for k in gleich},{'Audit','fassungen.fcb920262202d.RadialP0','fassungen.f556b16668281.RichardsonErrorBound','lean.NegativeControl'})
        self.assertEqual(gleich[(tmp / 'bau','Audit')],['SSZ-Core/Audit','SSZ-V16/Audit'])
        self.assertEqual(gleich[(tmp / 'bau-SSZ-RadialP0','fassungen.fcb920262202d.RadialP0')],
                         ['SSZ-RadialP0/039bef9441e0.RadialP0','SSZ-RadialP0/5bcff67b4aa2.RadialP0','SSZ-RadialP0/79f4766876d1.RadialP0','SSZ-RadialP0/8c4b56770a20.RadialP0'])
        self.assertEqual(gleich[(tmp / 'bau-SSZ-TransportFehler','fassungen.f556b16668281.RichardsonErrorBound')],
                         ['SSZ-TransportFehler/33d38444681b.RichardsonErrorBound','SSZ-TransportFehler/70ed0052feca.RichardsonErrorBound'])
        self.assertEqual(gleich[(tmp / 'bau','lean.NegativeControl')],['SSZ-TraversalKernel/lean.NegativeControl','SSZ-TraversalKernelV1/lean.NegativeControl'])
        # Die geteilten Bauziele sind gerechtfertigt: Fassungen mit geteiltem Hilfsnamen bauen bytegleichen Quelltext; `Audit`
        # und die Tore haben verschiedenen Inhalt und werden nirgends importiert (prüft namensgleichheiten selbst).
        for (ordner,name),zeilen_ids in gleich.items():
            quellen={self.zeilen[i]['quelle'].read_bytes() for i in zeilen_ids}
            if name=='lean.NegativeControl':
                self.assertEqual(([self.zeilen[i]['rolle'] for i in zeilen_ids],len(quellen)),(['tor','tor'],2))
            else:
                self.assertEqual(len(quellen),1 if name!='Audit' else 2,(name,len(quellen)))

    def test_importe_wie_in_der_quittung(self):
        for r in self.quittung['module']:
            with self.subTest(modul=r['id']):
                self.assertEqual(sorted(self.zeilen[r['id']]['importe']), sorted(r['importe']))

    def test_tore_und_kontrolle_wie_in_der_quittung(self):
        # Seit dem vierzehnten Lauf genuegt fuer ein Tor nicht jedes Rot: Die Quittung traegt den vorgesehenen
        # Erwartungstext (tore_erwartet der Liste) und das gemessene Fehlerbild; ein Tor der Negativbasis (tore_basis) ist
        # nachsichtig gebaut worden, damit die Kettenglieder es importieren koennen. Die Kontrollzeile nennt Grund und Ziel.
        tore={i for i,z in self.zeilen.items() if z['rolle']=='tor'}
        self.assertEqual({r['id'] for r in self.quittung['module'] if r['status']=='OFFEN_ERWARTET_ROT'},tore)
        basis={i for i,z in self.zeilen.items() if z['negativbasis']}
        self.assertTrue(basis<=tore,basis)
        for r in self.quittung['module']:
            if r['id'] in tore:
                with self.subTest(modul=r['id']):
                    self.assertEqual(r['tor_erwartet'],self.zeilen[r['id']]['tor_erwartet'])
                    self.assertTrue(r['fehlerbild'],'Tor ohne Fehlerbild')
                    self.assertNotEqual(r['status'],'TOR_FALSCHES_FEHLERBILD')
                    self.assertEqual(r.get('basis_exit',0) if r['id'] in basis else None,0 if r['id'] in basis else None)
            elif r['rolle']=='kontrolle':
                with self.subTest(modul=r['id']):
                    self.assertEqual(r['status'],'KONTROLLE_BESTANDEN')
                    self.assertEqual((r['grund'],r['ziel']),(self.zeilen[r['id']]['grund'],self.zeilen[r['id']]['ziel']))
        # Eine Zeile, die eine Negativbasis sieht, ist selbst ein Tor (prueft negativkette); die Basis wird nur nachsichtig gebaut.
        for i,z in self.zeilen.items():
            if z['negativ']:
                self.assertIn(i,tore,i)


if __name__ == '__main__':
    unittest.main()
