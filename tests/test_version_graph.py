"""Gegenproben für den Versionsgraphen (tools/build_version_graph.py): die echte Eingabe besteht
vollständig (D-Knoten gegen EINHEITEN.json und Inventar, Lean-Knoten gegen forschung/module.json,
Kanten mit Belegen, zyklusfrei auf vorgaenger/vorlage/kopie), und jedes Tor weist ab: doppelte
Kennungen, veränderte Einheiten- oder Modulangaben, Selbstschleifen, Doppelkanten, Kanten ohne
Beleg, eingefügte Zyklen und eine veränderte gespeicherte Ausgabe unter --check."""
import contextlib
import importlib.util
import io
import json
import shutil
import tempfile
import unittest
import unittest.mock
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('build_version_graph', ROOT / 'tools/build_version_graph.py')
assert spec is not None and spec.loader is not None
vg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vg)


def kopie(wert):
    return json.loads(json.dumps(wert))


class VersionGraphTests(unittest.TestCase):
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        cls.eingabe, cls.einheiten, cls.module = vg.laden()
        # bauen() ist das Gesamttor: es läuft hier über den echten Datenbestand (früher Abbruch
        # bei leerer Zyklusfundstelle, der IndexError in fund[0], wäre hier ein Testfehler).
        cls.graph, cls.geschichte = vg.bauen(cls.eingabe, cls.einheiten, cls.module)

    def test_bauen_auf_echten_daten_und_zahlen(self):
        z = self.graph['zahlen']
        self.assertEqual(z['knoten'], 101)
        self.assertEqual(z['knoten_je_art'], {'manuskript_pdf': 27, 'manuskript_tex': 18,
                                             'forschungsbericht_pdf': 8, 'originalarbeit_pdf': 24,
                                             'abbildung_pdf': 2, 'sonstiges_pdf': 1, 'lean_gruppe': 21})
        self.assertEqual(z['kanten'], 91)
        self.assertEqual(z['kanten_je_art'], {'vorgaenger_fassung': 32, 'fassung_in_gesamtmanuskript': 24,
                                              'formalisiert_durch': 24, 'vorlage_von': 0, 'kopie_von': 0,
                                              'originalarbeit_zu': 11, 'bericht_ueber': 0})
        self.assertEqual(z['ungeklaert'], 12)

    def test_kennungen_eindeutig(self):
        ids = [k['id'] for k in self.eingabe['knoten']]
        self.assertEqual(len(set(ids)), len(ids))
        verdoppelt = self.eingabe['knoten'] + [kopie(self.eingabe['knoten'][0])]
        with self.assertRaises(SystemExit):
            vg.knoten_index(verdoppelt)

    def test_d_knoten_stimmen_mit_einheiten_und_inventar(self):
        d_knoten = [k for k in self.eingabe['knoten'] if not k['id'].startswith(vg.LEAN_PRÄFIX)]
        self.assertEqual(len(d_knoten), 80)
        hashs = vg.inventar_hashs()
        vg.prüfe_d_knoten(d_knoten, self.einheiten, hashs)   # echte Daten bestehen
        for k in d_knoten:
            e = self.einheiten[k['id']]
            self.assertEqual(k['datei']['pfad'], e['dokument']['pfad'], k['id'])
            self.assertEqual(k['datei']['sha256'], e['dokument']['sha256'], k['id'])
            self.assertIn(e['dokument']['sha256'], hashs, k['id'])
        verdorben = kopie(d_knoten)
        verdorben[0]['datei'] = {'pfad': '/pfad/geaendert.pdf', 'sha256': '00' * 32}
        with self.assertRaises(SystemExit):
            vg.prüfe_d_knoten(verdorben, self.einheiten, hashs)
        fremd = kopie(d_knoten)
        fremd[0]['id'] = 'D999'
        with self.assertRaises(SystemExit):
            vg.prüfe_d_knoten(fremd, self.einheiten, hashs)

    def test_lean_knoten_stimmen_mit_module_json(self):
        lean = [k for k in self.eingabe['knoten'] if k['id'].startswith(vg.LEAN_PRÄFIX)]
        self.assertEqual(len(lean), 21)
        vg.prüfe_lean_knoten(lean, self.module)              # echte Daten bestehen
        gruppen = {g['id']: g for g in self.module['gruppen']}
        for k in lean:
            g = gruppen[k['id'][len(vg.LEAN_PRÄFIX):]]
            self.assertEqual(k['titel'], g['titel'], k['id'])
            self.assertEqual(k['module_anzahl'], len(g['module']), k['id'])
            self.assertEqual(k['korrekturen_anzahl'], len(g.get('korrekturen', [])), k['id'])
        verdorben = kopie(lean)
        verdorben[0]['module_anzahl'] += 1
        with self.assertRaises(SystemExit):
            vg.prüfe_lean_knoten(verdorben, self.module)
        unbekannt = kopie(lean)
        unbekannt[0]['id'] = 'LEAN:GIBT_ES_NICHT'
        with self.assertRaises(SystemExit):
            vg.prüfe_lean_knoten(unbekannt, self.module)

    def test_kanten_geschlossen_und_belegt(self):
        index = vg.knoten_index(self.eingabe['knoten'])
        vg.prüfe_kanten(self.eingabe['kanten'], index)       # echte Daten bestehen
        for a in self.eingabe['kanten']:
            self.assertIn(a['von'], index, a)
            self.assertIn(a['nach'], index, a)
            self.assertTrue(a['beleg'].strip(), a)
        selfloops = kopie(self.eingabe['kanten'])
        selfloops.append({'von': 'D016', 'nach': 'D016', 'art': 'vorgaenger_fassung', 'beleg': 'x'})
        with self.assertRaises(SystemExit):
            vg.prüfe_kanten(selfloops, index)
        doppelt = kopie(self.eingabe['kanten'])
        doppelt.append(kopie(self.eingabe['kanten'][0]))
        with self.assertRaises(SystemExit):
            vg.prüfe_kanten(doppelt, index)
        ohne_beleg = kopie(self.eingabe['kanten'])
        ohne_beleg[0]['beleg'] = '   '
        with self.assertRaises(SystemExit):
            vg.prüfe_kanten(ohne_beleg, index)
        fremd = kopie(self.eingabe['kanten'])
        fremd.append({'von': 'D016', 'nach': 'D999', 'art': 'vorgaenger_fassung', 'beleg': 'x'})
        with self.assertRaises(SystemExit):
            vg.prüfe_kanten(fremd, index)

    def test_graph_zyklusfrei_und_zyklen_werden_erkannt(self):
        self.assertEqual(vg.zyklen_suchen(self.eingabe['kanten']), [])
        # Synthetischer Zyklus: zur bestehenden Kante D018->D016 (vorgaenger_fassung) wird die
        # Rückkante ergänzt; die Suche meldet genau diesen Zyklus (Start beim kleinsten Knoten).
        mit_zyklus = kopie(self.eingabe['kanten'])
        mit_zyklus.append({'von': 'D016', 'nach': 'D018', 'art': 'vorgaenger_fassung', 'beleg': 'Gegenprobe'})
        fund = vg.zyklen_suchen(mit_zyklus)
        self.assertEqual(len(fund), 1)
        self.assertEqual(fund[0], ['D016', 'D018', 'D016'])
        # bauen() weist denselben Zyklus ab (keine versteckte Toleranz).
        verdorben = kopie(self.eingabe)
        verdorben['kanten'] = mit_zyklus
        with self.assertRaises(SystemExit):
            vg.bauen(verdorben, self.einheiten, self.module)

    def test_check_und_schreiblauf_legen_gespeicherte_ausgabe_fest(self):
        gespeichert_g = vg.GRAPH.read_text(encoding='utf-8')
        gespeichert_h = vg.GESCHICHTE.read_text(encoding='utf-8')
        with tempfile.TemporaryDirectory() as td:
            g = Path(td) / 'SOURCE_VERSION_GRAPH.json'
            h = Path(td) / 'VERSION_HISTORY_AND_PROVENANCE.md'
            schreiben = ['build_version_graph.py']
            pruefen = ['build_version_graph.py', '--check']
            with unittest.mock.patch.object(vg, 'GRAPH', g), \
                 unittest.mock.patch.object(vg, 'GESCHICHTE', h), \
                 contextlib.redirect_stdout(io.StringIO()):
                # Schreiblauf in ein leeres Ziel: erzeugt genau den gespeicherten Stand
                with unittest.mock.patch('sys.argv', schreiben):
                    self.assertEqual(vg.main(), 0)
                self.assertEqual(g.read_text(encoding='utf-8'), gespeichert_g)
                self.assertEqual(h.read_text(encoding='utf-8'), gespeichert_h)
                # --check auf unveränderter Kopie besteht
                with unittest.mock.patch('sys.argv', pruefen):
                    self.assertEqual(vg.main(), 0)
                # veränderte Graphdatei wird unter --check erkannt und abgewiesen
                g.write_text(gespeichert_g.replace('"schema_version": 1', '"schema_version": 2'),
                             encoding='utf-8')
                with unittest.mock.patch('sys.argv', pruefen), \
                     self.assertRaises(SystemExit) as cm:
                    vg.main()
                self.assertIn('stored graph is stale', str(cm.exception))
                # veränderte Geschichtsseite wird erkannt und abgewiesen
                g.write_text(gespeichert_g, encoding='utf-8')
                h.write_text(gespeichert_h + '\n', encoding='utf-8')
                with unittest.mock.patch('sys.argv', pruefen), \
                     self.assertRaises(SystemExit) as cm:
                    vg.main()
                self.assertIn('stored history page is stale', str(cm.exception))
                # fehlende Ausgabe unter --check wird erkannt
                g.unlink(); h.unlink()
                with unittest.mock.patch('sys.argv', pruefen), \
                     self.assertRaises(SystemExit) as cm:
                    vg.main()
                self.assertIn('stored graph or history missing', str(cm.exception))


if __name__ == '__main__':
    unittest.main()
