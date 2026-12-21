"""Die Zahlen der README folgen der Quittung des strikten Replays und der Modulliste. Sie sind von Hand geschrieben und
waren schon veraltet („dritter strikter Lauf“, 191 Dateien, 18 Gruppen, 2 Tore), ohne dass es eine Prüfung gab."""
import json
from pathlib import Path
import re
import unittest
from collections import Counter

ROOT=Path(__file__).resolve().parents[1]
LISTENSCHLUESSEL=('tore','ausgenommen','fassungen','vorlagen','identisch','kontrollen')
TORE_L12=10   # Tore des zwoelften Laufs (Quittung zu e52942b); die drei neuen Tore gehoeren zu den 105 Dateien


def modulzeilen(liste):
    """Alle geführten Zeilen der Modulliste, verschiedene Namen je Gruppe: Module und Abhängigkeiten unter `module`,
    dazu Tore, Ausnahmen und Fassungen in eigenen Schlüsseln. Ein Name, der wie `SSZPlateauGate` unter `module` und
    `tore` steht, ist eine Zeile mit Rolle Tor (so führt ihn das Replay-Werkzeug)."""
    n=0
    for g in liste['gruppen']:
        namen={e if isinstance(e,str) else e['modul'] for e in g['module']}
        n+=len(namen | {x for k in LISTENSCHLUESSEL for x in (g.get(k) or {})})
    return n


class ReadmeNumbers(unittest.TestCase):
    def setUp(self):
        self.text=(ROOT/'README.md').read_text(encoding='utf-8')
        self.quittung=json.loads((ROOT/'forschung/belege/quittung.json').read_text(encoding='utf-8'))
        self.liste=json.loads((ROOT/'forschung/module.json').read_text(encoding='utf-8'))

    def zahl(self,muster):
        m=re.search(muster,self.text)
        self.assertIsNotNone(m,'README nennt die Zahl nicht mehr: '+muster)
        return tuple(int(x) for x in m.groups())

    def test_replay_zahlen(self):
        z=self.quittung['zahlen']
        self.assertEqual(self.zahl(r'(\d+) geprüfte Lean-Module in (\d+) Gruppen'),(z['module'],z['gruppen']))
        self.assertEqual(self.zahl(r'(\d+) diagnostizierte Theoreme, (?:alle |davon )(\d+)(?: öffentliche zusätzlich)? mit Nanoda'),(z['theoreme'],z['nanoda']))

    def test_modulliste_und_rollen(self):
        status=Counter(r['status'] for r in self.quittung['module'])
        self.assertEqual(self.zahl(r'führt (\d+) Modulzeilen in (\d+) Gruppen'),
                         (modulzeilen(self.liste),len(self.liste['gruppen'])))
        self.assertEqual(self.zahl(r'(\d+) gezählte Module, (\d+) Abhängigkeiten, (\d+) bewusst rote Tore'),
                         (status['STRENG_NANODA'],status['STRENG_DIAGNOSE'],status['OFFEN_ERWARTET_ROT']))
        # Seit dem 11.12.2026 ist keine Datei mehr ausgenommen: die 105 vom 10.12.2026 ausgeschlossenen stehen als Fassung,
        # Vorlage, Doppelgabe, Pruefaufbau oder Tor in der Liste (Lauf 12 hatte 10 Tore).
        z=self.quittung['zahlen']
        self.assertIn('keine ausgenommene Datei mehr',self.text)
        self.assertEqual(status['AUSGENOMMEN'],0)
        fassungen=sum(len(g.get('fassungen') or {}) for g in self.liste['gruppen'])
        self.assertEqual(self.zahl(r'(\d+) streng geprüfte Fassungszeilen für (\d+) Dateien'),
                         (status['STRENG_FASSUNG'],fassungen))
        self.assertIn('selbst nicht kompiliert, per Hash an die geprüfte Fassung gebunden',self.text)   # Vorlagen bestehen selbst keinen Compile
        # Die 79 Dateien der Fassungszeilen, gemessen an Quittung und Aussagen-Abgleich: reparierte Fassungen (Quelle unter
        # forschung/fassungen-korrigiert/), darunter solche mit geänderter Aussage oder Definitionsrumpf; unveränderte
        # Dateien unter Hilfsname oder eigenem Bauordner; Prüfskripte, die je Gegenstand eine Zeile haben.
        zeilen=[r for r in self.quittung['module'] if r['rolle']=='fassung']
        repariert={r['pfad'] for r in zeilen if r['pfad'].startswith('forschung/fassungen-korrigiert/')}
        pruefstuecke={r['id'].split('@')[0] for r in zeilen if '@' in r['id']}
        unveraendert={r['id'] for r in zeilen if '@' not in r['id'] and r['pfad'] not in repariert}
        unveraendert_pfade={r['pfad'] for r in zeilen if '@' not in r['id'] and r['pfad'] not in repariert}
        abgleich=json.loads((ROOT/'forschung/belege/aussagen-abgleich-20261210.json').read_text(encoding='utf-8'))['dateien']
        mit_abweichung={d['repo'] for d in abgleich if d['abweichungen']} & repariert
        self.assertEqual(self.zahl(r'– (\d+) separat versionierte reparierte Fassungen \((\d+) davon mit dokumentierter Aussageänderung\), '
                                   r'(\d+) unveränderte Dateien unter Hilfsname oder eigenem Bauordner, (\d+) Prüfskripte je gegen drei Fassungen –'),
                         (len(repariert),len(mit_abweichung),len(unveraendert),len(pruefstuecke)))
        self.assertEqual(len(repariert|unveraendert_pfade)+len(pruefstuecke),fassungen)   # 35 + 42 + 2 = 79 Dateien
        self.assertTrue(all(len(v['gegen'])==3 for g in self.liste['gruppen'] for v in (g.get('fassungen') or {}).values()
                            if isinstance(v,dict) and v.get('gegen')),'„je gegen drei Fassungen“ gilt nicht für jedes Prüfskript')
        self.assertEqual(self.zahl(r'(\d+) Vorlagen \(Originale dokumentierter Korrekturen: '), (status['VORLAGE_GEPRUEFT'],))
        # Seit dem vierzehnten Lauf kommt ein Tor hinzu, das nie zu den 105 gehörte: der rote Stummel mit Doppelendung
        # `.red.lean` (eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb). Er bleibt aus der Summe heraus und ist in
        # der README mit Namen genannt.
        tore=[r for r in self.quittung['module'] if r['status']=='OFFEN_ERWARTET_ROT']
        # Die beiden letzten V25-Tore aus 0f96326 müssen jetzt als geprüfte Module vorliegen.
        v25={r['modul']: r for r in self.quittung['module'] if r['gruppe']=='SSZ-V25'}
        self.assertEqual(len(v25), 28)
        self.assertEqual({r['status'] for r in v25.values()}, {'STRENG_NANODA'})
        for name in ('SpiralScalingBounds', 'SegmentationReconstruction2', 'CatMapErgodicity',
                     'CatMapDynamicsErgodicErratum', 'SagnacAberration', 'InverseScattering'):
            self.assertGreater(v25[name]['theoreme'], 0)
            self.assertEqual(v25[name]['nanoda'], v25[name]['theoreme'])
            self.assertIn(name, self.text)
        zusatz=sorted(r['id'].split('/',1)[1] for r in tore if r['id'].endswith('.red') or r['gruppe']=='SSZ-V25')
        self.assertEqual(zusatz,['ClosureEvaluatorSoundness.red'])
        for name in zusatz:
            self.assertIn('`'+name+'`',self.text)
        self.assertEqual(self.zahl(r'(\d+) bytegleiche Doppelgaben, (\d+) bestandener Axiom-Prüfaufbau – zusammen mit den (\d+) neuen bewusst roten Toren die (\d+) am 10\.12\.2026 ausgeschlossenen Dateien'),
                         (status['IDENTISCH_STRENG'],status['KONTROLLE_BESTANDEN'],status['OFFEN_ERWARTET_ROT']-TORE_L12-len(zusatz),105))
        # 105 Dateien: die 79 der Fassungszeilen plus Vorlagen, Doppelgaben, Prüfaufbau und die drei neuen Tore.
        self.assertEqual(fassungen+status['VORLAGE_GEPRUEFT']+status['IDENTISCH_STRENG']+status['KONTROLLE_BESTANDEN']
                         +status['OFFEN_ERWARTET_ROT']-TORE_L12-len(zusatz),105)
        # Jede Zeile der Quittung ist ein Eintrag der Modulliste – Modul, Abhaengigkeit, Tor, Fassung, Vorlage, Doppelgabe oder
        # Pruefaufbau – und umgekehrt. Ein Pruefstueck mit `gegen` steht je Gegenstand einmal in der Quittung (Kennung mit `@`).
        ids=[r['id'] for r in self.quittung['module']]
        self.assertEqual(len(ids),len(set(ids)))
        self.assertEqual(len({i.split('@')[0] for i in ids}),modulzeilen(self.liste))

class DokuNenntWerkzeuge(unittest.TestCase):
    """Die Pflegeanleitung muss jedes Werkzeug des Release-Tors nennen (am 10.12.2026 fehlten dort neun der 21)."""

    def test_pflegeanleitung_nennt_jedes_werkzeug(self):
        import runpy
        gate=runpy.run_path(str(ROOT/'tools/check_release.py'))
        pflege=(ROOT/'docs/PFLEGE.md').read_text(encoding='utf-8')
        for tool,*_ in gate['TEILPRUEFUNGEN']:
            with self.subTest(tool=tool):
                self.assertIn('tools/'+tool,pflege)
        self.assertIn('build_source_inventory.py --voll',pflege.replace('\n',' '))
        self.assertIn('build_manifest.py',pflege)
        # Die Nachstellung des Runners gehört zum Push; die Anleitung muss das Werkzeug nennen.
        self.assertIn('tools/simulate_runner.sh',pflege)

class AuditStand(unittest.TestCase):
    """Die Schlusszeile des Tors nennt Ziel A (Audit-Vollständigkeit) getrennt: Ein grünes Tor heißt nicht fertige Arbeit."""

    def test_geforderte_und_auditierte_einheiten(self):
        import runpy
        import tempfile
        stand=runpy.run_path(str(ROOT/'tools/check_release.py'))['audit_stand']
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); (root/'forschung/abdeckung/claims').mkdir(parents=True)
            (root/'forschung/abdeckung/EINHEITEN.json').write_text(json.dumps({'D1':{'audit':'gefordert'},'D2':{'audit':'gefordert'},'D3':{'audit':'optional'}}))
            for name in ('D1','D9','D3.json.wip'):
                (root/'forschung/abdeckung/claims'/(name if name.endswith('.wip') else name+'.json')).write_text('{}')
            self.assertEqual(stand(root),(1,2,['D2']))
            (root/'forschung/abdeckung/claims/D2.json').write_text('{}')
            self.assertEqual(stand(root),(2,2,[]))


if __name__=='__main__':
    unittest.main()
