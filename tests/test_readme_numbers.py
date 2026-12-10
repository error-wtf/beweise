"""Die Zahlen der README folgen der Quittung des strikten Replays und der Modulliste. Sie sind von Hand geschrieben und
waren schon veraltet („dritter strikter Lauf“, 191 Dateien, 18 Gruppen, 2 Tore), ohne dass es eine Prüfung gab."""
import json
from pathlib import Path
import re
import unittest
from collections import Counter

ROOT=Path(__file__).resolve().parents[1]
LISTENSCHLUESSEL=('tore','ausgenommen','fassungen','vorlagen','identisch','kontrollen')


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
        self.assertIsNotNone(muster and m,'README nennt die Zahl nicht mehr: '+muster)
        return tuple(int(x) for x in m.groups())

    def test_replay_zahlen(self):
        z=self.quittung['zahlen']
        self.assertEqual(self.zahl(r'(\d+) geprüfte Lean-Module in (\d+) Gruppen'),(z['module'],z['gruppen']))
        self.assertEqual(self.zahl(r'(\d+) diagnostizierte Theoreme, davon (\d+) öffentliche zusätzlich mit Nanoda'),(z['theoreme'],z['nanoda']))

    def test_modulliste_und_rollen(self):
        status=Counter(r['status'] for r in self.quittung['module'])
        self.assertEqual(self.zahl(r'führt (\d+) Modulzeilen in (\d+) Gruppen'),
                         (modulzeilen(self.liste),len(self.liste['gruppen'])))
        self.assertEqual(self.zahl(r'(\d+) gezählte Module, (\d+) Abhängigkeiten, (\d+) bewusst rote Tore, (\d+) ausgenommene'),
                         (status['STRENG_NANODA'],status['STRENG_DIAGNOSE'],status['OFFEN_ERWARTET_ROT'],status['AUSGENOMMEN']))
        # Jede Zeile der Quittung ist ein Eintrag der Modulliste – Modul, Tor oder eine Ausnahme – und umgekehrt.
        self.assertEqual(sum(status.values()),modulzeilen(self.liste))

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
