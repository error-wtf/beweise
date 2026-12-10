"""Die Nachstellung des Runners (tools/simulate_runner.sh) muss dem Release-Tor-Workflow folgen: Was der Workflow auf dem
GitHub-Runner ausführt, führt auch die Nachstellung aus – sonst bestünde sie etwas anderes als die CI (Anlass am
10.12.2026: Ein Push war im Schritt „Gegenproben“ rot, weil die Nachstellung ausgelassen wurde; mit dem Werkzeug ist sie
Teil jedes Snapshots). Geprüft ohne Lauf (der braucht unshare): das Skript ist gültiges Bash und enthält jeden Befehl,
den `.github/workflows/release-gate.yml` ausführt."""
import re
import subprocess as sp
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def workflow_schritte(text):
    """Die Befehle hinter jedem `run:` des Workflows (auch mehrzeilig)."""
    schritte, zeilen = [], text.splitlines()
    for i, zeile in enumerate(zeilen):
        m = re.match(r'^(\s*)(?:-\s+)?run:\s*(.*)$', zeile)      # auch `- run: …` in einer Schrittliste
        if not m:
            continue
        einzug, befehl = len(m[1]), m[2].strip()
        if befehl in ("''", '""'):
            befehl = ''
        if befehl in ('|', '>'):
            teile = []
            for folge in zeilen[i + 1:]:
                if folge.strip() and len(folge) - len(folge.lstrip()) <= einzug:
                    break
                teile.append(folge.strip())
            befehl = ' '.join(teile)
        if befehl:
            schritte.append(befehl)
    return schritte


class simulate_runner(unittest.TestCase):
    def test_skript_ist_gueltiges_bash(self):
        skript = ROOT / 'tools/simulate_runner.sh'
        self.assertTrue(skript.is_file())
        sp.run(['bash', '-n', str(skript)], check=True)

    def test_fuehrt_jeden_schritt_des_release_tor_workflows_aus(self):
        skript = ' '.join((ROOT / 'tools/simulate_runner.sh').read_text(encoding='utf-8').split())
        workflow = (ROOT / '.github/workflows/release-gate.yml').read_text(encoding='utf-8')
        schritte = workflow_schritte(workflow)
        self.assertGreaterEqual(len(schritte), 2)
        for schritt in schritte:
            with self.subTest(schritt=schritt):
                self.assertIn(schritt, skript)

    def test_workflow_schritte_werden_gelesen(self):
        """Die Leserroutine erkennt einzeilige und mehrzeilige run-Blöcke."""
        beispiel = 'jobs:\n  a:\n    steps:\n      - run: echo eins\n      - name: x\n        run: |\n          echo zwei\n          echo drei\n      - run: \'\'\n'
        self.assertEqual(workflow_schritte(beispiel), ['echo eins', 'echo zwei echo drei'])


if __name__ == '__main__':
    unittest.main()
