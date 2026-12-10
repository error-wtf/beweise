"""Anbindung der Bash-Prüfung für tools/fix_research_permissions.sh an die übliche Testliste. Die eigentliche Prüfung
ist Bash (tests/fix_research_permissions_pruefung.sh); hier kommen nur drei einfache Gegenproben dazu: Syntax,
unzulässige Wurzeln und die bytegleiche Ausführungskopie in /home/error/Dokumente."""
import os
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKRIPT = ROOT / 'tools/fix_research_permissions.sh'
PRUEFUNG = ROOT / 'tests/fix_research_permissions_pruefung.sh'
ORTSKOPIE = Path('/home/error/Dokumente/fix_research_permissions.sh')
ALS_ROOT = 'laufen als root: die Prüfung arbeitet ohne root an eigenen Dateien'
KEIN_HOME = '/home/error ist auf diesem Rechner nicht vorhanden (frischer Klon, CI)'


class RepairScriptTests(unittest.TestCase):
    @unittest.skipIf(os.getuid() == 0, ALS_ROOT)
    @unittest.skipIf(not os.access('/home/error', os.W_OK), KEIN_HOME)
    def test_bash_pruefung(self):
        r = subprocess.run(['bash', str(PRUEFUNG)], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-2000:])

    def test_script_passes_bash_n(self):
        self.assertEqual(subprocess.run(['bash', '-n', str(SKRIPT)], capture_output=True).returncode, 0)

    def test_script_refuses_forbidden_roots(self):
        for wurzel in ('/etc', '/home/error', '/home/error/Dokumente', '/home/error/.ssh'):
            r = subprocess.run(['bash', str(SKRIPT), '--dry-run', '--wurzel', wurzel, '--log', '/dev/null'],
                               capture_output=True, text=True)
            self.assertEqual(r.returncode, 1, wurzel)
            self.assertIn('FEHLER', r.stderr + r.stdout, wurzel)

    @unittest.skipIf(not ORTSKOPIE.is_file(), 'Ausführungskopie liegt nur auf dem Rechner des Nutzers')
    def test_local_execution_copy_is_identical(self):
        self.assertEqual(ORTSKOPIE.read_bytes(), SKRIPT.read_bytes(),
                         'die Ausführungskopie in /home/error/Dokumente weicht von der Repo-Fassung ab')


if __name__ == '__main__':
    unittest.main()
