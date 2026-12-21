"""Der Replay-Workflow (.github/workflows/lean-replay.yml) vergleicht seine frische Quittung streng mit der archivierten
forschung/belege/quittung.json, auch im Feld `belegverzeichnis`. Diesen Namen übergibt der Workflow von Hand; weicht er
vom archivierten Verzeichnis ab, läuft der Replay auf dem Runner zwar vollständig, endet aber rot. Anlass am 19.12.2026:
Push 1d796a0, rund 100 Minuten Lauf, einzige Abweichung `belege/replay-20261211` != `belege/replay-20261219`; in jedem
anderen verglichenen Feld stimmte die Runner-Quittung mit der archivierten überein. Diese Gegenprobe fasst das ohne
Lean-Lauf: Der Name im Workflow ist der der archivierten Quittung, das Verzeichnis liegt im Repo, seine Quittung ist
bytegleich mit der archivierten, und der Vergleich führt das Feld."""
import importlib.util
import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def vergleichsmodul():
    spec = importlib.util.spec_from_file_location('compare_receipt', ROOT / 'tools/compare_receipt.py')
    assert spec is not None and spec.loader is not None
    modul = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(modul)
    return modul


class replay_workflow(unittest.TestCase):
    def test_belegverzeichnis_wie_in_der_archivierten_quittung(self):
        text = (ROOT / '.github/workflows/lean-replay.yml').read_text(encoding='utf-8')
        funde = re.findall(r'--belegverzeichnis\s+(\S+)', text)
        self.assertEqual(len(funde), 1, funde)
        archiv = (ROOT / 'forschung/belege/quittung.json').read_bytes()
        self.assertEqual(funde[0], json.loads(archiv.decode('utf-8'))['belegverzeichnis'])
        self.assertTrue(funde[0].startswith('belege/') and '..' not in funde[0], funde[0])
        im_verzeichnis = ROOT / 'forschung' / funde[0] / 'quittung.json'
        self.assertTrue(im_verzeichnis.is_file(), str(im_verzeichnis))
        self.assertEqual(im_verzeichnis.read_bytes(), archiv)

    def test_vergleich_fuehrt_das_feld(self):
        self.assertIn('belegverzeichnis', vergleichsmodul().STRENG)


if __name__ == '__main__':
    unittest.main()
