"""Prüfung von tools/build_verification.py: die gespeicherten Verifikationsberichte müssen dem Stand der Quittung und der
Typprotokolle entsprechen, und die berichteten Zahlen müssen sich aus den Belegen rechnen."""
import json
import runpy
import subprocess
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class VerificationReportTests(unittest.TestCase):
    def test_reports_are_current(self):
        r = subprocess.run(['python3', '-IB', str(ROOT / 'tools/build_verification.py'), '--check'], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-2000:])
        self.assertIn('VERIFICATION_OK', r.stdout)

    def test_counts_add_up(self):
        k = json.loads((ROOT / 'forschung/abdeckung/LEAN_KERNEL_VERIFICATION.json').read_text(encoding='utf-8'))
        n = json.loads((ROOT / 'forschung/abdeckung/NANODA_VERIFICATION.json').read_text(encoding='utf-8'))
        q = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
        self.assertEqual(len(k['saetze']), k['zahlen']['saetze_im_typprotokoll'])
        self.assertEqual(Counter(s['kernel'] for s in k['saetze'])['LEAN_OK'], k['zahlen']['LEAN_OK'])
        self.assertTrue(all(not s['fremde_axiome'] for s in k['saetze']))
        a = Counter(s['nanoda'] for s in n['saetze'])
        self.assertEqual(sum(a.values()), len(n['saetze']))
        # Zwei Zählungen der Quittung, die nicht vermischt werden: `zahlen` zählt nur die gezählten Module (Rollen forschung
        # und nachtrag; das sind die Zahlen der README). Fassungszeilen bestehen dieselben drei Schichten, stehen aber nicht
        # in `zahlen`. Der Verifikationsbericht zählt alle Zeilen mit Typprotokoll, also gezählte Module, Fassungen und Basis.
        zeilen = q['module']
        status = Counter(r['status'] for r in zeilen)
        z = q['zahlen']
        self.assertEqual(len(zeilen), z['module'] + z['basis'] + z['tore'] + z['fassungen'] + z['identisch'] + z['vorlagen'] + z['kontrollen'] + z['ausgenommen'])
        self.assertEqual((z['module'], z['basis'], z['tore'], z['fassungen'], z['identisch'], z['vorlagen'], z['kontrollen']),
                         (status['STRENG_NANODA'], status['STRENG_DIAGNOSE'], status['OFFEN_ERWARTET_ROT'], status['STRENG_FASSUNG'],
                          status['IDENTISCH_STRENG'], status['VORLAGE_GEPRUEFT'], status['KONTROLLE_BESTANDEN']))
        gezaehlt = [r for r in zeilen if r['rolle'] in ('forschung', 'nachtrag')]
        self.assertEqual({r['status'] for r in gezaehlt}, {'STRENG_NANODA'})
        self.assertEqual(sum(r['theoreme'] for r in gezaehlt), z['theoreme'])
        self.assertEqual(sum(r['nanoda'] for r in gezaehlt), z['nanoda'])
        self.assertEqual(sum(r['theoreme'] for r in gezaehlt), z['nanoda'])                     # auch private Sätze werden mit Nanoda geprüft
        typ = [r for r in zeilen if 'typen_sha256' in r and r['status'].startswith('STRENG')]
        for r in typ:
            r.setdefault('nanoda', 0)                     # Basiszeilen haben keinen Nanoda-Lauf und kein Feld
        self.assertEqual({r['status'][:6] for r in zeilen if 'typen_sha256' in r}, {'STRENG'})
        self.assertEqual(len(n['saetze']), sum(r['theoreme'] for r in typ))
        self.assertEqual(n['zahlen']['nanoda_laut_quittung'], sum(r['nanoda'] for r in typ))
        self.assertEqual(n['zahlen']['privat_laut_quittung'], sum(r['privat'] for r in typ))
        nano = [r for r in typ if r['status'] != 'STRENG_DIAGNOSE']
        self.assertEqual(a['NICHT_GEPRUEFT'], 0)                                                  # auch Basis- und Privatsätze werden mit Nanoda geprüft
        self.assertEqual(a['NANODA_OK'], sum(r['theoreme'] for r in typ))
        self.assertEqual(a['NANODA_MODUL_TEILGEPRUEFT'], 0)
        self.assertEqual(sum(r['nanoda'] for r in nano), sum(r['theoreme'] for r in nano))
        self.assertEqual(set(a), {'NANODA_OK'})

    def test_m1_rejects_wrong_evidence(self):
        verify = runpy.run_path(str(ROOT / 'tools/build_verification.py'))['korrekturfassung']
        q = json.loads((ROOT / 'forschung/belege/quittung.json').read_bytes())
        mods = {m['id']: m for m in q['module']}
        z = next(z for z in json.loads((ROOT / 'forschung/abdeckung/ANALYTIC_TARGETS_STATUS.json')
                 .read_bytes())['ziele'] if z['id'] == 'T01')
        key = 'SSZ-GM-Korrektur/' + z['korrekturfassung_m1']['modul']
        def status(modules):
            return verify(z, q, modules, z['zieltyp_quelltext'])['status']
        self.assertEqual(status(mods), 'BEWIESEN')
        for field in ('source_sha256', 'typen_sha256', 'nanoda_log_sha256', 'nanoda', 'status'):
            with self.subTest(field=field):
                self.assertEqual(status({**mods, key: {**mods[key], field: None}}), 'UNBELEGT')
        z['korrekturfassung_m1']['satz'] = 'SSZ.M1.flat_endpoint_minimum'
        self.assertEqual(status(mods), 'UNBELEGT')

    def test_corrected_implementation_is_separate(self):
        # Der historische Stand (M0) und die Korrekturfassung (M1) werden getrennt geführt: Jedes in ANALYTISCHE_ZIELE.json mit
        # `korrekturfassung_m1` geführte Ziel ist im Replay belegt (Zieltyp wortgleich, STRENG_NANODA, Standardaxiome), jedes andere
        # führt keinen M1-Eintrag; die Tore des historischen Standes bleiben rot.
        ziele = json.loads((ROOT / 'forschung/abdeckung/ANALYTIC_TARGETS_STATUS.json').read_text(encoding='utf-8'))['ziele']
        q = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
        erlaubt = {'propext', 'Classical.choice', 'Quot.sound'}
        m1 = [z for z in ziele if z['korrekturfassung_m1']]
        self.assertEqual(sorted(z['id'] for z in m1), [f'T{i:02d}' for i in range(1, 9)])
        for z in ziele:
            k = z['korrekturfassung_m1']
            if k is None:
                self.assertEqual(z['verifikation'], 'NONE')
                continue
            self.assertEqual(k['status'], 'BEWIESEN')
            self.assertTrue(k['zieltyp_wortgleich'])
            self.assertEqual(k['modul_status'], 'STRENG_NANODA')
            self.assertTrue(set(k['axioms']) <= erlaubt, k['axioms'])
            self.assertTrue(k['typ'].rstrip().endswith(z['name'] + ' p'))
            zeile = next(r for r in q['module'] if r['gruppe'] == 'SSZ-GM-Korrektur' and r['modul'] == k['modul'])
            self.assertEqual(zeile['source_sha256'], k['quelle_sha256'])


if __name__ == '__main__':
    unittest.main()
