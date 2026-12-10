"""Gegenprobe für jeden Erzeuger mit --check: kein künstlich grünes Prüftor.

In einer Kopie des Arbeitsbaums (ohne .git, .lake; mit einer frischen Git-Einrichtung) wird jedes Werkzeug einmal
schreibend laufen gelassen; die dabei neu geschriebenen Dateien sind seine Ausgaben. Für jedes Werkzeug gilt:
  - der Schreiblauf erzeugt bytegleich den gespeicherten Stand (sonst prüft --check etwas anderes, als der Schreiblauf tut);
  - --check weist eine veränderte Ausgabe ab (bis zu drei Ausgaben je Werkzeug: erste, letzte, größte).
Werkzeuge, die die gespeicherte Ausgabe nicht neu erzeugen, sondern Stichproben nehmen, müssen eine veränderte Eingabe
abweisen (die Inventur: eine Repo-Datei, deren Hash sie festhält).
Ist der Grundlauf rot, weil der Arbeitsbaum veraltete Ausgaben enthält, wird das Werkzeug übergangen (das Release-Tor
meldet den veralteten Stand selbst; hier geht es um die Verteidigungskraft von --check). Das Repo bleibt unverändert.

Ohne örtliche Forschungsbestände (frischer Klon, CI) kann der Schreiblauf der drei Werkzeuge in SCHREIBEN_BRAUCHT_BESTAND
den gespeicherten Stand nicht erneuern (ihm fehlen die Originalfassungen, die Textgrundlagen der Auditdateien und die
Toolchain). Dort entfällt der Bytegleichheits-Vergleich; die Abwehrprüfung läuft an den gespeicherten Ausgaben, deren Namen
fest stehen, damit --check auch auf solchen Rechnern eine veränderte Fassung abweisen muss. Mit Beständen am Rechner gelten
die strengeren Regeln für alle Werkzeuge."""
import hashlib
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]
WERKZEUGE=('build_evidence_index.py','build_contributions.py','build_catalogue.py','build_mathverify_catalogue.py',
        'build_rh_roadmap.py','build_ssz_index.py','build_ssz_related_index.py','build_research_register.py',
        'compare_statements.py','verify_versions.py','build_source_inventory.py','check_coverage.py','build_verification.py',
        'classify_unverified.py','register_originals.py','build_toolchain_locks.py','build_correction_register.py',
        'build_version_graph.py')
# Braucht die Originaldateien auf dem Rechner; ohne jede Forschungswurzel (frischer Klon, CI) geht check_release.py ihn weg.
ORTLICH={'register_originals.py'}
# --check vergleicht hier nicht mit einem Neuauschnitt (die Inventur wird nur mit --voll geschrieben), sondern prüft Stichproben.
NUR_EINGABE={'build_source_inventory.py'}
# Der Schreiblauf dieser Werkzeuge liest örtliche Bestände; ohne sie (keine Forschungswurzel am Rechner) bleibt nur die
# Abwehrprüfung an ihren gespeicherten Ausgaben.
SCHREIBEN_BRAUCHT_BESTAND={
    'verify_versions.py':('quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json',),
    'check_coverage.py':('forschung/abdeckung/MANUSCRIPT_PROOF_COVERAGE.json','forschung/abdeckung/MANUSCRIPT_PROOF_COVERAGE.md'),
    'build_toolchain_locks.py':('forschung/abdeckung/TOOLCHAIN_LOCKS.json','forschung/abdeckung/TOOLCHAIN_LOCKS.md'),
}
PRO_WERKZEUG=3


def sha(pfad):
    return hashlib.sha256(Path(pfad).read_bytes()).hexdigest()


def verfaelschen(inhalt):
    """Eine gültig bleibende, aber erkennbare Veränderung: oben ein zusätzliches Feld beziehungsweise Element, bei Text eine Zeile."""
    if inhalt.lstrip().startswith(b'{'):
        i=inhalt.index(b'{')
        return inhalt[:i+1]+b'"__gegenprobe__": 0,'+inhalt[i+1:]
    if inhalt.lstrip().startswith(b'['):
        i=inhalt.index(b'[')
        return inhalt[:i+1]+b'"__gegenprobe__",'+inhalt[i+1:]
    return b'GEGENPROBE\n'+inhalt


class CheckModes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not shutil.which('git'):
            raise unittest.SkipTest('git fehlt')
        cls.tmp=tempfile.TemporaryDirectory(prefix='beweise-checkmodi-')
        kopie=Path(cls.tmp.name)/'beweise'
        shutil.copytree(ROOT,kopie,ignore=shutil.ignore_patterns('.git','.lake','__pycache__','.audit'))
        git=['git','-C',str(kopie),'-c','user.name=Gegenprobe','-c','user.email=gegenprobe@example.invalid','-c','commit.gpgsign=false']
        sp.run(git+['init','-q'],check=True)
        sp.run(git+['add','-A'],check=True)
        sp.run(git+['commit','-q','-m','Arbeitsstand'],check=True)
        cls.kopie=kopie
        gate=runpy.run_path(str(kopie/'tools/check_release.py'))
        cls.bestand=gate['bestand_vorhanden'](gate['forschungswurzeln'](kopie/'tools/fix_research_permissions.sh'))

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def lauf(self,werkzeug,schreiben):
        cmd=[sys.executable,'-IB',str(self.kopie/'tools'/werkzeug)]+([] if schreiben else ['--check'])
        return sp.run(cmd,cwd=self.kopie,capture_output=True,text=True)

    def stand(self):
        """Hash und Änderungszeit jeder Datei der Kopie (ohne .git)."""
        return {p.relative_to(self.kopie).as_posix():(sha(p),p.stat().st_mtime_ns) for p in self.kopie.rglob('*')
                if p.is_file() and '.git' not in p.relative_to(self.kopie).parts}

    def test_jeder_erzeuger_verteidigt_seine_ausgaben(self):
        self.assertEqual(len(WERKZEUGE),len(set(WERKZEUGE)))
        self.assertFalse(ORTLICH & NUR_EINGABE)
        for w in WERKZEUGE:
            with self.subTest(werkzeug=w):
                if w in ORTLICH and not self.bestand:
                    self.skipTest('örtliche Bestände fehlen auf diesem Rechner')
                if self.lauf(w,False).returncode!=0:
                    self.skipTest('Grundlauf rot: veraltete Ausgaben im Arbeitsbaum (das Release-Tor meldet das)')
                if w in NUR_EINGABE:
                    self.eingabe_veraendern(w)
                    continue
                if not self.bestand and w in SCHREIBEN_BRAUCHT_BESTAND:
                    for a in SCHREIBEN_BRAUCHT_BESTAND[w]:
                        with self.subTest(werkzeug=w,ausgabe=a):
                            self.ausgabe_veraendern(w,a)
                    continue
                vor=self.stand()
                self.assertEqual(self.lauf(w,True).returncode,0,w+' Schreiblauf')
                nach=self.stand()
                ausgaben=sorted(n for n in nach if n not in vor or vor[n][1]!=nach[n][1])
                self.assertTrue(ausgaben,w+' Schreiblauf hat nichts geschrieben')
                # Der Schreiblauf wiederholt den gespeicherten Stand byteweise; neue Dateien wären zu melden.
                self.assertFalse(set(ausgaben)-set(vor),w+' legt neue Dateien an: '+str(sorted(set(ausgaben)-set(vor))[:3]))
                # Die fest genannten Ausgaben (Rechner ohne Bestände) sind wirklich Ausgaben des Schreiblaufs.
                self.assertFalse(set(SCHREIBEN_BRAUCHT_BESTAND.get(w,()))-set(ausgaben),
                                 w+' Schreiblauf schreibt nicht jede fest genannte Ausgabe: '
                                 +str(sorted(set(SCHREIBEN_BRAUCHT_BESTAND.get(w,()))-set(ausgaben))))
                for a in ausgaben:
                    self.assertEqual(nach[a][0],vor[a][0],w+' Schreiblauf weicht vom gespeicherten Stand ab: '+a)
                if len(ausgaben)>PRO_WERKZEUG:
                    gross=sorted(ausgaben,key=lambda a:(self.kopie/a).stat().st_size,reverse=True)[0]
                    ausgaben=sorted({ausgaben[0],ausgaben[-1],gross})
                for a in ausgaben:
                    with self.subTest(werkzeug=w,ausgabe=a):
                        self.ausgabe_veraendern(w,a)

    def ausgabe_veraendern(self,w,a):
        p=self.kopie/a
        original=p.read_bytes()
        p.write_bytes(verfaelschen(original))
        r=self.lauf(w,False)
        p.write_bytes(original)
        self.assertNotEqual(r.returncode,0,w+' --check nimmt eine veränderte Fassung von '+a+' an')

    def eingabe_veraendern(self,w):
        modul=runpy.run_path(str(self.kopie/'tools'/w))
        ziel=next((e['im_repo'] for e in modul['entpacken'](modul['load'](modul['AUSGABE'])['dateien']) if e['im_repo']),None)
        self.assertIsNotNone(ziel,'Inventur nennt keine Repo-Datei')
        datei=self.kopie/ziel
        original=datei.read_bytes()
        datei.write_bytes(original+b'\nGEGENPROBE\n')
        r=self.lauf(w,False)
        datei.write_bytes(original)
        self.assertNotEqual(r.returncode,0,w+' --check nimmt eine veränderte Eingabe an: '+ziel)


if __name__=='__main__':
    unittest.main()
