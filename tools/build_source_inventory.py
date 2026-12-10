#!/usr/bin/env python3
"""Vollständige Quelleninventur: jede Datei der eigenen Forschungsbestände mit Pfad, SHA-256, Art, Version und Herkunft.

    python3 -IB tools/build_source_inventory.py [--check] [--voll VERZEICHNIS]

Einzelerfasst (je Datei Pfad und Hash): die in ORDNER genannten Forschungsordner unter /home/error/Dokumente, die
Einzeldateien seiner obersten Ebene nach den Mustern in MUSTER, /home/error/beweise, /home/error/math-verify, die
kleinen eigenen Forschungswurzeln in EIGENE und die Forschungsdateien der Home-Ebene nach HOME_MUSTER. ZIP-Archive
werden mit ihren Mitgliedern gelesen, auch verschachtelt; nichts wird entpackt. tar-Archive sind nur als Datei erfasst.
Nur als Übersicht erfasst (Zählung je Ordner, kein Einzelnachweis): Ordner unter /home/error/beweise mit mehr als
5000 Dateien, Archive mit mehr als 3000 Mitgliedern (Übersicht nach Gruppen und nach dem Herkunftspfad, soweit das
Archiv einen Herkunftsindex mitbringt) sowie die Projektbestände in PROJEKTE. Von den Projektbeständen werden nur die
.lean-Dateien gehasht, um bytegleiche Dateien im Repo zu erkennen.
Bau- und Verwaltungsausgaben (.lake, .git, node_modules, __pycache__) werden nur gezählt. Vorhandene, aber unlesbare
Dateien und nicht betretbare Ordner werden mit Grund geführt und nie übergangen. Andere Ordner unter
/home/error/Dokumente, insbesondere private Unterlagen, werden nicht berührt.
--voll VERZEICHNIS schreibt außerdem vollständige Einzelauszüge der nur als Übersicht erfassten Bestände nach
VERZEICHNIS (TSV: Hash, Größe, Pfad, Fehler; nicht ins Repo) und hält Hash und Zeilenzahl jedes Auszugs fest.
--check schreibt nichts: die gespeicherte Inventur muss innerlich stimmig sein, jede genannte Repo-Datei muss den
festgehaltenen Hash haben, und wo die Bestände vorhanden sind, muss eine Stichprobe neu berechnet übereinstimmen
(--voll: jede einzeln erfasste Datei). Sind die Bestände nicht vorhanden (frischer Klon, CI), wird nur die Repo-Seite
geprüft.
Der Versions- und Herkunftshinweis folgt allein aus dem Ablageort beziehungsweise dem Herkunftsindex eines Archivs. Er
ordnet eine Datei einem Bestand zu und trifft keine Aussage zur Urheberschaft.
"""
import argparse
import csv
import hashlib
import io
import json
import os
import re
import subprocess as sp
import sys
import tempfile
import zipfile
from collections import Counter, defaultdict
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HOME = Path('/home/error')
DOK, RH, MV = HOME / 'Dokumente', HOME / 'beweise', HOME / 'math-verify'
AUSGABE = ROOT / 'forschung/abdeckung/COMPLETE_SOURCE_INVENTORY.json'
ROHFASSUNG = Path(tempfile.gettempdir()) / 'inventar-rohfassung.json'   # letzte Sammlung; erspart NeuSammlung nach Fehlern
SEITE = ROOT / 'forschung/abdeckung/COMPLETE_SOURCE_INVENTORY.md'
STAND = '2026-12-10'
# Reihenfolge wie in der Quellenliste vom 10.12.2026, Abschnitt 1
ORDNER = ['SSZ', 'SSZ_TOA_V0.1', 'SSZ_V24', 'SSZ_V23', 'SSZ_V22', 'SSZ_V21', 'SSZ_V20', 'SSZ_V19', 'SSZ_V18', 'SSZ_V17',
          'SSZ_V16', 'SSZ_V15_Back_to_the_Core', 'SSZ_Carmen_Core_Lean_0.1', 'V13', 'SSZ_Lean_Formalisierung_v12',
          'V11-Fortsetzung', 'SSZ_Lean_Formalisierung_v11', 'SSZ_Lean_Formalisierung_v10', 'SSZ_Lean_Formalisierung_v9',
          'SSZ_Lean_Formalisierung_v8', 'SSZ_Lean_Formalisierung_v7', 'SSZ_Lean_Formalisierung_v6',
          'SSZ_Lean_Formalisierung_v5', 'SSZ_Lean_Formalisierung_v4', 'SSZ_Lean_Formalisierung', 'reference', 'lean',
          'Mathverify']
MUSTER = ['SSZ*.zip', 'SSZ_Carmen_Core_Lean_*.zip', 'SSZ_Gesamtmanuskript_*.zip', 'SSZ*.pdf', 'SSZ*.tex', 'SSZ*.md', 'SSZ*.txt',
          'Mathverify*.zip', 'REPLAY_PARSER_TESTS*.txt', 'replay_ssz.py', 'test_replay_gate.py', 'STATIC_AUDIT*.json',
          'rapidity_chart.html', '01_FORSCHUNGSBERICHT_V8.pdf', '03_SCIENTIFIC_PAPER_V8.pdf', 'Sagnac.pdf']
# kleine eigene Forschungswurzeln direkt unter /home/error und Forschungsdateien der Home-Ebene (genannt in
# LEAN_FLACH.zip, SCOPE.json vom 23.11.2026)
EIGENE = ['research', 'ssz-full-closure', 'SSZ_METRIK_UPGRADE', 'CLOSURE_WEISZ', 'SSZ-Spectroscopy-Bridge',
          'SSZ-Transport-Bridge', 'QRH78_LEAN_CERT_PIN70F85D4', 'lean-verify']
HOME_MUSTER = ['*.lean', 'SSZ*.zip', 'SSZ_*.tar.gz', 'Mathverify*.zip', 'QRH78*.tar.gz']
# nur Übersicht: (Titel, Wurzel, .lean-Dateien haschen)
PROJEKTE = [('Projektarbeitsbäume: RH, Volterra, Möbius, Green, Rayleigh, Primzahlinversion, P0, SSZ-Abschlüsse',
             '/home/error/physics', True),
            ('fremdes Referenzprojekt (Lean-RH von Alpöge)', '/home/error/alpoge-lean-rh', False),
            ('Datenablage (in SCOPE.json genannt; Zugehörigkeit zum Forschungsauftrag offen)', '/mnt/data', True)]
# Die namentlich genannten Gegenstände der Quellenliste (Abschnitte 2 bis 7); das Muster wird gegen die Pfade geprüft
GENANNT = [('Gesamtmanuskript V1–V24', r'SSZ_TOA_V0\.1_Gesamtmanuskript_V1-V24'), ('TOA-Synthese', r'SSZ_TOA_V0\.1_Synthese'),
           ('TOA-Reproduktionsarchiv', r'SSZ_TOA_V0\.1_Reproduktionsarchiv'), ('V13', r'(^|/)V13/'),
           ('V11-Forschungsnachtrag', r'SSZ_V11_Forschungsnachtrag'), ('Back to the Core (V15)', r'SSZ_Back_to_the_Core_2026'),
           ('V14 Rapiditätskarte', r'SSZ_V14_Rapiditaetskarte'), ('V15 Momententransport', r'SSZ_V15_Momententransport'),
           ('V16 Geometry through Correlation', r'SSZ_V16_Geometry_through_Correlation'),
           ('V17 Geometry from Phase Relations', r'SSZ_V17_Geometry_from_Phase_Relations'),
           ('V18 Hidden Alternating Mode', r'SSZ_V18_The_Hidden_Alternating_Mode'),
           ('V19 Phase Correlations Stress Energy', r'SSZ_V19_Phase_Correlations_Stress_Energy'),
           ('V20 Causal Phase Geometry Conservation', r'SSZ_V20_Causal_Phase_Geometry_Conservation'),
           ('V21 Mass Resonance Binding', r'SSZ_V21_Mass_Resonance_Binding'),
           ('V22 Resonance Confinement Phase Dynamics', r'SSZ_V22_Resonance_Confinement_Phase_Dynamics'),
           ('V23 Intrinsic Phase Binding', r'SSZ_V23_Intrinsic_Phase_Binding'),
           ('V24 Discrete Phase Resonance', r'SSZ_V24_Discrete_Phase_Resonance'),
           ('Metrik V3 Forschungsbericht', r'SSZ_Metrik_V3_Forschungsbericht'), ('Metrik V4 Forschungsbericht', r'SSZ_Metrik_V4_Forschungsbericht'),
           ('Metrik V5 Forschungsbericht', r'SSZ_Metrik_V5_Forschungsbericht'), ('Herleitungen und Falsifikation', r'SSZ_Herleitungen_und_Falsifikation'),
           ('P0-Forschungsprüfung', r'SSZ_P0_Forschungspruefung'), ('Echtdatenprüfung V9', r'SSZ_Echtdatenpruefung_V9'),
           ('Mikrofluss-Quellenaudit', r'SSZ_Mikrofluss_Quellenaudit'), ('Formale Dynamikprüfung', r'SSZ_Formale_Dynamikpruefung'),
           ('Forschungsbericht V8', r'01_FORSCHUNGSBERICHT_V8'), ('Scientific Paper V8', r'03_SCIENTIFIC_PAPER_V8'),
           ('SSZ MASTER PROMPT', r'SSZ MASTER PROMPT'), ('SSZ_PROOF', r'SSZ_PROOF\.txt'), ('rapidity_chart.html', r'rapidity_chart\.html'),
           ('Forschungsmanuskript (Lean-Referenz)', r'SSZ_Forschungsmanuskript'), ('REPLAY_PARSER_TESTS v2', r'REPLAY_PARSER_TESTS_v2'),
           ('REPLAY_PARSER_TESTS v3', r'REPLAY_PARSER_TESTS_v3'), ('replay_ssz.py', r'replay_ssz\.py'), ('test_replay_gate.py', r'test_replay_gate\.py'),
           ('STATIC_AUDIT_v2', r'STATIC_AUDIT_v2'), ('FORMALISIERUNGSREGISTER', r'FORMALISIERUNGSREGISTER'),
           ('ACHT_HAUPTVERPFLICHTUNGEN', r'ACHT_HAUPTVERPFLICHTUNGEN'), ('Mathverify_Lino.zip', r'Mathverify_Lino\.zip'),
           ('Mathverify_new.zip', r'Mathverify_new\.zip'), ('Mathverify.zip', r'(^|/)Mathverify\.zip$'),
           ('Original: Frequency-Based Framework', r'SegmentedSpacetime-AFrequency-BasedFramework'),
           ('Original: A New Perspective', r'SegmentedSpacetime-ANewPerspective'),
           ('Original: Interpretation of Gravitational Redshift', r'SegmentedSpacetime-InterpretationofGravitationalRedshift'),
           ('Original: Temporal Growth Function', r'SegmentedSpacetimeandasaTemporalGrowthFunction'), ('Original: and Pi', r'SegmentedSpacetimeandPi'),
           ('Original: Dark Star Problem', r'SegmentedSpacetimeandtheDarkStarProblem'),
           ('Original: Natural Boundary / Cosmic Censorship', r'SegmentedSpacetimeandtheNaturalBoundary'),
           ('Original: Molecular Zones', r'SegmentedSpacetimeandtheOriginofMolecularZones'),
           ('Original: Lorentz Indeterminacy at v=0', r'SegmentedSpacetime-GeometricResolution'),
           ('Original: Infalling Matter and Radiowaves', r'SegmentedSpacetime-InfallingMatter'),
           ('Original: Dual Velocities', r'DualVelocitiesinSegmentedSpacetime'), ('Original: Emergent Spatial Axes', r'EmergentSpatialAxes'),
           ('Original: Frequency-Based Curvature Detection', r'Frequency-BasedCurvatureDetection'),
           ('Original: Radial Scaling Gauge, Maxwell', r'RadialScalingGaugeforMaxwell'),
           ('Original: Radial Scaling Gauge, Quantum Mechanics', r'RadialScalingGaugeinQuantum'),
           ('Original: Segment-Based Group Velocity', r'Segment-BasedGroupVelocity'),
           ('Original: Additive Decomposition', r'AdditiveDecomposition'), ('Original: No-Go Theorem Photon Retuning', r'ANo-GoTheorem'),
           ('Original: Local Lorentz Invariance / Frame Dragging', r'ATransformation-BasedDefinition'),
           ('Original: Geometric Correction-Series Sagnac', r'Correction-Series|CorrectionSeries|Korrekturreihe'),
           ('Original: Sagnac.pdf', r'(^|/)Sagnac\.pdf$')]
ARCHIV = {'.zip'}
TAR = ('.tar.gz', '.tgz', '.tar')
ARCHIVGRENZ = 3000          # Mitglieder je Archiv, ab dem nur eine Übersicht entsteht
BEHALTEN = 300               # so viele kleine Nicht-Lean-Mitglieder bleiben aus einem großen Archiv erfasst
ORDNERGRENZ = 5000           # Dateien je Ordner unter /home/error/beweise, ab dem nur eine Übersicht entsteht
UEBERSPRUNGEN = {'.lake', '.git', 'node_modules', '__pycache__'}
ARTEN = {'.lean': 'lean', '.pdf': 'manuskript', '.tex': 'manuskript', '.docx': 'manuskript', '.md': 'text', '.txt': 'text',
         '.zip': 'archiv', '.json': 'daten', '.yaml': 'daten', '.yml': 'daten', '.toml': 'daten', '.db': 'daten',
         '.sqlite': 'daten', '.csv': 'daten', '.tsv': 'daten', '.py': 'programm', '.sh': 'programm', '.html': 'programm',
         '.js': 'programm', '.ipynb': 'programm', '.olean': 'bau', '.ilean': 'bau', '.trace': 'bau', '.o': 'bau', '.so': 'bau',
         '.png': 'bild', '.jpg': 'bild', '.jpeg': 'bild', '.svg': 'bild', '.log': 'protokoll'}
PRIVAT = ('lebenslauf', 'polizei', 'apotheke', 'kontoauszug', 'bescheinigung', 'strafanzeige', 'rechtsstreit', 'viactiv',
          'kuendigung', 'kranken', 'gehalt', 'studienbescheinigung', 'immatrikulation')
# Ordnernamen, die einen fremden Bestand bezeichnen (nur ganze Glieder des Pfades)
FREMDE_ORDNER = {'alpoge-lean-rh', 'alpoge_lean', 'alpoge_work', 'third-party', 'third_party', 'extern', 'clones', 'mirrors',
                 'packages'}
# Herkunftspfade, die einen Referenz- oder Fremdbestand bezeichnen (Herkunftsindex eines Archivs)
REFERENZ = re.compile(r'alpoge-lean-rh|math-verify/\.lake|physics/(clones|mirrors)(/|$)')
SPALTEN = ['pfad', 'sha256', 'groesse', 'datum', 'art', 'version', 'herkunft', 'im_repo_anzahl', 'im_repo', 'im_archiv', 'fehler']
WURZELN = [DOK, RH, MV, HOME, Path('/mnt/data'), *[HOME / n for n in EIGENE], *[Path(n) for _, n, _ in PROJEKTE]]


def need(ok, grund):
    if not ok:
        raise SystemExit('INVENTORY_FAIL ' + grund)


def sha(pfad):
    with pfad.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def text(d):
    """Kompakte Speicherform: Die Inhalte (Hash, Größe, Repo-Bezug) stehen einmal in `inhalte`; die Fundorte sind nach
    Verzeichnis gruppiert und verweisen mit ihrer Nummer darauf (-1: ohne Hash)."""
    kopf = {k: v for k, v in d.items() if k != 'dateien'}
    inhalte, nummer, verzeichnisse = [], {}, {}
    for e in d['dateien']:
        h = e[1]
        if h is not None and h not in nummer:
            nummer[h] = len(inhalte)
            inhalte.append([h, e[2], e[7], e[8]])
        name = e[0].rsplit('/', 1)[-1]
        verzeichnisse.setdefault(e[0][:-len(name)], []).append([nummer.get(h, -1), name, *e[3:7], *e[9:11]])
    i = ',\n'.join('  ' + json.dumps(z, ensure_ascii=False) for z in inhalte)
    v = ',\n'.join('  ' + json.dumps([ort, zeilen], ensure_ascii=False) for ort, zeilen in verzeichnisse.items())
    return (json.dumps(kopf, ensure_ascii=False, indent=1)[:-2] + ',\n "inhalte": [\n' + i + '\n ],\n "fundorte": [\n' + v
            + '\n ]\n}\n')


def load(pfad):
    d = json.loads(Path(pfad).read_text(encoding='utf-8'))
    if 'fundorte' in d:          # kompakte Speicherform in Zeilen nach SPALTEN auflösen
        dateien = []
        for ort, zeilen in d['fundorte']:
            for z in zeilen:
                s, g, n, r = d['inhalte'][z[0]] if z[0] >= 0 else (None, None, 0, None)
                dateien.append([ort + z[1], s, g, *z[2:6], n, r, *z[6:8]])
        d['dateien'] = dateien
        del d['fundorte'], d['inhalte']
    return d


def art(name):
    if Path(name).name.startswith(('lakefile', 'lean-toolchain', 'SHA256SUMS', 'lake-manifest')):
        return 'werkzeug'
    return ARTEN.get(Path(name).suffix.lower(), 'sonstiges')


def version(pfad):
    """Versionshinweis aus dem Ablageort; None, wenn der Ort keine Version nennt."""
    m = re.search(r'(?:formalisierung|ssz)_v(\d+)', pfad, re.I)
    if m:
        return f'Core 0.3 (V14)' if m.group(1) == '14' and 'rapiditaetskarte' in pfad.lower() else f'SSZ V{m.group(1)}'
    m = re.search(r'(?:core_lean|back_to_the_core)_0\.(\d)', pfad, re.I)
    if m:
        return f'Core 0.{m.group(1)}'
    if re.search(r'carmencore|carmen_core', pfad, re.I):
        return 'Core 0.4 (V15)'
    if re.search(r'ssz_v14_', pfad, re.I):
        return 'Core 0.3 (V14)'
    if re.search(r'toa_v0\.1', pfad, re.I):
        return 'TOA V0.1'
    m = re.search(r'gesamtmanuskript_v1-v(\d+)', pfad, re.I)
    if m:
        return f'Gesamtmanuskript V1–V{m.group(1)}'
    if re.search(r'ssz_lean_formalisierung/|originalarchive/lean', pfad, re.I):
        return 'SSZ V1'
    return None


def ist_extern(pfad):
    """Liegt die Datei in einem Ordner, der einen fremden Bestand bezeichnet?"""
    teile = [x.lower() for x in pfad.replace('!', '/').split('/')]
    return any(x in FREMDE_ORDNER for x in teile) or any('leancert' in x for x in teile[-3:])


def herkunft(pfad, kategorie, originalseiten):
    """Grobe Einordnung nur aus dem Ablageort; keine Aussage zur Urheberschaft."""
    klein, name = pfad.lower(), Path(pfad).name.lower()
    if kategorie == 'archiv':
        return 'archiv'
    if ist_extern(pfad):
        return 'extern'
    if kategorie == 'lean':
        return 'formalisierung'
    if name in originalseiten or '/ssz/' in klein or 'originalquellen' in klein:
        return 'originalarbeit'
    if kategorie == 'manuskript':
        return 'forschungsmanuskript'
    if kategorie == 'programm' or re.search(r'replay|test_|check', name):
        return 'pruefprogramm'
    if kategorie in {'text', 'daten', 'werkzeug'} and re.search(
            r'register|audit|readme|manifest|dossier|offene|nachtrag|quellen|status|bericht|prompt|proof', name):
        return 'register'
    return kategorie


def urhebervermerk(daten):
    """Urhebervermerk in den ersten Zeilen einer Lean-Datei: 'casu', 'fremd' (Copyright- oder Authors-Zeile ohne Casu) oder None."""
    kopf = daten[:1500]
    if re.search(rb'casu', kopf, re.I):
        return 'casu'
    if re.search(rb'Copyright \(c\)|^\s*Authors?:', kopf, re.M):
        return 'fremd'
    return None


def original_namen():
    """Dateinamen der Originalarbeiten; Kopien derselben Dateien anderswo gelten ebenfalls als Originalarbeit."""
    return {p.name.lower() for p in (DOK / 'SSZ').glob('*.pdf')}


def repo_index():
    """{SHA-256: [Repo-Pfade]} über den Git-Index einschließlich neuer Dateien, ohne die Abdeckungsdateien selbst."""
    namen = sp.run(['git', '-C', str(ROOT), 'ls-files', '-z', '--cached', '--others', '--exclude-standard'],
                   capture_output=True, check=True).stdout.decode().split('\0')
    index = defaultdict(list)
    for name in namen:
        p = ROOT / name
        if name and not name.startswith('forschung/abdeckung/') and p.is_file() and not p.is_symlink():
            index[sha(p)].append(name)
    return {k: sorted(v) for k, v in index.items()}


def repo_stand():
    def git(*a):
        return sp.run(['git', '-C', str(ROOT), *a], capture_output=True, text=True, check=True).stdout.strip()
    return {'kopf': git('rev-parse', 'HEAD'), 'zweig': git('rev-parse', '--abbrev-ref', 'HEAD'),
            'veraendert': len(git('status', '--porcelain').splitlines()),
            'hinweis': 'Der Bestand des Repos ist über Git und SHA256SUMS erfasst und wird hier nicht doppelt inventarisiert.'}


def eintrag(ort, groesse, zeit, h, index, originalseiten, im_archiv=False):
    kategorie = art(ort)
    treffer = index.get(h, []) if h else []
    return {'pfad': ort, 'sha256': h, 'groesse': groesse, 'datum': zeit, 'art': kategorie, 'version': version(ort),
            'herkunft': herkunft(ort, kategorie, originalseiten), 'im_repo_anzahl': len(treffer),
            'im_repo': treffer[0] if treffer else None, 'im_archiv': im_archiv, 'fehler': None}


def eintrag_unlesbar(ort, originalseiten, fehler, ordner=False):
    """Eine vorhandene, aber nicht lesbare Datei oder ein nicht betretbarer Ordner. Der Grund wird festgehalten;
    nichts wird umgangen."""
    kategorie = 'ordner' if ordner else art(ort)
    return {'pfad': ort, 'sha256': None, 'groesse': None, 'datum': None, 'art': kategorie, 'version': version(ort),
            'herkunft': herkunft(ort, kategorie, originalseiten), 'im_repo_anzahl': 0, 'im_repo': None,
            'im_archiv': False, 'fehler': fehler}


def eintrag_link(p):
    return {'pfad': str(p), 'sha256': None, 'groesse': None, 'datum': None, 'art': 'link', 'version': version(str(p)),
            'herkunft': 'link (nicht gefolgt)', 'im_repo_anzahl': 0, 'im_repo': None, 'im_archiv': False, 'fehler': None}


def packen(funde):
    return [[e.get(k) for k in SPALTEN] for e in funde]


def entpacken(zeilen):
    if zeilen and isinstance(zeilen[0], dict):      # schon in Zeilenform
        return zeilen
    return [dict(zip(SPALTEN, z)) for z in zeilen]


def bauausgabe(pfad):
    """Bau- oder Verwaltungsausgabe in einem Archiv: zählt, wird nicht einzeln erfasst."""
    return art(pfad) in {'bau'} or any(x.lower() in UEBERSPRUNGEN for x in pfad.replace('!', '/').split('/'))


def ist_tar(name):
    return name.lower().endswith(TAR)


def zip_datum(info):
    try:
        return date(*info.date_time[:3]).isoformat()
    except ValueError:
        return None


def archiv_members(quelle, ort, index, originalseiten):
    """Mitglieder eines Archivs und seiner verschachtelten Archive. Das Archiv selbst wird vom Pfad gelesen, verschachtelte
    Archive im Speicher; nichts wird entpackt."""
    funde = []
    with zipfile.ZipFile(quelle) as z:
        infos = [i for i in z.infolist() if not i.is_dir()]
        # Ein Archiv darf denselben Namen mehrfach führen; jede Wiederholung bekommt #2, #3, …
        wiederholt = Counter(i.filename for i in infos)
        gesehen = Counter()
        for info in infos:
            gesehen[info.filename] += 1
            name = info.filename if wiederholt[info.filename] == 1 else f'{info.filename}#{gesehen[info.filename]}'
            unter = f'{ort}!{name}'
            try:
                with z.open(info) as f:
                    daten = f.read()
            except (OSError, RuntimeError, NotImplementedError, ValueError, zipfile.BadZipFile) as e:
                funde.append(eintrag_unlesbar(unter, originalseiten, 'Mitglied nicht lesbar: ' + type(e).__name__))
                continue
            e = eintrag(unter, len(daten), zip_datum(info), hashlib.sha256(daten).hexdigest(), index, originalseiten, True)
            if unter.lower().endswith('.lean'):
                e['_kopf'] = urhebervermerk(daten)
            funde.append(e)
            if info.filename.lower().endswith('.zip'):
                funde.extend(archiv_members(io.BytesIO(daten), unter, index, originalseiten))
    return funde


def herkunftsklasse(stamm):
    return 'referenz_fremd' if REFERENZ.search(stamm) else 'projektbestand'


def index_angabe(p, mitglieder, inhalte, index):
    """Herkunftsindex, den ein Archiv über seine Mitglieder mitbringt. Format A: INDEX.tsv mit original_path, sha256,
    duplicate. Format B: INDEX.tsv mit Quelle, SHA256. Gezählt wird je Pfadstamm des ursprünglichen Ortes."""
    for m in mitglieder:
        name = m['pfad'].rsplit('!', 1)[-1]
        if m['sha256'] is None or name.rsplit('/', 1)[-1] != 'INDEX.tsv':
            continue
        with zipfile.ZipFile(p) as z:
            roh = z.read(name)
        if len(roh) > 400_000_000:
            continue
        zeilen = list(csv.DictReader(io.StringIO(roh.decode('utf-8', 'replace')), delimiter='\t'))
        felder = set(zeilen[0]) if zeilen else set()
        if {'original_path', 'sha256', 'duplicate'} <= felder:
            ort, schluessel, duplikat = 'original_path', 'sha256', lambda z: z['duplicate'].strip().lower() not in ('false', '0', 'no')
            format_ = 'A'
        elif {'Quelle', 'SHA256'} <= felder:
            ort, schluessel, duplikat = 'Quelle', 'SHA256', lambda z: z['SHA256'] in gesehen
            format_ = 'B'
        else:
            continue
        gesehen, stammbaum = set(), defaultdict(lambda: [0, 0, 0])
        for z in zeilen:
            if duplikat(z):
                continue
            gesehen.add(z[schluessel])
            teile = z[ort].split('/')
            for n in (4, 5):
                s = stammbaum[(n, '/'.join(teile[:n]))]
                s[0] += 1
                s[1] += z[schluessel] not in index
                s[2] += (inhalte.get(z[schluessel]) or {}).get('_kopf') == 'fremd'
        return {'mitglied': m['pfad'], 'format': format_, 'spalten': list(zeilen[0]), 'zeilen': len(zeilen),
                'davon_duplikat': len(zeilen) - len(gesehen), 'gespeichert_laut_index': len(gesehen),
                'nur_im_index': len(gesehen - set(inhalte)), 'nur_im_archiv': len(set(inhalte) - gesehen),
                'herkunft': {str(n): {k: {'gespeichert': v[0], 'nicht_im_repo': v[1], 'fremder_urhebervermerk': v[2],
                                          'klasse': herkunftsklasse(k)}
                                      for (nn, k), v in sorted(stammbaum.items(), key=lambda kv: -kv[1][0]) if nn == n}
                             for n in (4, 5)}}
    return None


def gruppenliste(gruppen, grenze=25):
    """Gruppen nach Mitgliedern geordnet; die_rest in einer Gruppe zusammengefasst."""
    geordnet = sorted(gruppen.items(), key=lambda kv: (-kv[1][0], kv[0]))
    if len(geordnet) <= grenze:
        return geordnet
    rest = [sum(v[i] for _, v in geordnet[grenze:]) for i in range(5)]
    return geordnet[:grenze] + [('… übrige ' + str(len(geordnet) - grenze) + ' Gruppen', rest)]


def auszug_name(p):
    """Dateiname eines Vollauszugs: der gesamte Bestandspfad, damit gleichnamige Archive sich nicht überschreiben."""
    return re.sub(r'[/\s!]', '_', str(p).strip('/')) + '.tsv'


def grosses_archiv(p, st, h, mitglieder, index, ueber, grosse_archive, auszuege):
    """Archiv mit mehr als ARCHIVGRENZ Mitgliedern: Übersicht nach Gruppen und Herkunftspfad statt Einzelnachweis. Die
    Gesamtzahl und der Hash der Mitgliederliste (SHA-256 über die sortierten Zeilen `Hash  Pfad`) halten den Bestand fest;
    --voll schreibt die Liste aus."""
    inhalte, gruppen, zeilen, unlesbar = {}, defaultdict(lambda: [0, 0, 0, 0, 0]), [], 0
    for m in mitglieder:
        if not m['sha256']:
            unlesbar += 1
            zeilen.append(f'\t{m["groesse"] or 0}\t{m["pfad"]}\t{m["fehler"]}\n')
            continue
        g = gruppen['/'.join(m['pfad'].split('!', 1)[1].split('/')[:2])]
        g[0] += 1
        if m['sha256'] not in inhalte:
            inhalte[m['sha256']] = m
            g[1] += 1
            g[2] += not m['im_repo_anzahl']
        g[3] += m.get('_kopf') == 'fremd'
        g[4] += m.get('_kopf') == 'casu'
        zeilen.append(f'{m["sha256"]}\t{m["groesse"]}\t{m["pfad"]}\t\n')
    zeilen.sort()
    klein = sorted((m for m in mitglieder if m['sha256'] and m['art'] not in {'lean', 'archiv', 'bau'}
                    and m['groesse'] <= 2_000_000 and not bauausgabe(m['pfad'])), key=lambda m: m['pfad'])
    behalten = klein[:BEHALTEN]
    ueber['archivmitglieder_nur_gezaehlt'] += len(mitglieder) - len(behalten)
    angabe = {'pfad': str(p), 'sha256': h, 'datei_bytes': st.st_size, 'mitglieder': len(mitglieder), 'unlesbar': unlesbar,
              'verschiedene_inhalte': len(inhalte),
              'bytegleich_im_repo': sum(1 for m in inhalte.values() if m['im_repo_anzahl']),
              'nicht_im_repo': sum(1 for m in inhalte.values() if not m['im_repo_anzahl']),
              'entpackt_bytes': sum(m['groesse'] or 0 for m in mitglieder),
              'mitgliederliste_sha256': hashlib.sha256(''.join(zeilen).encode()).hexdigest(),
              'gruppen': {k: dict(zip(('mitglieder', 'verschiedene_inhalte', 'nicht_im_repo', 'fremder_urhebervermerk',
                                       'casu_erwaehnt'), v))
                          for k, v in gruppenliste(gruppen)},
              'behalten': len(behalten), 'index': index_angabe(p, mitglieder, inhalte, index)}
    if auszuege is not None:
        ziel = auszuege / auszug_name(p)
        ziel.write_text(''.join(zeilen), encoding='utf-8')
        angabe['auszug'] = {'datei': str(ziel), 'sha256': sha(ziel), 'zeilen': len(zeilen)}
    grosse_archive.append(angabe)
    return behalten


def datei(p, index, originalseiten, ueber, grosse_archive, auszuege=None, uebersicht=False):
    """Eine lokale reguläre Datei; bei einem ZIP-Archiv auch seine Mitglieder (große Archive als Übersicht)."""
    try:
        st = p.stat()
        h = sha(p)
    except OSError as e:
        return [eintrag_unlesbar(str(p), originalseiten, type(e).__name__)]
    funde = [eintrag(str(p), st.st_size, date.fromtimestamp(st.st_mtime).isoformat(), h, index, originalseiten)]
    if ist_tar(p.name):
        funde[0]['fehler'] = 'Tar-Archiv: Mitglieder nicht einzeln erfasst'
    elif p.suffix.lower() in ARCHIV:
        try:
            mitglieder = archiv_members(p, str(p), index, originalseiten)
        except (OSError, zipfile.BadZipFile, RuntimeError, NotImplementedError, ValueError) as e:
            funde[0]['fehler'] = 'Archiv nicht lesbar: ' + type(e).__name__
            return funde
        if len(mitglieder) > ARCHIVGRENZ or uebersicht:
            funde.extend(grosses_archiv(p, st, h, mitglieder, index, ueber, grosse_archive, auszuege))
            return funde
        behalten = [m for m in mitglieder if not bauausgabe(m['pfad'])]
        ueber['archivmitglieder_bau_und_verwaltung'] += len(mitglieder) - len(behalten)
        funde.extend(behalten)
    return funde


def laufen(wurzel):
    """(Art, Pfad, Grund) für jeden Eintrag unter der Wurzel: 'datei', 'link', 'bau' (nicht betretener Bau- oder
    Verwaltungsordner) oder 'ordner' (vorhandener, aber nicht betretbarer Ordner mit Grund). Links werden nicht gefolgt."""
    fehlen = []

    def fehler(e):
        fehlen.append((Path(e.filename), 'nicht betretbar (' + type(e).__name__ + ')'))

    for pfad, verzeichnisse, namen in os.walk(wurzel, onerror=fehler):
        behalten = []
        for d in sorted(verzeichnisse):
            p = Path(pfad) / d
            if os.path.islink(p):
                yield 'link', p, None
            elif d in UEBERSPRUNGEN:
                yield 'bau', p, None
            else:
                behalten.append(d)
        verzeichnisse[:] = behalten
        for name in sorted(namen):
            p = Path(pfad) / name
            if os.path.islink(p):
                yield 'link', p, None
            elif p.is_file():
                yield 'datei', p, None
    for p, grund in fehlen:
        yield 'ordner', p, grund


def zaehlen(wurzel):
    n = 0
    for pfad, verzeichnisse, namen in os.walk(wurzel):
        verzeichnisse[:] = [d for d in verzeichnisse if d not in UEBERSPRUNGEN]
        n += len(namen)
    return n


def ordner(wurzel, index, originalseiten, ueber, grosse_archive, auszuege=None):
    """Jede reguläre Datei unter der Wurzel einzeln; Übersprungenes gezählt, Unlesbares mit Grund."""
    funde = []
    for art_, p, grund in laufen(wurzel):
        if art_ == 'datei':
            funde.extend(datei(p, index, originalseiten, ueber, grosse_archive, auszuege))
        elif art_ == 'link':
            funde.append(eintrag_link(p))
        elif art_ == 'bau':
            ueber[f'{art_}:{p.name}'] += zaehlen(p)
        else:
            funde.append(eintrag_unlesbar(str(p), originalseiten, grund, ordner=True))
    return funde


def zeilen_voll(wurzel, index, haschen):
    """Vollauszug eines Ordners: Hash, Größe, Pfad, Fehler je Datei (ohne Haschen außer bei .lean, wenn haschen falsch ist)."""
    for art_, p, grund in laufen(wurzel):
        if art_ == 'ordner':
            yield f'\t\t{p}\t{grund}\n'
        elif art_ == 'datei':
            try:
                st = p.stat()
                h = sha(p) if haschen or art(str(p)) == 'lean' else None
            except OSError as e:
                yield f'\t\t{p}\t{type(e).__name__}\n'
                continue
            yield f'{h or ""}\t{st.st_size}\t{p}\t\n'


def uebersicht(wurzel, index, haschen):
    """Zählung eines großen Bestands ohne Einzelnachweis; .lean-Dateien werden gelesen, um bytegleiche Repo-Dateien zu erkennen."""
    n = byte = unlesbar = unbetretbar = root = 0
    arten, lean, inhalte, neuestes = Counter(), {'dateien': 0, 'verschiedene_inhalte': 0, 'bytegleich_im_repo': 0,
                                                 'nicht_im_repo': 0}, set(), ''
    for art_, p, grund in laufen(wurzel):
        if art_ == 'bau':
            arten['bau_und_verwaltung'] += zaehlen(p)
        elif art_ == 'ordner':
            unbetretbar += 1
        elif art_ == 'link':
            arten['link'] += 1
        elif art_ == 'datei':
            try:
                st = p.stat()
            except OSError:
                unlesbar += 1
                continue
            n += 1
            byte += st.st_size
            root += st.st_uid == 0
            kategorie = art(str(p))
            arten[kategorie] += 1
            neuestes = max(neuestes, date.fromtimestamp(st.st_mtime).isoformat())
            if kategorie == 'lean':
                lean['dateien'] += 1
                if haschen:
                    try:
                        h = sha(p)
                    except OSError:
                        unlesbar += 1
                        continue
                    if h not in inhalte:
                        inhalte.add(h)
                        lean['verschiedene_inhalte'] += 1
                        lean['bytegleich_im_repo' if h in index else 'nicht_im_repo'] += 1
    return {'pfad': str(wurzel), 'dateien': n, 'bytes': byte, 'arten': dict(arten.most_common(8)), 'lean': lean,
            'unlesbar': unlesbar, 'nicht_betretbar': unbetretbar, 'root_eigene': root, 'neuestes_aenderung': neuestes or None}


def git_angabe(wurzel):
    """Git-Zugehörigkeit eines Projektordners; Zugangsdaten in der Adresse werden niemals ausgegeben."""
    g = wurzel / '.git'
    if not (g.is_dir() or g.is_file()):
        return {'git': False, 'remote': None, 'kopf': None}
    r = sp.run(['git', '-C', str(wurzel), 'config', '--get', 'remote.origin.url'], capture_output=True, text=True)
    url = re.sub(r'//[^@/]+@', '//***@', r.stdout.strip()).split('?')[0] if r.returncode == 0 else None
    k = sp.run(['git', '-C', str(wurzel), 'rev-parse', '--short=12', 'HEAD'], capture_output=True, text=True)
    return {'git': True, 'remote': url or None, 'kopf': k.stdout.strip() if k.returncode == 0 else None}


def sammeln(auszuege=None):
    index, originalseiten = repo_index(), original_namen()
    funde, ueber, grosse, grosse_archive, vollauszuege = [], Counter(), [], [], []

    def voll(p, haschen):
        ziel = auszuege / auszug_name(p)
        ziel.write_text(''.join(zeilen_voll(p, index, haschen)), encoding='utf-8')
        vollauszuege.append({'bestand': str(p), 'datei': ziel.name, 'sha256': sha(ziel),
                             'zeilen': sum(1 for _ in ziel.open(encoding='utf-8'))})

    for name in ORDNER:
        base = DOK / name
        need(base.is_dir(), f'missing research folder: {name}')
        funde.extend(ordner(base, index, originalseiten, ueber, grosse_archive, auszuege))
    for p in sorted({p for name in MUSTER for p in DOK.glob(name)} | {p for name in HOME_MUSTER for p in HOME.glob(name)}):
        if p.is_file() and not p.is_symlink() and not any(x in p.name.lower() for x in PRIVAT):   # jede Datei nur einmal
            funde.extend(datei(p, index, originalseiten, ueber, grosse_archive, auszuege))
    for wurzel in (RH, MV, *[HOME / n for n in EIGENE]):
        if wurzel.is_symlink():      # /home/error/ssz-full-closure zeigt in einen Klon unter physics; nicht gefolgt
            funde.append(eintrag_link(wurzel))
        elif not wurzel.is_dir():
            continue
        else:
            for p in sorted(wurzel.iterdir()):
                if p.is_symlink():
                    funde.append(eintrag_link(p))
                elif p.is_file():
                    if not p.name.startswith('.'):
                        funde.extend(datei(p, index, originalseiten, ueber, grosse_archive, auszuege))
                elif not p.name.startswith('.'):
                    if wurzel == RH and zaehlen(p) > ORDNERGRENZ:
                        if auszuege is not None:
                            voll(p, True)
                        u = uebersicht(p, index, True)
                        u['nicht_einzeln_erfasst'] = True
                        grosse.append(u)
                        ueber['ordner_nur_gezaehlt:' + p.name] += u['dateien']
                    else:
                        funde.extend(ordner(p, index, originalseiten, ueber, grosse_archive, auszuege))
    projektbestaende = []
    for titel, name, haschen in PROJEKTE:
        wurzel = Path(name)
        if not wurzel.is_dir():
            projektbestaende.append({'titel': titel, 'pfad': name, 'fehlt': True})
            continue
        for p in sorted(wurzel.iterdir()):
            if p.is_symlink():
                funde.append(eintrag_link(p))
            elif p.is_file():
                funde.extend(datei(p, index, originalseiten, ueber, grosse_archive, auszuege, uebersicht=True))
            elif not p.name.startswith('.'):
                u = uebersicht(p, index, haschen)
                u.update({'titel': titel, 'nicht_einzeln_erfasst': True, 'lean_gehasht': haschen})
                u.update(git_angabe(p))
                projektbestaende.append(u)
                if auszuege is not None and u['dateien']:
                    voll(p, False)
    return {'schema_version': 2, 'stand': STAND, 'spalten': SPALTEN,
            'wurzeln': {'einzeln': [str(DOK / n) for n in ORDNER] + [f'{DOK}: Muster {m}' for m in MUSTER]
                        + [str(RH), str(MV), *[str(HOME / n) for n in EIGENE]] + [f'{HOME}: Muster {m}' for m in HOME_MUSTER],
                        'nur_uebersicht': [name for _, name, _ in PROJEKTE] + [f'Ordner unter {RH} mit mehr als {ORDNERGRENZ} Dateien',
                                                                            f'Archive mit mehr als {ARCHIVGRENZ} Mitgliedern'],
                        'ausgelassen': sorted(UEBERSPRUNGEN) + ['andere Ordner unter /home/error/Dokumente (private Unterlagen)']},
            'archive': 'Mitglieder gelesen, auch verschachtelt; Pfadangabe Archiv!Mitglied; nichts entpackt; Tar-Archive nur als '
                        'Datei; Archivdateien der Projektbestände nur als Übersicht',
            'uebersprungen': dict(ueber), 'grosse_bestaende': grosse, 'grosse_archive': grosse_archive,
            'projektbestaende': projektbestaende, 'vollauszuege': vollauszuege,
            'vollverzeichnis': str(auszuege) if auszuege is not None else None,
            'repo': repo_stand(), 'dateien': funde}


def lean_fassungen(funde, root=ROOT):
    """Je Lean-Datei ihre verschiedenen Inhalte mit Ablageorten und Bezug zum strikten Replay."""
    quittung = load(root / 'forschung/belege/quittung.json')
    vorlage = {e['sha256_original']: e['repo'] for e in load(root / load(root / 'forschung/module.json')['herkunft'])['dateien']}
    streng = {r['source_sha256']: r['pfad'] for r in quittung['module'] if r['status'].startswith('STRENG')}
    im_repo = {}
    for e in funde:
        if e['im_repo']:
            im_repo.setdefault(e['sha256'], e['im_repo'])
    matrix = defaultdict(lambda: defaultdict(list))
    for e in funde:
        if e['art'] == 'lean' and e['sha256']:
            matrix[Path(e['pfad']).name][e['sha256']].append(e['pfad'])
    zeilen = []
    for name in sorted(matrix):
        fassungen = []
        for h, orte in sorted(matrix[name].items(), key=lambda kv: (-len(kv[1]), kv[0])):
            if h in streng:
                bezug, ziel = 'strenge Replay-Quelle', streng[h]
            elif h in vorlage:
                bezug, ziel = 'Vorlage einer korrigierten Quelle', vorlage[h]
            elif h in im_repo:
                bezug, ziel = 'im Repo, aber keine Replay-Quelle', im_repo[h]
            else:
                bezug, ziel = 'NICHT IM REPO', None
            fassungen.append({'sha256': h, 'orte_anzahl': len(orte), 'orte': sorted(orte)[:3], 'bezug': bezug, 'repo': ziel})
        zeilen.append({'datei': name, 'fassungen': fassungen})
    return zeilen


def zahlen(funde):
    """Zählung nach Art: Vorkommen, verschiedene Inhalte, verschiedene Inhalte ohne Repo-Datei."""
    je = defaultdict(lambda: [0, set(), set()])
    for e in funde:
        if e['sha256']:
            je[e['art']][0] += 1
            je[e['art']][1].add(e['sha256'])
            if not e['im_repo_anzahl']:
                je[e['art']][2].add(e['sha256'])
    je['unlesbar'] = sum(not e['sha256'] and e['art'] != 'link' for e in funde)
    je['link'] = sum(e['art'] == 'link' for e in funde)
    out = {k: [v[0], len(v[1]), len(v[2])] for k, v in sorted((k, v) for k, v in je.items() if isinstance(v, list))}
    out.update({k: [v, 0, 0] for k, v in je.items() if isinstance(v, int) and v})
    return out


def genannte(funde):
    return [{'gegenstand': name, 'vorkommen': sum(bool(re.search(m, e['pfad'])) for e in funde),
             'verschiedene_inhalte': len({e['sha256'] for e in funde if e['sha256'] and re.search(m, e['pfad'])})}
            for name, m in GENANNT]


def wurzel_von(pfad):
    beste = next((w for w in sorted(WURZELN, key=lambda w: -len(str(w))) if pfad.startswith(str(w) + '/')), None)
    if beste is None:
        return pfad.split('!')[0]
    teile = pfad[len(str(beste)) + 1:].split('!')
    if beste == DOK:
        name = teile[0].split('/')[0] if '/' in teile[0] else next((f'Muster {m}' for m in MUSTER if Path(teile[0]).match(m)), teile[0])
    elif beste == HOME:
        name = next((f'Home-Ebene: {m}' for m in HOME_MUSTER if Path(teile[0]).match(m)), teile[0])
    else:
        name = teile[0].split('/')[0] if '/' in teile[0] else '(obere Ebene)'
    return f'{beste}/{name}'


def mb(funde):
    return sum(e['groesse'] or 0 for e in funde) / 1048576


def render(d):
    funde = entpacken(d['dateien'])
    h = [e for e in funde if e['sha256']]
    je = defaultdict(list)
    for e in funde:
        je[wurzel_von(e['pfad'])].append(e)
    t = ['# Vollständige Quelleninventur', '',
         f'Stand {d["stand"]}. Erzeugt von `tools/build_source_inventory.py`; die Maschinenfassung ist '
         '[COMPLETE_SOURCE_INVENTORY.json](COMPLETE_SOURCE_INVENTORY.json).', '',
         'Einzeln erfasst ist jede Datei der in der Quellenliste genannten Forschungsbestände mit Pfad, SHA-256, Größe, '
         'Datum, Art, Versions- und Herkunftshinweis und, bei bytegleicher Datei im Repo, deren Pfad. ZIP-Archive sind mit '
         'ihren Mitgliedern erfasst; nichts wurde entpackt oder verändert. Der Umfang der nur als Übersicht erfassten '
         'Bestände steht unten in eigenen Abschnitten. Bau- und Verwaltungsausgaben (.lake und Ähnliches) sind nur '
         f'gezählt: {sum(v for k, v in d["uebersprungen"].items() if k.startswith("bau:"))} Dateien. Andere Ordner unter '
         '`/home/error/Dokumente`, insbesondere private Unterlagen, wurden nicht berührt.', '',
         'Der Versions- und Herkunftshinweis folgt allein aus dem Ablageort. Er ordnet eine Datei einem Bestand zu und trifft '
         'keine Aussage zur Urheberschaft.', '',
         f'**Einzeln erfasst: {len(funde)} Dateieinträge, {len(h)} mit Hash, {len({e["sha256"] for e in h})} verschiedene '
         f'Inhalte, {mb(h):.0f} MB.**', '', '## Bestände (einzeln erfasst)', '',
         '| Bestand | Dateien | verschiedene Inhalte | MB | nicht im Repo |', '|---|---:|---:|---:|---:|']
    for wurzel, es in sorted(je.items()):
        hashes = {e['sha256'] for e in es if e['sha256']}
        t.append(f'| `{wurzel}` | {len(es)} | {len(hashes)} | {mb(es):.1f} | '
                 f'{len({e["sha256"] for e in es if e["sha256"] and not e["im_repo_anzahl"]})} |')
    t += ['', '## Arten (einzeln erfasste Dateien)', '', '| Art | Vorkommen | verschiedene Inhalte | davon ohne bytegleiche Datei im Repo |',
          '|---|---:|---:|---:|']
    t += [f'| {a} | {v[0]} | {v[1]} | {v[2]} |' for a, v in d['zahlen'].items()]
    t += ['', '## Genannte Gegenstände der Quellenliste', '', '| Gegenstand | Vorkommen | verschiedene Inhalte |', '|---|---:|---:|']
    t += [f'| {g["gegenstand"]} | {g["vorkommen"]} | {g["verschiedene_inhalte"]} |' for g in d['genannt']]
    fehlt = [g['gegenstand'] for g in d['genannt'] if not g['vorkommen']]
    t += ['', ('Nicht gefunden: ' + ', '.join(fehlt) + '.') if fehlt else 'Alle genannten Gegenstände wurden gefunden.']
    unlesbar = [e for e in funde if not e['sha256'] and e['art'] != 'link']
    if unlesbar or any(u.get('unlesbar') or u.get('nicht_betretbar') for u in d['projektbestaende'] + d['grosse_bestaende']):
        t += ['', '## Nicht lesbare Dateien und nicht betretbare Ordner', '',
              'Diese Einträge sind vorhanden, konnten aber nicht gelesen oder betreten werden (Rechte des Benutzers; nichts '
              'wurde umgangen). Für sie ist weder Inhalt noch Hash belegt, und was in den Ordnern liegt, ist unbekannt. '
              'Die Inventur ist dafür unvollständig (docs/BERECHTIGUNGEN.md):', '']
        t += [f'- `{e["pfad"]}` ({e["art"]}, {e["fehler"]})' for e in unlesbar[:60]]
        t += [f'- `{u["pfad"]}` ({u.get("unlesbar")} unlesbare Dateien, {u.get("nicht_betretbar")} nicht betretbare Ordner)'
              for u in d['projektbestaende'] + d['grosse_bestaende'] if u.get('unlesbar') or u.get('nicht_betretbar')]
        if len(unlesbar) > 60:
            t += [f'- … weitere {len(unlesbar) - 60} in der Maschinenfassung (`sha256` leer, `fehler` gesetzt)']
    if d['grosse_bestaende']:
        t += ['', f'## Nur als Übersicht erfasste große Ordner unter {RH}', '',
              '| Ordner | Dateien | MB | Arten | nicht im Repo (Lean-Inhalte) |', '|---|---:|---:|---|---:|']
        t += [f'| `{g["pfad"]}` | {g["dateien"]} | {g["bytes"] / 1048576:.0f} | '
              f'{", ".join(f"{k} {v}" for k, v in list(g["arten"].items())[:6])} | {g["lean"]["nicht_im_repo"]} |'
              for g in d['grosse_bestaende']]
        t += ['', 'Diese Ordner haben jeweils mehr als 5000 Dateien. Ihre Einzeldateien stehen nur im Vollauszug '
              '(`--voll`); die Lean-Dateien sind gezählt und mit dem Repo abgeglichen.']
    if d['grosse_archive']:
        t += ['', f'## Nur als Übersicht erfasste große Archive (über {ARCHIVGRENZ} Mitglieder)', '',
              '| Archiv | Mitglieder | verschiedene Inhalte | bytegleich im Repo | nicht im Repo |', '|---|---:|---:|---:|---:|']
        t += [f'| `{g["pfad"]}` | {g["mitglieder"]} | {g["verschiedene_inhalte"]} | {g["bytegleich_im_repo"]} | '
              f'{g["nicht_im_repo"]} |' for g in d['grosse_archive']]
        for g in d['grosse_archive']:
            t += ['', f'### `{os.path.basename(g["pfad"])}`', '', f'SHA-256 der Archivdatei: `{g["sha256"]}`; '
                  f'SHA-256 der Mitgliederliste (sortierte Zeilen `Hash  Pfad`): `{g["mitgliederliste_sha256"]}`.', '',
                  '| Gruppe | Mitglieder | verschiedene Inhalte | nicht im Repo | fremder Urhebervermerk in der Kopfzeile |',
                  '|---|---:|---:|---:|---:|']
            t += [f'| `{k}` | {v["mitglieder"]} | {v["verschiedene_inhalte"]} | {v["nicht_im_repo"]} | '
                  f'{v["fremder_urhebervermerk"]} |' for k, v in list(g['gruppen'].items())[:12]]
            i = g['index']
            if i:
                t += ['', f'Der Archivindex `{i["mitglied"].rsplit("!", 1)[-1]}` ordnet {i["zeilen"]} Zeilen einem '
                      f'ursprünglichen Pfad zu ({i["davon_duplikat"]} davon Duplikate; {i["gespeichert_laut_index"]} gespeichert; '
                      f'nur im Index: {i["nur_im_index"]}, nur im Archiv: {i["nur_im_archiv"]}). Herkunft der gespeicherten '
                      'Inhalte nach Pfadstamm (Tiefe 5, die 20 häufigsten):', '',
                      '| Herkunftspfad | Klasse | gespeicherte Inhalte | davon nicht im Repo | mit fremdem Urhebervermerk |',
                      '|---|---|---:|---:|---:|']
                t += [f'| `{k}` | {v["klasse"]} | {v["gespeichert"]} | {v["nicht_im_repo"]} | '
                      f'{v["fremder_urhebervermerk"]} |' for k, v in list(i['herkunft']['5'].items())[:20]]
        t += ['', 'Die Einzelmitglieder dieser Archive stehen nur im Vollauszug (`--voll`). `referenz_fremd` bedeutet: der '
              'Herkunftspfad liegt im Referenzprojekt Alpöge, in den Bibliothekspaketen von math-verify oder in den Ordnern '
              '`clones`/`mirrors`. `projektbestand` heißt nur, dass der Herkunftspfad ein eigener Arbeitsbaum ist; ob der '
              'Inhalt eigene Arbeit oder eine übernommene Formalisierung ist, ist damit nicht entschieden.']
    p = d['projektbestaende']
    if p:
        t += ['', '## Projektbestände (nur als Übersicht)', '']
        for titel in sorted({u['titel'] for u in p}):
            us = [u for u in p if u['titel'] == titel and not u.get('fehlt')]
            fehlende = [u for u in p if u['titel'] == titel and u.get('fehlt')]
            t += [f'**{titel}.** ' + (f'Fehlt: `{fehlende[0]["pfad"]}`. ' if fehlende else '') +
                  f'{len(us)} Ordner, {sum(u["dateien"] for u in us)} Dateien, '
                  f'{sum(u["bytes"] for u in us) / 1048576:.0f} MB; Lean-Dateien: {sum(u["lean"]["dateien"] for u in us)} '
                  f'({sum(u["lean"]["verschiedene_inhalte"] for u in us)} verschiedene Inhalte, davon '
                  f'{sum(u["lean"]["bytegleich_im_repo"] for u in us)} bytegleich im Repo, '
                  f'{sum(u["lean"]["nicht_im_repo"] for u in us)} nicht im Repo); root-eigene Einträge: '
                  f'{sum(u["root_eigene"] for u in us)}.', '',
                  '| Ordner | Dateien | MB | Lean | Git-Adresse | jüngste Änderung |', '|---|---:|---:|---:|---|---|']
            for u in sorted(us, key=lambda u: -u['dateien'])[:25]:
                t.append(f'| `{u["pfad"]}` | {u["dateien"]} | {u["bytes"] / 1048576:.1f} | {u["lean"]["dateien"]} | '
                         f'{u["remote"] or "–"} | {u["neuestes_aenderung"]} |')
            if len(us) > 25:
                t += [f'| … weitere {len(us) - 25} Ordner in der Maschinenfassung | | | | | |']
    if d['vollauszuege']:
        t += ['', '## Vollauszüge', '', '| Bestand | Dateien (Zeilen) | SHA-256 der Auszugsdatei |', '|---|---:|---|']
        t += [f'| `{v["bestand"]}` | {v["zeilen"]} | `{v["sha256"]}` |' for v in d['vollauszuege']]
    f = d['lean_fassungen']
    nicht = sum(x['bezug'] == 'NICHT IM REPO' for s in f for x in s['fassungen'])
    t += ['', '## Lean-Fassungen (einzeln erfasste Dateien)', '',
          f'{len(f)} verschiedene Lean-Dateinamen mit zusammen {sum(len(s["fassungen"]) for s in f)} verschiedenen Inhalten. '
          f'Jeder Inhalt ist entweder selbst Quelle des strikten Replays, Vorlage einer korrigierten Quelle oder anderswo im Repo '
          f'abgelegt; **{nicht} Inhalte sind nirgends im Repo.** Gleiche Dateinamen mit unterschiedlichem Hash sind '
          'verschiedene Fassungen und werden nicht als Duplikat behandelt.', '',
          '| Datei | Fassungen | verschiedene Inhalte | Bezug |', '|---|---:|---|---|']
    for s in f:
        arten = Counter(x['bezug'] for x in s['fassungen'])
        t.append(f'| `{s["datei"]}` | {sum(x["orte_anzahl"] for x in s["fassungen"])} | {len(s["fassungen"])} | '
                 f'{", ".join(f"{k} {v}" for k, v in sorted(arten.items()))} |')
    t += ['', 'Pfade, Hashes und Ablageorte jeder Fassung stehen in der Maschinenfassung unter `lean_fassungen` und `dateien`.', '']
    return '\n'.join(t)


def pruefen(d, stichprobe=None):
    """Gespeicherte Inventur prüfen: Aufbau, Zählung, Repo-Dateien und – wo vorhanden – Stichprobe vor Ort."""
    need(d['spalten'] == SPALTEN, 'unknown inventory columns')
    funde = entpacken(d['dateien'])
    pfade = Counter(e['pfad'] for e in funde)
    doppelt = [k for k, v in pfade.items() if v > 1]
    need(funde and not doppelt, 'duplicate path in inventory: ' + (doppelt[0][:200] if doppelt else ''))
    need(all(re.fullmatch(r'[0-9a-f]{64}', e['sha256']) for e in funde if e['sha256']), 'invalid hash')
    need(d['zahlen'] == zahlen(funde), 'stored counts are stale')
    need(d['genannt'] == genannte(funde), 'stored named items are stale')
    need([s['datei'] for s in d['lean_fassungen']] == [s['datei'] for s in lean_fassungen(funde)], 'stored Lean versions are stale')
    repo = defaultdict(list)
    for e in funde:
        if e['im_repo']:
            repo[e['im_repo']].append(e['sha256'])
    for p, hashes in repo.items():
        need((ROOT / p).is_file() and sha(ROOT / p) in hashes, f'stored repo file differs: {p}')
    if stichprobe is not None:
        for ort, h in stichprobe:
            need(h == hash_vor_ort(ort), f'stored hash differs from local file: {ort[:120]}')
    # Vollauszüge liegen außerhalb des Repos; wo sie vorhanden sind, müssen sie den festgehaltenen Hash haben
    for v in d.get('vollauszuege', []):
        f = Path(d['vollverzeichnis']) / v['datei']
        need(not f.is_file() or sha(f) == v['sha256'], f'stored full listing differs: {v["datei"]}')


def hash_vor_ort(ort):
    """Hash einer Datei oder eines Archivmitglieds vor Ort (Archiv!Mitglied, auch verschachtelt)."""
    teile = ort.split('!')
    with Path(teile[0]).open('rb') as f:
        roh = f.read()
    h = hashlib.sha256(roh).hexdigest()
    for name in teile[1:]:
        with zipfile.ZipFile(io.BytesIO(roh)) as z:
            roh = z.read(name)
        h = hashlib.sha256(roh).hexdigest()
    return h


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    p.add_argument('--voll', metavar='VERZEICHNIS', help='vollständige Einzelauszüge der nur als Übersicht erfassten Bestände '
                    'dorthin schreiben (nicht ins Repo)')
    p.add_argument('--aus-roh', metavar='DATEI', help='die gespeicherte Rohfassung einer Sammlung verwenden statt neu sammeln '
                    '(Prüfung und Ausgabe werden daraus neu erzeugt)')
    args = p.parse_args()
    da = all(Path(n).is_dir() for n in [DOK, RH])
    if args.check:
        need(AUSGABE.is_file(), 'stored inventory missing')
        d = load(AUSGABE)
        stichprobe = None
        if da:
            h = [e for e in entpacken(d['dateien']) if e['sha256'] and not e['im_archiv'] and Path(e['pfad']).is_file()]
            schritt = max(1, len(h) // 150)
            stichprobe = [(e['pfad'], e['sha256']) for e in (h if args.voll else h[::schritt])]
        pruefen(d, stichprobe)
        need(SEITE.is_file() and SEITE.read_text(encoding='utf-8') == render(d), 'stale inventory page')
    else:
        need(da, 'research holdings are not available on this machine')
        if args.aus_roh:
            d = load(args.aus_roh)
        else:
            auszuege = None
            if args.voll:
                auszuege = Path(args.voll)
                need(not auszuege.exists(), f'full listing directory must be new: {auszuege}')
                auszuege.mkdir(parents=True)
            d = sammeln(auszuege)
            d['dateien'] = packen(d['dateien'])
            ROHFASSUNG.write_text(text(d), encoding='utf-8')
            print(f'ROHFASSUNG {ROHFASSUNG}', flush=True)
        einzeln = entpacken(d['dateien'])
        d['lean_fassungen'] = lean_fassungen(einzeln)
        d['genannt'] = genannte(einzeln)
        d['zahlen'] = zahlen(einzeln)
        pruefen(d)
        AUSGABE.write_text(text(d), encoding='utf-8')
        SEITE.write_text(render(d), encoding='utf-8')
        d = load(AUSGABE)
    f = entpacken(d['dateien'])
    print(f"INVENTORY_OK {len(f)} file entries; {len({e['sha256'] for e in f if e['sha256']})} distinct contents; "
          f"{len(d['genannt'])} named items, {sum(not g['vorkommen'] for g in d['genannt'])} not found; "
          f"{len(d['lean_fassungen'])} Lean file names; {sum(v for k, v in d['uebersprungen'].items() if k.startswith('bau:'))} "
          f"build files counted only; {len(d['grosse_archive'])} large archives, {len(d['grosse_bestaende'])} large folders, "
          f"{len(d['projektbestaende'])} project folders as overview")


if __name__ == '__main__':
    sys.exit(main())
