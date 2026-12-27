"""Audit source availability only. No claim status is changed."""
from pathlib import Path
import json, hashlib, sys
root = Path(__file__).resolve().parents[2]
audit = root/'forschung/abdeckung'
units = json.loads((audit/'EINHEITEN.json').read_text())
pdfs = {r['sha256']:r for r in json.loads((root/'docs/pdf/katalog.json').read_text())}
print('# V30 · Quellen der offenen Archiveinheiten\n')
print('Die Tabelle prüft die Quellenzuordnung. Eine inhaltliche Prüfung jeder Aussage und eine unabhängige Gegenprüfung stehen noch aus. Aus dem Vorhandensein einer Datei folgt kein Beweis. Die drei TeX-Originale sind lokal nachgewiesen. Für zwei Originale sind öffentlich nur kontaktbereinigte Kopien verlinkt.\n')
print('| Einheit | Manuskript | Quelle |')
print('|---|---|---|')
for key,v in sorted(units.items()):
    if v['audit']!='gefordert' or (audit/'claims'/(key+'.json')).exists():
        continue
    doc=v['dokument']
    digest=doc['sha256']
    if '--local' in sys.argv and hashlib.sha256(Path(doc['pfad']).read_bytes()).hexdigest()!=digest:
        raise ValueError(key)
    if doc['art']=='tex':
        label='TeX · lokal'
    else:
        copy={'D048':'natural-boundary-of-black-holes','D065':'paradox-of-singularities'}.get(key)
        item=next(r for r in pdfs.values() if r['contact_removed'] and copy in r['file']) if copy else pdfs[digest]
        if hashlib.sha256((root/'docs/pdf'/item['file']).read_bytes()).hexdigest()!=item['sha256']:
            raise ValueError(key)
        label='['+('Kontakt entfernt' if copy else 'PDF · identisch')+'](../pdf/'+item['file']+')'
    print('|',key,'|',v['titel'].replace('|','/'),'|',label,'|')
