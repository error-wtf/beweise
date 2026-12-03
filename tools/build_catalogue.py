#!/usr/bin/env python3
"""Build the source-linked proof catalogue; lexical catalogue, not Lean elaboration."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
REGISTER = ROOT/'register/eigene-lean-dateien.json'
PAGES = ROOT/'docs/module'
DETAIL = ROOT/'docs/module-einordnung.tsv'
DECL = re.compile(r'^([ \t]*)(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped)\s+)*(theorem|lemma|example|axiom)\b[ \t]*([^\s(:{\[]*)', re.M)
BOUNDARY = re.compile(r'^([ \t]*)(?:@\[|(?:private |protected |public |noncomputable |unsafe |partial |local |scoped )*(?:def|abbrev|theorem|lemma|example|axiom|instance|inductive|structure|class|mutual|set_option|section|namespace|end|attribute|open|variable|import)\b|#(?:check|print|eval)\b)', re.M)
IMPORT = re.compile(r'^(?:public |private )?import (?:all )?([^\s]+)', re.M)
NAMESPACE = re.compile(r'^[ \t]*namespace ([^\s]+)', re.M)
STARTS = {'rw': 'schreibt mit angegebenen Gleichheiten um', 'rwa': 'schreibt um und benutzt eine passende Annahme', 'simp': 'normalisiert mit Simp-Regeln und den angegebenen Zusätzen', 'simpa': 'vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich', 'field_simp': 'beseitigt Nenner unter den erforderlichen Nichtnullbedingungen', 'ring': 'normalisiert Polynomidentitäten', 'ring_nf': 'normalisiert Polynomterme', 'linarith': 'verknüpft lineare Gleichungen/Ungleichungen', 'nlinarith': 'verknüpft auch nichtlineare algebraische Fakten', 'omega': 'entscheidet ausgewählte lineare Ganzzahlarithmetik', 'norm_num': 'wertet exakte Zahlenarithmetik und Vergleiche aus', 'exact': 'übergibt einen expliziten Beweisterm', 'apply': 'reduziert das Ziel auf die Prämissen eines Beweisterms', 'rfl': 'nutzt definitorische Gleichheit', 'ext': 'reduziert Gleichheit auf komponentenweise Gleichheit', 'intro': 'führt Voraussetzungen oder gebundene Variablen ein', 'rcases': 'zerlegt eine Fall-, Existenz- oder Produktstruktur', 'by_cases': 'führt eine Fallunterscheidung durch', 'constructor': 'zerlegt das Ziel über seine Konstruktoren', 'calc': 'verkettet Gleichheiten oder Ungleichungen', 'fun_prop': 'beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln', 'positivity': 'bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen', 'filter_upwards': 'kombiniert eventuale Aussagen im selben Filter', 'exact_mod_cast': 'transportiert einen Beweis über passende Zahltyp-Coercions', 'convert': 'stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele', 'subst': 'eliminiert eine Variable über eine Gleichheit', 'decide': 'wertet eine entscheidbare Proposition aus', 'aesop': 'sucht mit registrierten Regeln nach einem Beweis'}
TOKENS = re.compile(r'(?<![\w\'\.])(' + '|'.join(STARTS) + r')(?![\w\'\.])')
HOLE = re.compile(r'(?<![\w.\'])s(?:orry|orryAx)(?![\w.\'])|(?<!\w)admit(?!\w)')


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def page_name(source):
    return '__'.join(Path(source).parts[1:]).removesuffix('.lean')+'.md'


def proof_status_rows(records):
    result=['', '## Prüfstatus dieser Fassung', '',
            'Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.', '']
    if not records:
        return result+['Kein passender Prüfbeleg im erfassten Belegsatz. Das ist keine Widerlegung. [Prüfstatus aller Dateien](../PRUEFSTATUS.md).']
    result+=['| Lauf | Status | Geprüfte Quellstelle | Beleg |', '|---|---|---|---|']
    for r in records:
        metric=r['theorem_inventory']
        num=f'; {metric} Theorem-Einträge' if metric is not None else (f'; {len(r["named_axiom_queries"])} Axiomabfragen' if r['named_axiom_queries'] else '')
        detail=' · '.join(f'[{title}](../../{quote(r[key])})' for key,title in [('receipt','Quittung'),('log','Rohlog'),('auditor','Theorem-Typen')] if r[key])
        result.append(f'| {r["title"]} | `{r["status"]}`{num} | [`{r["module"]}`](../../{quote(r["checked_source"])}) | {detail} |')
    primary=next((r for r in records if r['run'] in {'replay-rh','ssz-portal-v2','ssz-verwandt'}),None)
    if primary and primary['named_axiom_queries']:
        scope={'replay-rh':'im vollständigen RH-Replay','ssz-portal-v2':'im SSZ-Portal-V2-Replay',
               'ssz-verwandt':'im Replay der SSZ-verwandten Quellen'}[primary['run']]
        result+=['', f'Benannte transitive Axiome {scope} (kein Ersatz für die Signaturprüfung):', '']
        for name,axioms in sorted(primary['named_axiom_queries'].items()):
            result.append(f'- `{name}`: '+(', '.join(f'`{a}`' for a in axioms) if axioms else 'keine')+'.')
    return result


def mask(text):
    """Keep offsets and line breaks while hiding strings and nested comments."""
    out = list(text)
    i, depth = 0, 0
    quoted = False
    while i < len(text):
        pair = text[i:i+2]
        if pair == '/-' and not quoted:
            depth += 1
            out[i:i+2] = '  '
            i += 2
        elif pair == '-/' and depth:
            depth -= 1
            out[i:i+2] = '  '
            i += 2
        elif depth:
            if text[i] != '\n':
                out[i] = ' '
            i += 1
        elif quoted and text[i] == '\\' and i+1 < len(text):
            out[i:i+2] = '  '
            i += 2
        elif text[i] == '"':
            quoted = not quoted
            out[i] = ' '
            i += 1
        elif quoted:
            if text[i] != '\n':
                out[i] = ' '
            i += 1
        elif pair == '--':
            stop = text.find('\n', i)
            if stop < 0: stop = len(text)
            out[i:stop] = ' '*(stop-i)
            i = stop
        else:
            i += 1
    return ''.join(out)


def proof_separator(source):
    stack = []
    delimiters = {'(':')', '{':'}', '[':']', '⟨':'⟩', '⦃':'⦄'}
    for i, c in enumerate(source):
        if not stack and source.startswith(':=', i):
            return i
        if c in delimiters:
            stack.append(delimiters[c])
        elif stack and c == stack[-1]:
            stack.pop()
    return None


def statements(text):
    code = mask(text)
    bounds = list(BOUNDARY.finditer(code))
    out = []
    for decl in DECL.finditer(code):
        indent, kind, name = decl.groups()
        pos = decl.start()
        end = next((b.start() for b in bounds if b.start() > pos and len(b[1]) <= len(indent)), len(code))
        raw = text[pos:end].strip()
        shown = code[pos:end]
        sep = proof_separator(shown)
        signature = text[pos:pos+sep].strip() if sep is not None else raw
        pbody = shown[sep+2:] if sep is not None else ''
        tactics = list(dict.fromkeys(TOKENS.findall(pbody)))
        line = text.count('\n',0,pos)+1
        out.append(dict(kind=kind, name=name if kind != 'example' and name else f'<anonym:{line}>',
                        line=line, signature=signature, tactics=tactics, has_hole=bool(HOLE.search(pbody))))
    return out, IMPORT.findall(code), NAMESPACE.findall(code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='fail if generated output would change')
    args = parser.parse_args()
    own = json.loads(REGISTER.read_text())
    evidence = {r['path']:r for r in json.loads((REGISTER.parent/'datei-pruefstatus.json').read_text())['files']}
    manual = dict(line.split('\t',1) for line in DETAIL.read_text().splitlines() if line)
    mapping = []
    outputs = {}
    index = ['# Eigene Lean-Module – Einzelbelege', '', 'Generiert aus den bytegebundenen Quellen. Handgeschriebene Einordnung ist gesondert bezeichnet. Siehe auch [Gesamtleseführung](METHODIK.md).', '', '| Modul (Quelle) | Einzelnachweise | Erfasste Deklarationen |', '|---|---|---:|']
    for r in sorted(own, key=lambda a:a['path']):
        p = ROOT/r['path']; data = p.read_bytes()
        if digest(data) != r['sha256']:
            raise ValueError(f'file digest mismatch: {p.relative_to(ROOT)}')
        name = p.stem
        page = page_name(r['path'])
        exact = evidence[r['path']]
        if exact['sha256'] != r['sha256']:
            raise ValueError(f'evidence-index digest mismatch: {r["path"]}')
        text = data.decode()
        decls, imports, namespaces = statements(text)
        if len(set(d['line'] for d in decls)) != len(decls):
            raise ValueError(f'duplicate declaration line in {p}')
        mapping.append({'source':r['path'], 'sha256':r['sha256'], 'page':f'docs/module/{page}', 'imports_lexical':imports, 'declarations_lexical':decls})
        source = '../../'+quote(r['path'])
        pagebody = [f'# {p.name}', '', f'- Quelle: [{r["path"]}]({source})',
                    f'- Herkunft im Arbeitsbestand: `{r["origin"]}`; Zuordnung: {r["family"]}.',
                    f'- SHA-256: `{r["sha256"]}`; Arbeitsstand (mtime, UTC): `{r["mtime_utc"]}`.',
                    '- Git-Metadaten für die exakten Bytes: '+ (f'`{r["git_exact_commit"]}`; `{r["git_author_label"]}` am `{r["git_author_datetime"]}`.' if r['git_exact_commit'] else 'kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.'),
                    '- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.',
                    '- Importzeilen: '+(', '.join(f'`{i}`' for i in imports) if imports else 'keine expliziten Treffer; Lean kann implizit `Init` laden.') ,
                    '- Namespace-Zeilen: '+(', '.join(f'`{i}`' for i in namespaces) if namespaces else 'keine expliziten Treffer.')]
        if r['source_url']: pagebody.append(f'- [Quellblob am identischen Git-Commit]({r["source_url"]})')
        pagebody.extend(proof_status_rows(exact['evidence']))
        note=manual.get(r['path'],manual.get(name))
        if not note and r['path'].startswith('eigen/ssz-verwandt/'):
            note='Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.'
        if not note:
            note=('Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). '
                  'Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.' if r['path'].startswith('eigen/ssz/ergaenzungen/') else
                  'Für diesen Stand ist noch keine eigene fachliche Zusammenfassung hinterlegt. Die Einzelstellen unten belegen Quelltext und konkrete Voraussetzungen, keine zusätzliche Beweisprüfung.')
        pagebody += ['', '## Fachliche Einordnung', '', note, '', '## Einzelaussagen', '']
        if not decls:
            pagebody.append('Kein eindeutiger Treffer für `theorem`, `lemma`, `example` oder `axiom`. Das Modul kann Definitionen, Reexporte, Prüfkommandos oder generierte Deklarationen enthalten.')
        for d in decls:
            pagebody.extend([f'### `{d["name"]}` · {d["kind"]}', '', f'[Original, Zeile {d["line"]}]({source}#L{d["line"]}). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.', '', '```lean',d['signature'],'```',''])
            if d['kind']=='axiom':
                pagebody.append('Postulat, kein erbrachter Beweis.')
            elif d['has_hole']:
                pagebody.append('Das Skript enthält einen möglichen offenen Schritt oder eine Negativkontrolle; nicht als abgeschlossener Beweis werten.')
            if d['tactics']:
                pagebody.append('Im Beweisskript sichtbar: '+ '; '.join(f'`{t}` ({STARTS[t]})' for t in d['tactics'])+'.')
            elif d['kind']!='axiom':
                pagebody.append('Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.')
            pagebody.append('')
        pagebody += ['## Methodengrenze', '', 'Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.', '']
        outputs[PAGES/page] = '\n'.join(pagebody)
        index.append(f'| `{r["path"]}` | [Einzelbelege](module/{quote(page)}) | {len(decls)} |')
    outputs[ROOT/'docs/MODULE.md'] = '\n'.join(index)+'\n'
    outputs[ROOT/'register/deklarationen-quelltext.json'] = json.dumps(mapping,ensure_ascii=False,indent=2)+'\n'
    expected_paths = set(outputs)
    if PAGES.exists() and set(PAGES.glob('*.md'))-expected_paths:
        raise ValueError('unexpected generated pages; review the mapping before removing pages')
    for path, content in outputs.items():
        if args.check:
            if not path.exists() or path.read_bytes()!=content.encode():
                raise ValueError(f'stale generated file: {path.relative_to(ROOT)}')
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(content,encoding='utf-8')
    print('CATALOG_OK',len(own),sum(len(d['declarations_lexical']) for d in mapping),len(manual))


if __name__ == '__main__':
    main()
