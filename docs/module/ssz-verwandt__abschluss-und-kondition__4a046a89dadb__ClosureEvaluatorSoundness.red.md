# ClosureEvaluatorSoundness.red.lean

- Quelle: [eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean)
- Herkunft im Arbeitsbestand: `physics/formal-science-upgrade.zSJ72gM0/full-closure/ClosureEvaluatorSoundness.red.lean`; Zuordnung: SSZ-Bezug: abschluss-und-kondition.
- SHA-256: `4a046a89dadb1fe933b73ac9d9e004e0e2536220fa9f277246f587dc2e47ab2b`; Arbeitsstand (mtime, UTC): `2026-11-24T13:18:53.211305+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `OFFEN_ERWARTET_ROT` | [`ClosureEvaluatorSoundness.red`](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Einzelbezug__ClosureEvaluatorSoundness_red.compile.log) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `missing_result_blocks` · theorem

[Original, Zeile 79](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem missing_result_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String}
    (h : results g = none) :
    gateVerdict declared deps results tree g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `unknown_blocks` · theorem

[Original, Zeile 88](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean#L88). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unknown_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ts : Option Nat}
    (h : results g = some ⟨GStatus.unknown, ts⟩) :
    gateVerdict declared deps results tree g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `stale_evidence_blocks` · theorem

[Original, Zeile 97](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean#L97). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem stale_evidence_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {g : String}
    (h : results g = some ⟨GStatus.pass, some 5⟩) :
    gateVerdict declared deps results 7 g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `dep_fail_blocks` · theorem

[Original, Zeile 106](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean#L106). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem dep_fail_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g d : String}
    (hrg : results g = some ⟨GStatus.pass, some tree⟩)
    (hdeps : deps g = [d])
    (hdecl : declared d = true)
    (hrd : results d = some ⟨GStatus.fail, none⟩) :
    gateVerdict declared deps results tree g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `undeclared_dep_blocks` · theorem

[Original, Zeile 119](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean#L119). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem undeclared_dep_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {g d : String}
    (hrg : results g = some ⟨GStatus.pass, some 5⟩)
    (hdeps : deps g = [d])
    (hdecl : declared d = false)
    (hrd : results d = none) :
    gateVerdict declared deps results 5 g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `missing_result_breaks_closure` · theorem

[Original, Zeile 131](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean#L131). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem missing_result_breaks_closure {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ids : List String}
    (hres : results g = none) (hg : g ∈ ids)
    (h : closurePass declared ids deps results tree = true) :
    False
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `closure_pass_implies_genuine` · theorem

[Original, Zeile 152](../../eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean#L152). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem closure_pass_implies_genuine {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ids : List String}
    (h : closurePass declared ids deps results tree = true)
    (hg : g ∈ ids) :
    ∃ t, results g = some (GRes.mk GStatus.pass (some t)) ∧ t = tree
```

Das Skript enthält einen möglichen offenen Schritt oder eine Negativkontrolle; nicht als abgeschlossener Beweis werten.
Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
