# ClosureEvaluatorSoundness.lean

- Quelle: [eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/ClosureEvaluatorSoundness.lean`; Zuordnung: SSZ-Ergänzung: abschluss.
- SHA-256: `309415bfd2d1aa28a5b5d3e7973cf51029a3011e4307ae0f5083dffce0dc4c7f`; Arbeitsstand (mtime, UTC): `2026-11-25T03:34:21.522848+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 26 Theorem-Einträge | [`ClosureEvaluatorSoundness`](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Abschluss__ClosureEvaluatorSoundness.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Abschluss__ClosureEvaluatorSoundness.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `missing_result_blocks` · theorem

[Original, Zeile 79](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem missing_result_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String}
    (h : results g = none) :
    gateVerdict declared deps results tree g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `unknown_blocks` · theorem

[Original, Zeile 88](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean#L88). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unknown_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ts : Option Nat}
    (h : results g = some ⟨GStatus.unknown, ts⟩) :
    gateVerdict declared deps results tree g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `stale_evidence_blocks` · theorem

[Original, Zeile 97](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean#L97). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem stale_evidence_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {g : String}
    (h : results g = some ⟨GStatus.pass, some 5⟩) :
    gateVerdict declared deps results 7 g = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `dep_fail_blocks` · theorem

[Original, Zeile 106](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean#L106). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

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

[Original, Zeile 119](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean#L119). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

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

[Original, Zeile 131](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean#L131). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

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

[Original, Zeile 152](../../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean#L152). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem closure_pass_implies_genuine {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ids : List String}
    (h : closurePass declared ids deps results tree = true)
    (hg : g ∈ ids) :
    ∃ t, results g = some (GRes.mk GStatus.pass (some t)) ∧ t = tree
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `subst` (eliminiert eine Variable über eine Gleichheit).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
