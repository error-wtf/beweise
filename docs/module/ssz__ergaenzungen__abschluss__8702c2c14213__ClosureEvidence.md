# ClosureEvidence.lean

- Quelle: [eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean)
- Herkunft im Arbeitsbestand: `physics/clones/SSZ_FULL_CLOSURE/formal/ClosureEvidence.lean`; Zuordnung: SSZ-Ergänzung: abschluss.
- SHA-256: `8702c2c142137ee08be8828d79955676bdb8dac0f6c9cfd644fa635c90ef41b9`; Arbeitsstand (mtime, UTC): `2026-11-25T03:42:29.361423+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Init`
- Namespace-Zeilen: `ClosureEvidence`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`fassungen.f8702c2c14213.ClosureEvidence`](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Abschluss__8702c2c14213_ClosureEvidence.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Abschluss__8702c2c14213_ClosureEvidence.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `ready_iff` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ready_iff (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) :
    nodeReady summary tests deps result prior = true ↔
      summary = true ∧ tests ≠ [] ∧ (∀ key ∈ tests, result key = some true) ∧
      (∀ key ∈ deps, prior key = true)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `reject_missing_test` · theorem

[Original, Zeile 20](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reject_missing_test (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) {key : α}
    (registered : key ∈ tests) (missing : result key = none) :
    nodeReady summary tests deps result prior = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `reject_failed_dependency` · theorem

[Original, Zeile 30](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reject_failed_dependency (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) {key : α}
    (required : key ∈ deps) (failed : prior key = false) :
    nodeReady summary tests deps result prior = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `<anonym:40>` · example

[Original, Zeile 40](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : nodeReady true [0] [1] (fun _ : Nat => some true) (fun _ => true) = true
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `<anonym:41>` · example

[Original, Zeile 41](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean#L41). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : nodeReady true ([] : List Nat) [] (fun _ => some true) (fun _ => true) = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `member_ready_iff` · theorem

[Original, Zeile 52](../../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean#L52). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem member_ready_iff (expected : String) (receipt : Option String) (priorReady : Bool) :
    memberReady expected receipt priorReady = true ↔ receipt = some expected ∧ priorReady = true
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
