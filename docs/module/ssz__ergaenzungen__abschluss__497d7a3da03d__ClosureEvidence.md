# ClosureEvidence.lean

- Quelle: [eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean](../../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean)
- Herkunft im Arbeitsbestand: `beweise/review/portal/assets/proofs/ssz/ClosureEvidence.lean`; Zuordnung: SSZ-Ergänzung: abschluss.
- SHA-256: `497d7a3da03d9e78711730fe24c91693c2d02bff7ab0b983f6dc588b9baf8dd0`; Arbeitsstand (mtime, UTC): `2026-11-25T02:32:25.120395+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Init`
- Namespace-Zeilen: `ClosureEvidence`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`ClosureEvidence`](../../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Abschluss__ClosureEvidence.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Abschluss__ClosureEvidence.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `ready_iff` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ready_iff (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) :
    nodeReady summary tests deps result prior = true ↔
      summary = true ∧ tests ≠ [] ∧ (∀ key ∈ tests, result key = some true) ∧
      (∀ key ∈ deps, prior key = true)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `reject_missing_test` · theorem

[Original, Zeile 20](../../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reject_missing_test (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) {key : α}
    (registered : key ∈ tests) (missing : result key = none) :
    nodeReady summary tests deps result prior = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `reject_failed_dependency` · theorem

[Original, Zeile 30](../../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reject_failed_dependency (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) {key : α}
    (required : key ∈ deps) (failed : prior key = false) :
    nodeReady summary tests deps result prior = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `<anonym:40>` · example

[Original, Zeile 40](../../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : nodeReady true [0] [1] (fun _ : Nat => some true) (fun _ => true) = true
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `<anonym:41>` · example

[Original, Zeile 41](../../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean#L41). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : nodeReady true ([] : List Nat) [] (fun _ => some true) (fun _ => true) = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
