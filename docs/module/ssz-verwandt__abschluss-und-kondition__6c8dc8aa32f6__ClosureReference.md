# ClosureReference.lean

- Quelle: [eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean](../../eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/ClosureReference.lean`; Zuordnung: SSZ-Bezug: abschluss-und-kondition.
- SHA-256: `6c8dc8aa32f6773902b0e9d986d02c97f99ce3d0e75e37aefa2ffe49b3873d99`; Arbeitsstand (mtime, UTC): `2026-11-25T03:39:19.547824+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Lean`
- Namespace-Zeilen: `Ref`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 14 Theorem-Einträge | [`ClosureReference`](../../eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Einzelbezug__ClosureReference.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Einzelbezug__ClosureReference.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `empty_blocks` · theorem

[Original, Zeile 11](../../eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem empty_blocks : pass [] = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `self_cycle_blocks` · theorem

[Original, Zeile 12](../../eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem self_cycle_blocks : blocked [(true,[0])] = [0]
```

Im Beweisskript sichtbar: `decide` (wertet eine entscheidbare Proposition aus).

### `missing_blocks` · theorem

[Original, Zeile 13](../../eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem missing_blocks : blocked [(true,[1]),(true,[2])] = [0,1]
```

Im Beweisskript sichtbar: `decide` (wertet eine entscheidbare Proposition aus).

### `step_sound` · theorem

[Original, Zeile 18](../../eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem step_sound (rs : List Row) (n i : Nat) (h : i ∈ steps rs n) : Genuine rs i
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
