# AxiomPolicySoundness.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/e15a1320e4ec/AxiomPolicySoundness.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/e15a1320e4ec/AxiomPolicySoundness.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/AxiomPolicySoundness.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `e15a1320e4ecca4df87615a716448517017e24aa8dd04491b98b628492992bab`; Arbeitsstand (mtime, UTC): `2026-11-25T03:35:27.232627+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Lean`
- Namespace-Zeilen: `Audit`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`AxiomPolicySoundness`](../../eigen/ssz-verwandt/abnahme-und-negativtests/e15a1320e4ec/AxiomPolicySoundness.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-AbnahmeNegativ__AxiomPolicySoundness.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-AbnahmeNegativ__AxiomPolicySoundness.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `forbidden_blocks` · theorem

[Original, Zeile 6](../../eigen/ssz-verwandt/abnahme-und-negativtests/e15a1320e4ec/AxiomPolicySoundness.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem forbidden_blocks {x : Name} {ds : List Name} (hx : x ∈ ds) (h : allowed x = false) (b : Bool) : policy b ds = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
