# MoreResults.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/d529c8b15fdd/MoreResults.lean](../../eigen/ssz/ergaenzungen/operatoren/d529c8b15fdd/MoreResults.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/MoreResults.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `d529c8b15fddc012d9ce02eb66d9702ea420011cabeda7bec7f6be8aa40fc8f0`; Arbeitsstand (mtime, UTC): `2026-11-25T03:48:58.926776+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `PhysicsMethod`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`MoreResults`](../../eigen/ssz/ergaenzungen/operatoren/d529c8b15fdd/MoreResults.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__MoreResults.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__MoreResults.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `radial_cover` · theorem

[Original, Zeile 6](../../eigen/ssz/ergaenzungen/operatoren/d529c8b15fdd/MoreResults.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem radial_cover {I G : Set ℝ} (K : ℝ → E →L[ℝ] E) (b L h : ℝ)
    (hL : 0 ≤ L) (cover : ∀ r ∈ I, ∃ s ∈ G, |r-s| ≤ h)
    (lip : ∀ r ∈ I, ∀ s ∈ G, ‖K r - K s‖ ≤ L*|r-s|)
    (samples : ∀ s ∈ G, ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v,K s v⟫_ℝ) :
    ∀ r ∈ I, ∀ v : E, ‖v‖ = 1 → b-L*h ≤ ⟪v,K r v⟫_ℝ
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `stencil_fourth_selects` · theorem

[Original, Zeile 19](../../eigen/ssz/ergaenzungen/operatoren/d529c8b15fdd/MoreResults.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem stencil_fourth_selects (cx cy cd c0 : ℝ) (norm : 2*cx+4*cd=2)
 (square : cx=cy) (fourth : 2*cx+4*cd=3*(4*cd)) (mass : c0+2*cx+2*cy+4*cd=0) :
 cd=1/6 ∧ cx=2/3 ∧ cy=2/3 ∧ c0= -10/3
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
