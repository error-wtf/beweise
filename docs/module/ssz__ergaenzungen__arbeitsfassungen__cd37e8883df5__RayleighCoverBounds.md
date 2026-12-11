# RayleighCoverBounds.lean

- Quelle: [eigen/ssz/ergaenzungen/arbeitsfassungen/cd37e8883df5/RayleighCoverBounds.lean](../../eigen/ssz/ergaenzungen/arbeitsfassungen/cd37e8883df5/RayleighCoverBounds.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/RayleighCoverBounds.lean`; Zuordnung: SSZ-Ergänzung: arbeitsfassungen.
- SHA-256: `cd37e8883df5d09a9ac5daea73ae479716efdb3c0d6443db6f6a0f3271db05c9`; Arbeitsstand (mtime, UTC): `2026-11-25T03:34:21.522328+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ContinuousSpectralCertificate`
- Namespace-Zeilen: `RayleighCoverBounds`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`RayleighCoverBounds`](../../eigen/ssz/ergaenzungen/arbeitsfassungen/cd37e8883df5/RayleighCoverBounds.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-ArbeitsFassungen__RayleighCoverBounds.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-ArbeitsFassungen__RayleighCoverBounds.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `lower_of_cover` · theorem

[Original, Zeile 12](../../eigen/ssz/ergaenzungen/arbeitsfassungen/cd37e8883df5/RayleighCoverBounds.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem lower_of_cover (A : E →L[ℝ] E) {G : Finset E} {b L h : ℝ}
    (hne : ∃ w : E, ‖w‖ = 1) (hL : 0 ≤ L)
    (hunit : ∀ g ∈ G, ‖g‖ = 1)
    (hcover : ∀ w : E, ‖w‖ = 1 → ∃ g ∈ G, dist w g ≤ h)
    (hLip : ∀ w g : E, ‖w‖ = 1 → ‖g‖ = 1 →
      |⟪w, A w⟫_ℝ - ⟪g, A g⟫_ℝ| ≤ L * dist w g)
    (lower : ∀ g ∈ G, b ≤ ⟪g, A g⟫_ℝ) :
    b - L * h ≤ rayleighMin A
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
