# SagnacFormal.lean

- Quelle: [eigen/ssz/ergaenzungen/transport/2b102047e8f6/SagnacFormal.lean](../../eigen/ssz/ergaenzungen/transport/2b102047e8f6/SagnacFormal.lean)
- Herkunft im Arbeitsbestand: `beweise/lean_extractor/src/Mathverify/SagnacFormal.lean`; Zuordnung: SSZ-Ergänzung: transport.
- SHA-256: `2b102047e8f6e181d5f1b89b150db7d3cd39bccfebae7e39235538434f031ac7`; Arbeitsstand (mtime, UTC): `nicht belegt`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`, `Mathverify.Sylvester3x3`, `Mathverify.VolterraCore`, `Mathverify.E067_LEAN_A_Cone`, `Mathverify.SSZKineticPos`
- Namespace-Zeilen: `SagnacFormal`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`SagnacFormal`](../../eigen/ssz/ergaenzungen/transport/2b102047e8f6/SagnacFormal.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Isoliert Symmetrie, Ordnung und Grenzfälle der formal definierten Sagnac-Ausdrücke. Ein Satz über die gewählte Formel ist kein experimenteller Nachweis oder eine Herleitung aus einer Feldwirkung.

## Einzelaussagen

### `sagnac_full_holonomy` · theorem

[Original, Zeile 29](../../eigen/ssz/ergaenzungen/transport/2b102047e8f6/SagnacFormal.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sagnac_full_holonomy
    {θ : ℝ → ℂ} {α ν : ℂ} {K : Matrix (Fin 3) (Fin 3) ℝ} {fh : ℝ}
    (hI : Integrable (fun (y : ℝ) => Complex.exp (Complex.I * α * y) * θ y) volume)
    (hvol : ∀ x : ℝ, volterraUminus θ α x - volterraUplus θ α x = 0)
    (hsyl : ∀ (a b c d e f x y z : ℝ),
        0 < a → 0 < a * c - b * b → 0 < det3 a b c d e f →
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
        0 < q3 a b c d e f x y z)
    (he067 : ∀ (K' G' : Matrix (Fin 3) (Fin 3) ℝ) (fh' ν' : ℝ),
        G' = fh' • K' →
        Matrix.det (ν'^2 • K' - G') = (ν'^2 - fh') ^ 3 * Matrix.det K')
    (hkin : ∀ (a b c d e f u v : ℝ),
        0 < a → b * b < a * c → 0 < a * c - b * b →
        0 < a * u * u + 2 * b * u * v + c * v * v) :
    ∀ x : ℝ, 0 = 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rfl` (nutzt definitorische Gleichheit); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
