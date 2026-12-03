# Mathverify.VolterraCore

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/VolterraCore.lean)
- SHA-256: `0d46fc464dace585a0fb9cecf738acc0f24a91edeb537e025772d90ce5980fa8`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T13:55:24+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.VolterraCore.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.VolterraCore.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__VolterraCore.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `volterraUminus.eq_1`

```lean
∀ (θ : ℝ → ℂ) (α : ℂ) (x : ℝ),
  volterraUminus θ α x =
    Complex.exp (-Complex.I * α * ↑x) * ∫ (y : ℝ) in Set.Iic x, Complex.exp (Complex.I * α * ↑y) * θ y
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `volterraUplus.eq_1`

```lean
∀ (θ : ℝ → ℂ) (α : ℂ) (x : ℝ),
  volterraUplus θ α x =
    -Complex.exp (-Complex.I * α * ↑x) * ∫ (y : ℝ) in Set.Ioi x, Complex.exp (Complex.I * α * ↑y) * θ y
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `volterra_difference_identity`

```lean
∀ {θ : ℝ → ℂ} {α : ℂ},
  MeasureTheory.Integrable (fun y => Complex.exp (Complex.I * α * ↑y) * θ y) MeasureTheory.volume →
    ∀ (x : ℝ),
      volterraUminus θ α x - volterraUplus θ α x =
        Complex.exp (-Complex.I * α * ↑x) * ∫ (y : ℝ), Complex.exp (Complex.I * α * ↑y) * θ y
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `volterra_states_equal_at_zero`

```lean
∀ {θ : ℝ → ℂ} {α : ℂ},
  MeasureTheory.Integrable (fun y => Complex.exp (Complex.I * α * ↑y) * θ y) MeasureTheory.volume →
    ∫ (y : ℝ), Complex.exp (Complex.I * α * ↑y) * θ y = 0 → ∀ (x : ℝ), volterraUminus θ α x = volterraUplus θ α x
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
