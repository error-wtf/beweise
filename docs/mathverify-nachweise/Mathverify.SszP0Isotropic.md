# Mathverify.SszP0Isotropic

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/SszP0Isotropic.lean)
- SHA-256: `06f3a7597d70f8b255f1aaadf1d958f64c2e9b582dc2733571fc3b5a48a22c94`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-22T07:07:19+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszP0Isotropic.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszP0Isotropic.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__SszP0Isotropic.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `a_u0_expansion`

```lean
∀ (a2 s1 w : ℝ),
  1 - 2 * (w + s1 * w ^ 2) + a2 * (w + s1 * w ^ 2) ^ 2 =
    1 - 2 * w + (a2 - 2 * s1) * w ^ 2 + 2 * a2 * s1 * w ^ 3 + a2 * s1 ^ 2 * w ^ 4
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `beta_coefficient`

```lean
∀ (a2 b1 s1 : ℝ), b1 + 2 * s1 = 0 → a2 - 2 * s1 = a2 + b1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `gamma_coefficient`

```lean
∀ (b1 s1 : ℝ), b1 + 2 * s1 = 0 → -2 * s1 = b1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `inversion_remainder`

```lean
∀ (s1 s2 w : ℝ),
  (1 + s1 * (w + s1 * w ^ 2) + s2 * (w + s1 * w ^ 2) ^ 2) * w - (w + s1 * w ^ 2) =
    (s1 ^ 2 + s2) * w ^ 3 + 2 * s1 * s2 * w ^ 4 + s1 ^ 2 * s2 * w ^ 5
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `isotropy_diff`

```lean
∀ (b1 b2 s1 s2 u : ℝ),
  (1 + s1 * u + s2 * u ^ 2) ^ 2 * (1 + b1 * u + b2 * u ^ 2) - (1 - s2 * u ^ 2) ^ 2 =
    (b1 + 2 * s1) * u + (s1 ^ 2 + 2 * s1 * b1 + b2 + 4 * s2) * u ^ 2 +
            (2 * s1 * s2 + 2 * s1 * b2 + s1 ^ 2 * b1 + 2 * s2 * b1) * u ^ 3 +
          (2 * s1 * b1 * s2 + s1 ^ 2 * b2 + 2 * s2 * b2) * u ^ 4 +
        (2 * s1 * b2 * s2 + b1 * s2 ^ 2) * u ^ 5 +
      b2 * s2 ^ 2 * u ^ 6
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `isotropy_solution`

```lean
∀ (b1 b2 s1 s2 : ℝ),
  b1 + 2 * s1 = 0 → s1 ^ 2 + 2 * s1 * b1 + b2 + 4 * s2 = 0 → s1 = -b1 / 2 ∧ s2 = (3 * b1 ^ 2 - 4 * b2) / 16
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `k2_first_order`

```lean
∀ (b1 s1 s2 w : ℝ),
  (1 + s1 * (w + s1 * w ^ 2) + s2 * (w + s1 * w ^ 2) ^ 2) ^ 2 * (1 + b1 * w) =
    1 + (2 * s1 + b1) * w + (3 * s1 ^ 2 + 2 * s2 + 2 * s1 * b1) * w ^ 2 +
                  (6 * s1 * s2 + 3 * s1 ^ 2 * b1 + 2 * s1 ^ 3 + 2 * s2 * b1) * w ^ 3 +
                (6 * s1 * b1 * s2 + 8 * s1 ^ 2 * s2 + 2 * s1 ^ 3 * b1 + s1 ^ 4 + s2 ^ 2) * w ^ 4 +
              (4 * s1 * s2 ^ 2 + 8 * s1 ^ 2 * s2 * b1 + 6 * s1 ^ 3 * s2 + s1 ^ 4 * b1 + s2 ^ 2 * b1) * w ^ 5 +
            (4 * s1 * b1 * s2 ^ 2 + 6 * s1 ^ 2 * s2 ^ 2 + 2 * s1 ^ 4 * s2 + 6 * s1 ^ 3 * s2 * b1) * w ^ 6 +
          (6 * s1 ^ 2 * s2 ^ 2 * b1 + 4 * s1 ^ 3 * s2 ^ 2 + 2 * s1 ^ 4 * s2 * b1) * w ^ 7 +
        (4 * s1 ^ 3 * s2 ^ 2 * b1 + s1 ^ 4 * s2 ^ 2) * w ^ 8 +
      b1 * s1 ^ 4 * s2 ^ 2 * w ^ 9
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `negprobe_flat_map`

```lean
∀ (b1 : ℝ), b1 ≠ 0 → b1 + 2 * 0 ≠ 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_beta_chain`

```lean
(3 + 2) / 2 = 5 / 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_gamma_chain`

```lean
2 / 2 = 1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_isotropic_s1`

```lean
2 + 2 * -1 = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_isotropy_residual_check`

```lean
(-1) ^ 2 + 2 * -1 * 2 + 1 + 4 * (1 / 2) = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `ppn_from_isotropy`

```lean
∀ (a2 b1 b2 s1 s2 : ℝ), b1 + 2 * s1 = 0 → s1 ^ 2 + 2 * s1 * b1 + b2 + 4 * s2 = 0 → 2 * -s1 = b1 ∧ a2 - 2 * s1 = a2 + b1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
