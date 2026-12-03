# Mathverify.SszP0Metrics

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/SszP0Metrics.lean)
- SHA-256: `caaa11910d6bacdaa7f8c39dcea47ff614539e0fe53f0f852622a5cc30e9b4a8`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-22T06:13:38+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszP0Metrics.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszP0Metrics.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__SszP0Metrics.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `p0_a2_truncation`

```lean
∀ (u : ℝ), (1 + u) ^ 2 * (1 - 2 * u + 3 * u ^ 2) = 1 + 4 * u ^ 3 + 3 * u ^ 4
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_b1_expansion`

```lean
∀ (u : ℝ), (1 + u) ^ 2 = 1 + 2 * u + u ^ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_gamma_beta_instantiation`

```lean
(3 + 2) / 2 = 5 / 2 ∧ 2 / 2 = 1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_misner_sharp`

```lean
∀ (r l : ℝ), r ≠ 0 → l ≠ 0 → r + l ≠ 0 → r * (1 - 1 / (1 + l / r) ^ 2) / (2 * l) = r * (2 * r + l) / (2 * (r + l) ^ 2)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_ms_at_two_l`

```lean
∀ (l : ℝ), l ≠ 0 → 2 * l * (2 * (2 * l) + l) / (2 * (2 * l + l) ^ 2) = 5 / 9
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `p0_perihelion_ratio_half`

```lean
(2 + 2 * 1 - 5 / 2) / 3 = 1 / 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `split_diagnostic_one_over_289`

```lean
1 - 4 * (2 / 3 * 3 / 4) / (2 / 3 + 3 / 4) ^ 2 = 1 / 289
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `split_diagnostic_one_over_290`

```lean
1 - (2 / 3 + 3 / 4) ^ 2 / (2 * ((2 / 3) ^ 2 + (3 / 4) ^ 2)) = 1 / 290
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `split_diagnostics_distinct`

```lean
1 / 290 ≠ 1 / 289
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `tinv_s_components`

```lean
68 / 100 / (24 / 25) = 17 / 24 ∧
  -1 / 25 * 25 / 24 = -1 / 24 ∧ 68 / 100 / (24 / 25) = 17 / 24 ∧ -1 / 25 * 25 / 24 = -1 / 24
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `twofold_det_factorization`

```lean
∀ (w k : ℝ),
  (w ^ 2 - 7 / 10 * k ^ 2) ^ 2 - (1 / 5 * w ^ 2 - 1 / 10 * k ^ 2) ^ 2 =
    24 / 25 * (w ^ 2 - 2 / 3 * k ^ 2) * (w ^ 2 - 3 / 4 * k ^ 2)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `twofold_eigen_three_quarters`

```lean
(3 / 4) ^ 2 - 17 / 12 * (3 / 4) + 1 / 2 = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `twofold_eigen_two_thirds`

```lean
(2 / 3) ^ 2 - 17 / 12 * (2 / 3) + 1 / 2 = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
