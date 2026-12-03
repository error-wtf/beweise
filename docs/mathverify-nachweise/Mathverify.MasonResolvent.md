# Mathverify.MasonResolvent

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/MasonResolvent.lean)
- SHA-256: `66c02642a251e92c4a10ff232a7f348a97814a883d5aeb4e8ace3ff88dba1f75`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T23:41:57+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.MasonResolvent.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.MasonResolvent.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__MasonResolvent.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `mason_geom_sum`

```lean
∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] (K : Matrix n n ℝ) (N : ℕ),
  (1 - K) * ∑ k ∈ Finset.range (N + 1), K ^ k = 1 - K ^ (N + 1)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `mason_geom_sum._abel_1_1`

```lean
∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] (K : Matrix n n ℝ) (N : ℕ),
  1 - K ^ (N + 1) + (K ^ (N + 1) - K ^ (N + 2)) = 1 - K ^ (N + 1 + 1)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `mason_instance_two_thirds`

```lean
15 • !![5; 1] = !![5, -5; 2, 1] * !![10; -5]
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `mason_nilpotent_inverse`

```lean
∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] (K : Matrix n n ℝ) (N : ℕ),
  K ^ (N + 1) = 0 → (1 - K) * ∑ k ∈ Finset.range (N + 1), K ^ k = 1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `mason_two_kernel`

```lean
∀ (a b c d f₁ f₂ : ℝ), (a * d - b * c) • !![f₁; f₂] = !![a, b; c, d] * !![d * f₁ - b * f₂; a * f₂ - c * f₁]
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `ssz_block_kernel`

```lean
∀ (b v w R₁ R₂ : ℝ),
  (4 * b * w - v * v) • !![R₁; R₂] = !![2 * b, v; v, 2 * w] * !![2 * w * R₁ - v * R₂; 2 * b * R₂ - v * R₁]
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
