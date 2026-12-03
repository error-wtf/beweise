# Mathverify.OperatorEquiv

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/OperatorEquiv.lean)
- SHA-256: `5b2a57184cb3c7c0783725dd59236fc2f2650b2ece1fca4f56ab97034da2d2ba`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: `Mathverify.ConstraintElim`, `Mathverify.Sylvester3x3`
- Arbeitsstand: mtime `2026-10-11T11:15:41+00:00` (UTC; kein Schöpfungsdatum).
- Git-Zuordnung für dieselben Bytes: `262f80c86533cac23c57bf61c1d22f0078edc76d`, Label `error-wtf`, Git-Autorzeit `2026-10-11T13:16:15+02:00`.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.OperatorEquiv.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.OperatorEquiv.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__OperatorEquiv.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `OperatorEquiv.ker_iff_2x2`

```lean
∀ (a b c x y : ℝ),
  0 < c → 0 ≤ a - b * b / c → (OperatorEquiv.q2 a b c x y = 0 ↔ OperatorEquiv.schur a b c * x = 0 ∧ y + b * x / c = 0)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.ker_iff_block`

```lean
∀ (a b c f x y z : ℝ),
  0 < c →
    0 < f →
      0 ≤ a - b * b / c →
        (Sylvester3x3.q3 a b c 0 0 f x y z = 0 ↔ OperatorEquiv.schur a b c * x = 0 ∧ y + b * x / c = 0 ∧ z = 0)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.projection_still_fails`

```lean
∀ (a b c d e f : ℝ), 0 < c → ¬∀ (x y z : ℝ), Sylvester3x3.q3 a b c d e f x y z = Sylvester3x3.q3 a b c d e f x 0 z
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.psd_iff_reduced`

```lean
∀ (a b c f : ℝ), 0 < c → ((∀ (x y z : ℝ), 0 ≤ Sylvester3x3.q3 a b c 0 0 f x y z) ↔ 0 ≤ a - b * b / c ∧ 0 ≤ f)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.psd_iff_schur_nonneg`

```lean
∀ (a b c : ℝ), 0 < c → ((∀ (x y : ℝ), 0 ≤ OperatorEquiv.q2 a b c x y) ↔ 0 ≤ OperatorEquiv.schur a b c)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.q2._proof_1`

```lean
(1 + 1).AtLeastTwo
```

Transitive Axiome: `propext`.

### `OperatorEquiv.q2.eq_1`

```lean
∀ (a b c x y : ℝ), OperatorEquiv.q2 a b c x y = a * x * x + 2 * b * x * y + c * y * y
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.q2_min`

```lean
∀ (a b c x y : ℝ), 0 < c → OperatorEquiv.schur a b c * x ^ 2 ≤ OperatorEquiv.q2 a b c x y
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.q2_min_eq_iff`

```lean
∀ (a b c x y : ℝ), c ≠ 0 → (OperatorEquiv.q2 a b c x y = OperatorEquiv.schur a b c * x ^ 2 ↔ y + b * x / c = 0)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.q2_schur_decomp`

```lean
∀ (a b c x y : ℝ), c ≠ 0 → OperatorEquiv.q2 a b c x y = OperatorEquiv.schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.q3_block_split`

```lean
∀ (a b c f x y z : ℝ), Sylvester3x3.q3 a b c 0 0 f x y z = OperatorEquiv.q2 a b c x y + f * z ^ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.q3_schur_decomp`

```lean
∀ (a b c f x y z : ℝ),
  c ≠ 0 → Sylvester3x3.q3 a b c 0 0 f x y z = OperatorEquiv.schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2 + f * z ^ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.schur.eq_1`

```lean
∀ (a b c : ℝ), OperatorEquiv.schur a b c = a - b * b / c
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.schur_shift_differs_from_projection`

```lean
∀ (a b c x : ℝ), 0 < c → b * x ≠ 0 → OperatorEquiv.q2 a b c x (-b * x / c) ≠ OperatorEquiv.q2 a b c x 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.schur_shift_differs_from_projection._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `OperatorEquiv.schur_shift_differs_from_projection._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `OperatorEquiv.schur_shift_differs_from_projection._simp_1_4`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `OperatorEquiv.schur_shift_differs_from_projection._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `OperatorEquiv.schur_shift_differs_from_projection._simp_1_6`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `OperatorEquiv.schur_shift_differs_from_projection._simp_1_7`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `OperatorEquiv.schur_shift_differs_from_projection._simp_1_8`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
