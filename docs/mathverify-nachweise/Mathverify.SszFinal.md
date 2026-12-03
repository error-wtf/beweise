# Mathverify.SszFinal

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/SszFinal.lean)
- SHA-256: `fc3b5b9c9c53395441762a3102357958f788b3fc254a529c1c4471630b21caec`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-08T09:33:18+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszFinal.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszFinal.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__SszFinal.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `SszFinal.cone_relation_iff`

```lean
∀ (A B D : ℝ), B ≠ 0 → (A / B = D * D ↔ A = D * D * B)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.cone_relation_iff._simp_1_1`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.cone_relation_iff._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.cone_relation_iff._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.cone_relation_iff._simp_1_4`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.cone_relation_iff._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.cone_relation_iff._simp_1_6`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.cone_relation_iff._simp_1_7`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.cos_two_no_real_solution`

```lean
∀ (k : ℝ), Real.cos k ≠ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.kappa_zeta_invariant`

```lean
∀ (kappa zeta a : ℝ), a ≠ 0 → kappa / a * (a * zeta) = kappa * zeta
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.kappa_zeta_invariant._simp_1_1`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.kappa_zeta_invariant._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.kappa_zeta_invariant._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.kappa_zeta_invariant._simp_1_4`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.kappa_zeta_invariant._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.kappa_zeta_invariant._simp_1_6`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.kappa_zeta_invariant._simp_1_7`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.laplace_symbol_forces_cos_two`

```lean
∀ (k : ℝ), 4 - 2 * Real.cos k = 0 → Real.cos k ≥ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.mass_gap_nonzero`

```lean
∀ (theta eps : ℝ), theta ≠ 0 → eps ≠ 0 → theta / eps ≠ 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.nonunitary_when_offdiagonal`

```lean
∀ (u a : ℝ), u ≠ 0 → a ≠ 0 → 2 * u * a ≠ 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.norm_condition`

```lean
∀ (e : ℝ), 1 / (1 + e * e) + e * e / (1 + e * e) = 1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.protocol_a_shortening`

```lean
∀ (f0 D dr c : ℝ), D ≠ 0 → c ≠ 0 → f0 * D * (dr / (c * D)) = f0 * dr / c
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.protocol_a_shortening._simp_1_1`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.protocol_a_shortening._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.protocol_a_shortening._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.protocol_a_shortening._simp_1_4`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.protocol_a_shortening._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.protocol_a_shortening._simp_1_6`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal.protocol_a_shortening._simp_1_7`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.

### `SszFinal.unitarity_condition_algebra`

```lean
∀ (u a : ℝ), u * u + a * a = 1 → u * u = 1 - a * a
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
