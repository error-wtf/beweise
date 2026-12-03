# Mathverify.SchurMinusFull

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/SchurMinusFull.lean)
- SHA-256: `692074b482f0e4ba5044f7bc5ea9508bd71062aeb9b5f40d27ca730620208733`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T22:40:20+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SchurMinusFull.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SchurMinusFull.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__SchurMinusFull.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `schur_cross_mul`

```lean
∀ (q kk : ℝ), ↑q * Complex.I * ↑kk * (-↑q * Complex.I * ↑kk) = ↑q * ↑q * ↑kk * ↑kk
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `schur_hminus_g_form`

```lean
∀ (p p₂ r β kk kk' : ℝ),
  0 < β →
    p₂ ≠ 0 →
      2 * β * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk') / p₂) - kk * kk =
        2 * β * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk' - p₂ * kk * kk / (2 * β)) / p₂)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `schur_hminus_g_form._simp_1_1`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `schur_hminus_g_form._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `schur_hminus_g_form._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `schur_hminus_g_form._simp_1_4`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `schur_hminus_g_form._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `schur_hminus_g_form._simp_1_6`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `schur_hminus_g_form._simp_1_7`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.

### `schur_phantom_gap`

```lean
∀ (x β kk : ℝ), (1 + kk) * (x - 2 * β) - (1 + kk) * (x - 4 * β) = 2 * β * (1 + kk)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
