# Mathverify.Sylvester3x3

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/Sylvester3x3.lean)
- SHA-256: `43934630b7660d109fa9b760c78a1efda372f2b49217b225415cdf49c7a08b03`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: `Mathverify.SSZKineticPos`
- Arbeitsstand: mtime `2026-10-11T10:11:05+00:00` (UTC; kein Schöpfungsdatum).
- Git-Zuordnung für dieselben Bytes: `3a4547750e1ff35553f09b3eac7a877ac92680fc`, Label `error-wtf`, Git-Autorzeit `2026-10-11T12:18:25+02:00`.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Sylvester3x3.build.log), Warnungen: 1.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Sylvester3x3.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__Sylvester3x3.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `Sylvester3x3.det3.eq_1`

```lean
∀ (a b c d e f : ℝ), Sylvester3x3.det3 a b c d e f = a * (c * f - e * e) - b * (b * f - e * d) + d * (b * e - c * d)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Sylvester3x3.det3_block`

```lean
∀ (a b c f : ℝ), Sylvester3x3.det3 a b c 0 0 f = (a * c - b * b) * f
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Sylvester3x3.q3._proof_1`

```lean
(1 + 1).AtLeastTwo
```

Transitive Axiome: `propext`.

### `Sylvester3x3.q3.eq_1`

```lean
∀ (a b c d e f x y z : ℝ),
  Sylvester3x3.q3 a b c d e f x y z = a * x * x + 2 * b * x * y + c * y * y + 2 * d * x * z + 2 * e * y * z + f * z * z
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Sylvester3x3.q3_decomp`

```lean
∀ (a b c d e f x y z : ℝ),
  a ≠ 0 →
    a * c - b * b ≠ 0 →
      Sylvester3x3.q3 a b c d e f x y z =
        a * (x + (b * y + d * z) / a) ^ 2 + (a * c - b * b) / a * (y + (a * e - b * d) / (a * c - b * b) * z) ^ 2 +
          Sylvester3x3.det3 a b c d e f / (a * c - b * b) * z ^ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Sylvester3x3.q3_decomp._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `Sylvester3x3.q3_decomp._simp_1_4`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `Sylvester3x3.q3_decomp._simp_1_5`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `Sylvester3x3.q3_decomp._simp_1_6`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `Sylvester3x3.q3_decomp._simp_1_7`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `Sylvester3x3.q3_decomp._simp_1_8`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Sylvester3x3.q3_decomp._simp_1_9`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.

### `Sylvester3x3.sylvester_3x3`

```lean
∀ (a b c d e f x y z : ℝ),
  0 < a →
    0 < a * c - b * b →
      0 < Sylvester3x3.det3 a b c d e f → x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < Sylvester3x3.q3 a b c d e f x y z
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Sylvester3x3.sylvester_3x3_block`

```lean
∀ (a b c f x y z : ℝ), 0 < a → 0 < a * c - b * b → 0 < f → x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < Sylvester3x3.q3 a b c 0 0 f x y z
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
