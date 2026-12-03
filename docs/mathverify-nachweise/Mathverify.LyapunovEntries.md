# Mathverify.LyapunovEntries

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/LyapunovEntries.lean)
- SHA-256: `ea9373918c1a26d896ffe4cad3abc83c4c1d1256499d28cd997de4c42d4f5497`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T14:22:49+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.LyapunovEntries.build.log), Warnungen: 1.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.LyapunovEntries.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__LyapunovEntries.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `H11_entry`

```lean
∀ (q φ' β q' J11 dJ11 A11 : ℝ),
  J11 = -q → dJ11 = -q' → q' = 2 * (φ' - β) * q → A11 = -φ' → dJ11 + A11 * J11 + J11 * A11 = 2 * β * q
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `H22_cross`

```lean
∀ (q P α : ℂ), Complex.I * α * (q / P) + q / P * -(Complex.I * α) = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `H22_entry`

```lean
∀ (q φ' β P Φ3 q' J22 dJ22 : ℝ),
  J22 = q / P →
    dJ22 = q' / P - q * Φ3 / P ^ 2 → q' = 2 * (φ' - β) * q → dJ22 = q * (2 * φ' * P - 2 * β * P - Φ3) / P ^ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `H22_entry._simp_1_1`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `H22_entry._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `H22_entry._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `H22_entry._simp_1_4`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `H22_entry._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `H22_entry._simp_1_6`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `H22_entry._simp_1_7`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
