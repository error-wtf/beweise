# Mathverify.HminusFull

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/HminusFull.lean)
- SHA-256: `94a176217a8ab4e889d00960bc136623b4fa6abb192fda22e95cd2cca218ca5d`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T22:21:01+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.HminusFull.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.HminusFull.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__HminusFull.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `Hminus_full`

```lean
∀ (p p₂ r q β η kk kk' : ℝ),
  p₂ ≠ 0 →
    !![-↑(2 * (p - β) * q), 0;
            0, ↑(2 * (p - β) * q) * ↑(1 + kk) / ↑p₂ - ↑q * ↑r * ↑(1 + kk) / ↑p₂ ^ 2 + ↑q * ↑kk' / ↑p₂] +
          !![-↑p, Complex.I; -Complex.I * ↑p₂, Complex.I * (↑η + Complex.I * ↑β)].conjTranspose *
            !![-↑q, 0; 0, ↑q * ↑(1 + kk) / ↑p₂] +
        !![-↑q, 0; 0, ↑q * ↑(1 + kk) / ↑p₂] * !![-↑p, Complex.I; -Complex.I * ↑p₂, Complex.I * (↑η + Complex.I * ↑β)] =
      !![↑(2 * β * q), ↑q * Complex.I * ↑kk;
        -↑q * Complex.I * ↑kk, ↑q * ((↑(1 + kk) * ((2 * ↑p * ↑p₂ - ↑r) / ↑p₂ - 4 * ↑β) + ↑kk') / ↑p₂)]
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Hminus_full._simp_1_1`

```lean
∀ {z : ℝ}, (↑z = 0) = (z = 0)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Hminus_full._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `Hminus_full._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `Hminus_full._simp_1_4`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `Hminus_full._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `Hminus_full._simp_1_6`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `Hminus_full._simp_1_7`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Hminus_full._simp_1_8`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.

### `conj_I_alpha_subtracts_two_beta`

```lean
∀ (η β : ℝ), (starRingEnd ℂ) (Complex.I * (↑η + Complex.I * ↑β)) = -(Complex.I * (↑η + Complex.I * ↑β)) - 2 * ↑β
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
