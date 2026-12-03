# Mathverify.SagnacFormal

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/SagnacFormal.lean)
- SHA-256: `d3037c3d86f18356d7a7fc8091555fc27857d66e7324c942f29a349ddc40f980`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-10-11T03:45:52+00:00` (UTC; kein Schöpfungsdatum).
- Git-Zuordnung für dieselben Bytes: `3a4547750e1ff35553f09b3eac7a877ac92680fc`, Label `error-wtf`, Git-Autorzeit `2026-10-11T12:18:25+02:00`.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SagnacFormal.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SagnacFormal.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__SagnacFormal.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `SagnacFormal.deltaT.eq_1`

```lean
∀ (L c v : ℝ), SagnacFormal.deltaT L c v = L / (c - v) - L / (c + v)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SagnacFormal.deltaT_at_rest`

```lean
∀ (L c : ℝ), SagnacFormal.deltaT L c 0 = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SagnacFormal.deltaT_neg`

```lean
∀ (L c v : ℝ), 0 < L → 0 < c → v < 0 → -c < v → SagnacFormal.deltaT L c v < 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SagnacFormal.deltaT_pos`

```lean
∀ (L c v : ℝ), 0 < L → 0 < c → 0 < v → v < c → 0 < SagnacFormal.deltaT L c v
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SagnacFormal.deltaT_pos._simp_1_1`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False
```

Transitive Axiome: `propext`.

### `SagnacFormal.deltaT_pos._simp_1_2`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False
```

Transitive Axiome: `propext`.

### `SagnacFormal.deltaT_pos._simp_1_3`

```lean
∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False
```

Transitive Axiome: `propext`.

### `SagnacFormal.deltaT_pos._simp_1_4`

```lean
∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False
```

Transitive Axiome: `propext`.

### `SagnacFormal.deltaT_pos._simp_1_5`

```lean
∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`.

### `SagnacFormal.deltaT_pos._simp_1_6`

```lean
∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SagnacFormal.deltaT_pos._simp_1_7`

```lean
∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False
```

Transitive Axiome: `propext`.

### `SagnacFormal.deltaT_reverse`

```lean
∀ (L c v : ℝ), SagnacFormal.deltaT L c (-v) = -SagnacFormal.deltaT L c v
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
