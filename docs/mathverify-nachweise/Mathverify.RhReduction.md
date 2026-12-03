# Mathverify.RhReduction

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/RhReduction.lean)
- SHA-256: `4e177fc123605486cc3c951d671ecaa0325d362d08410d7f392c0196a7af952d`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T13:28:58+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.RhReduction.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.RhReduction.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__RhReduction.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `CritOrTrivial._proof_1`

```lean
(1 + 1).AtLeastTwo
```

Transitive Axiome: `propext`.

### `prefactor_one_sub_ne_zero`

```lean
∀ {s : ℂ},
  s.re < 1 / 2 →
    s ≠ 0 →
      (∀ (n : ℕ), s ≠ -↑n) →
        2 * (2 * ↑Real.pi) ^ (-(1 - s)) * Complex.Gamma (1 - s) * Complex.cos (↑Real.pi * (1 - s) / 2) ≠ 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `prefactor_one_sub_ne_zero._proof_1_1`

```lean
∀ k < 0, ¬k ≤ -1 → False
```

Transitive Axiome: `propext`, `Quot.sound`.

### `prefactor_one_sub_ne_zero._proof_1_2`

```lean
∀ (k : ℤ), 0 < k → ¬0 ≤ k → False
```

Transitive Axiome: `propext`, `Quot.sound`.

### `prefactor_one_sub_ne_zero._proof_1_3`

```lean
∀ (k : ℤ), ↑k.toNat = k → ¬↑(2 * k.toNat) = 2 * k → False
```

Transitive Axiome: `propext`, `Quot.sound`.

### `rh_from_right_nonvanishing`

```lean
(∀ (s : ℂ), 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) → ∀ (s : ℂ), riemannZeta s = 0 → s ≠ 1 → CritOrTrivial s
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
