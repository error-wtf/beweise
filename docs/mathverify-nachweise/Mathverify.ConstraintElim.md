# Mathverify.ConstraintElim

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/ConstraintElim.lean)
- SHA-256: `0735abbe7b5b2ed16adc34935bb1619f384f8aca6580087d07501c56316da969`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: `Mathverify.Sylvester3x3`
- Arbeitsstand: mtime `2026-10-11T10:21:42+00:00` (UTC; kein Schöpfungsdatum).
- Git-Zuordnung für dieselben Bytes: `a534984d5760e8634169f5b1731db06a977d206d`, Label `error-wtf`, Git-Autorzeit `2026-10-11T12:23:05+02:00`.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.ConstraintElim.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.ConstraintElim.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__ConstraintElim.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `ConstraintElim.dphi_direction_positive`

```lean
∀ (a b c d e f : ℝ), 0 < c → 0 < Sylvester3x3.q3 a b c d e f 0 1 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `ConstraintElim.nonzero_dphi_diag_blocks_projection`

```lean
∀ (a b c d e f : ℝ), c ≠ 0 → ¬∀ (x y z : ℝ), Sylvester3x3.q3 a b c d e f x y z = Sylvester3x3.q3 a b c d e f x 0 z
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `ConstraintElim.projection_invariant_iff`

```lean
∀ (a b c d e f : ℝ),
  (∀ (x y z : ℝ), Sylvester3x3.q3 a b c d e f x y z = Sylvester3x3.q3 a b c d e f x 0 z) ↔ b = 0 ∧ c = 0 ∧ e = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
