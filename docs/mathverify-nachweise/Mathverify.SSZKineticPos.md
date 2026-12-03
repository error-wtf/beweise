# Mathverify.SSZKineticPos

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/SSZKineticPos.lean)
- SHA-256: `c36c6eca0ccb30a952df682c338017a4bb4d29dc9c6fdd004bc028994e1ee95f`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-10-11T08:49:12+00:00` (UTC; kein Schöpfungsdatum).
- Git-Zuordnung für dieselben Bytes: `3a4547750e1ff35553f09b3eac7a877ac92680fc`, Label `error-wtf`, Git-Autorzeit `2026-10-11T12:18:25+02:00`.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SSZKineticPos.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SSZKineticPos.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__SSZKineticPos.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `SSZKineticPos.det_of_row_dominance`

```lean
∀ (a b c : ℝ), 0 < a → 0 < c → |b| < a ∧ |b| < c → b * b < a * c
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SSZKineticPos.quadForm_2x2_pos`

```lean
∀ (a b c u v : ℝ), 0 < a → b * b < a * c → u ≠ 0 ∨ v ≠ 0 → 0 < a * u * u + 2 * b * u * v + c * v * v
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
