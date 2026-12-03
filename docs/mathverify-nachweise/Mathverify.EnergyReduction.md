# Mathverify.EnergyReduction

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/EnergyReduction.lean)
- SHA-256: `eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T14:07:51+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.EnergyReduction.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.EnergyReduction.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__EnergyReduction.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `energy_reduction`

```lean
∀ {A P dAP H E h' φ' : ℝ}, A * P = H → dAP = E * h' + 2 * φ' * H → dAP - 2 * A * P * φ' = E * h'
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `weighted_split`

```lean
∀ {SΦ w' w : ℝ}, 0 ≤ SΦ → SΦ * w' ^ 2 + 2 * w ^ 2 = 0 → SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
