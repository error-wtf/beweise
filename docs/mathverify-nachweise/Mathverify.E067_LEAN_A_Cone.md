# Mathverify.E067_LEAN_A_Cone

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/E067_LEAN_A_Cone.lean)
- SHA-256: `9f1c95614785090eb54ee33ae26b0723d40e53709a4056fcfe73de374c444631`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T04:00:45+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067_LEAN_A_Cone.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067_LEAN_A_Cone.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__E067_LEAN_A_Cone.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `E067LeanA.Z_positivity`

```lean
∀ (φ : ℝ), 2 - φ > 0 → 0 < 1 / (2 - φ) + 3 / (2 * (2 - φ) ^ 2)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `E067LeanA.det_smul_three`

```lean
∀ (K : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ), (c • K).det = c ^ 3 * K.det
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `E067LeanA.no_other_roots`

```lean
∀ (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ), K.det ≠ 0 → G = fh • K → ν ^ 2 ≠ fh → (ν ^ 2 • K - G).det ≠ 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `E067LeanA.symbol_under_identity`

```lean
∀ (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ), G = fh • K → (ν ^ 2 • K - G).det = (ν ^ 2 - fh) ^ 3 * K.det
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
