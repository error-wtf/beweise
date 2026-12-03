# Mathverify.Proof

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/Proof.lean)
- SHA-256: `798df8cbfbf4853e30e7a17a59bd5e2d578110509c966f09053a1e899797a27c`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: `Mathverify.SagnacFormal`
- Arbeitsstand: mtime `2026-10-11T04:02:50+00:00` (UTC; kein Schöpfungsdatum).
- Git-Zuordnung für dieselben Bytes: `3a4547750e1ff35553f09b3eac7a877ac92680fc`, Label `error-wtf`, Git-Autorzeit `2026-10-11T12:18:25+02:00`.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Proof.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Proof.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/methodik__math-verify__Mathverify__Proof.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `folge_identitaet`

```lean
∀ (n : ℕ), (n + 1) ^ 2 = n ^ 2 + 2 * n + 1
```

Transitive Axiome: `propext`.

### `quadriert`

```lean
∀ (a b : ℝ), (a + b) * (a + b) = a * a + 2 * a * b + b * b
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `sagnac_area_circle`

```lean
∀ {π : ℝ} (c R Ω : ℝ),
  0 < c →
    0 < R → 0 < Ω → Ω * R < c → SagnacFormal.deltaT (2 * π * R) c (Ω * R) = 4 * (π * R ^ 2) * Ω / (c ^ 2 - (Ω * R) ^ 2)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `wp_klein`

```lean
2 ^ 10 = 1024
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
