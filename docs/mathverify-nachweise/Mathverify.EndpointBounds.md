# Mathverify.EndpointBounds

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/EndpointBounds.lean)
- SHA-256: `132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T17:04:19+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.EndpointBounds.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.EndpointBounds.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__EndpointBounds.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `endpoint_C_positive`

```lean
∀ (m β α p₀ : ℝ), m > β → β > 0 → p₀ > 0 → 0 < 1 / (m - β) ^ 2 + 1 / p₀ * (1 + m / (m - β) + |α| / (m - β)) ^ 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `exp_bound_small`

```lean
∀ {M C R β ε : ℝ}, 0 < C → 0 < β → 0 < ε → Real.log (C / ε) / (2 * β) ≤ R → |M| ≤ C * Real.exp (-(2 * β * R)) → |M| ≤ ε
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
