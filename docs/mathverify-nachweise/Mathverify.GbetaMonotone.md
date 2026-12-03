# Mathverify.GbetaMonotone

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/GbetaMonotone.lean)
- SHA-256: `10a1fd1bd862b4d71fbb8d5a8fa4227d3e1733af8bdc72cd26372fcc8e16bdb7`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T14:37:42+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.GbetaMonotone.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.GbetaMonotone.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__GbetaMonotone.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `G_korr_identity`

```lean
∀ (T β P kk kk' : ℝ),
  (1 + kk) * (T - 2 * β) + kk' - P * kk ^ 2 / (2 * β) =
    (1 + kk) * (T - 4 * β) + kk' - P * kk ^ 2 / (2 * β) + 2 * β * (1 + kk)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `G_korr_positive`

```lean
∀ {T β P kk kk' : ℝ},
  0 < β →
    -1 < kk →
      0 < (1 + kk) * (T - 4 * β) + kk' - P * kk ^ 2 / (2 * β) → 0 < (1 + kk) * (T - 2 * β) + kk' - P * kk ^ 2 / (2 * β)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
