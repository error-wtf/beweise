# Mathverify.SszFinal2

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/SszFinal2.lean)
- SHA-256: `26336c4d93909015119e1e6e1dab2848460983ff5c1bd6a08fc4c0a6bc0e7dd5`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-08T13:22:22+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszFinal2.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszFinal2.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__SszFinal2.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `SszFinal2.F1_ne_F2_at_one`

```lean
1 + 1 / 10 ≠ 1 / (1 + 1 / 10)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal2.coin_norm_preserving`

```lean
∀ (c s p q : ℂ),
  c * star c + s * star s = 1 →
    c * star s + s * star c = 0 →
      (c * p + s * q) * (star c * star p + star s * star q) + (s * p + c * q) * (star s * star p + star c * star q) =
        p * star p + q * star q
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal2.generic_norm_double`

```lean
∀ (t : ℝ), t * t = 2 → t ≠ 0 → (1 / t + 1 / t) * (1 / t + 1 / t) = 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal2.scalar_two_neighbor_doubles_normsq`

```lean
∀ (u a : ℝ), u = 1 / √2 → a = 1 / √2 → (u + a) * (u + a) + (u + a) * (u + a) = 2 * (1 + 1)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal2.sqrt2_cell_doubles_normsq`

```lean
(1 / √2 + 1 / √2) * (1 / √2 + 1 / √2) = 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszFinal2.two_admissible_distinct_F`

```lean
∃ F₁ F₂, (∀ (ζ : ℝ), 0 ≤ ζ → F₁ ζ > 0 ∧ F₂ ζ > 0) ∧ F₁ 0 = 1 ∧ F₂ 0 = 1 ∧ F₁ 1 ≠ F₂ 1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
