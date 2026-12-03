# Mathverify.P0NoGo

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/P0NoGo.lean)
- SHA-256: `fa2b1cfd94d1070f5b1ab4f19c324e5dee64d35516367ef07eeae066ffc61751`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T13:47:24+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.P0NoGo.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.P0NoGo.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__P0NoGo.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `no_go_core`

```lean
∀ {q f : ℝ → ℝ},
  Continuous q →
    (∀ (x : ℝ), 0 ≤ q x) →
      Continuous f →
        (∀ᵐ (x : ℝ), f x ≠ 0) →
          MeasureTheory.Integrable (fun x => q x * f x ^ 2) MeasureTheory.volume → ∫ (x : ℝ), q x * f x ^ 2 = 0 → q = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `no_go_core._simp_1_1`

```lean
∀ {α : Type u} {β : Type v} {f : α → β} {s : Set β} {a : α}, (a ∈ f ⁻¹' s) = (f a ∈ s)
```

Transitive Axiome: `propext`.

### `no_go_core._simp_1_2`

```lean
∀ {α : Type u_1} [inst : Preorder α] {b x : α}, (x ∈ Set.Ioi b) = (b < x)
```

Transitive Axiome: `propext`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
