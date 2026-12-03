# Mathverify.LyapunovEntriesHminus

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/LyapunovEntriesHminus.lean)
- SHA-256: `1e522e9087730e3661740a7c271f56e9d4aa68b51a2d3a62853a020b15639472`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T14:32:46+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.LyapunovEntriesHminus.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.LyapunovEntriesHminus.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/riemann__math-verify__Mathverify__LyapunovEntriesHminus.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `Hm22_entry`

```lean
∀ (q φ' β P Φ3 T kk kk' q' dJ22 : ℝ),
  T = 2 * φ' - Φ3 / P →
    dJ22 = q' * (1 + kk) / P + q * kk' / P - q * (1 + kk) * Φ3 / P ^ 2 →
      q' = 2 * (φ' - β) * q → dJ22 = q * ((T - 2 * β) * (1 + kk) + kk') / P
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `schur_structure`

```lean
∀ (q kk0 : ℂ), Complex.I * q * kk0 * -(Complex.I * q * kk0) = q * kk0 * (q * kk0)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
