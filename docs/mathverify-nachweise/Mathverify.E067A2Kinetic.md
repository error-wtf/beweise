# Mathverify.E067A2Kinetic

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/E067A2Kinetic.lean)
- SHA-256: `1f40195756999a7ffcb3548bcc98462e7fa3e677c29fc3697e13b16e3737177c`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-23T01:00:20+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067A2Kinetic.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067A2Kinetic.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/ssz__Mathverify__E067A2Kinetic.md) der bytegleichen thematischen Kopie.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `ZFactor._proof_1`

```lean
(2 + 1).AtLeastTwo
```

Transitive Axiome: `propext`.

### `ZFactor._proof_2`

```lean
(1 + 1).AtLeastTwo
```

Transitive Axiome: `propext`.

### `Z_at_10024`

```lean
ZFactor (10024 / 10000) = 1 / (10024 / 10000) + 3 / (2 * (10024 / 10000) ^ 2)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Z_pos_at_domain`

```lean
0 < ZFactor (10024 / 10000)
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `Z_pos_of_pos`

```lean
∀ (F : ℝ), 0 < F → 0 < ZFactor F
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
