# ArchiveVariant.SszItem9Unterbestimmung

- [Exakter Lean-Quelltext](../../projekte/mathverify/archiv/abweichend/Mathverify/SszItem9Unterbestimmung.lean)
- SHA-256: `d0b3c36112375cd2d2937d528c305fab25e3c1564bee9c8e0a7255f986a1004d`.
- Status: `BUILT_AND_AUDITED` — Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.
- Lokale Importe: keine.
- Original: `Mathverify_new.zip` / `Mathverify/SszItem9Unterbestimmung.lean`; ZIP-Zeit `2026-11-22 16:09:32` ohne Zeitzone, kein Schöpfungsdatum.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/ArchiveVariant.SszItem9Unterbestimmung.build.log), Warnungen: 0.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/ArchiveVariant.SszItem9Unterbestimmung.audit.log).

## Rolle des Moduls

Die ältere Fassung aus `Mathverify_new.zip` behandelt Entkopplung, Gegenbeispiel und verschiedene β-Endpunkte. Der später hinzugekommene p=3-ODE-Abschnitt steht nicht in dieser Fassung. Ein grüner Lauf hier zertifiziert deshalb den aktuellen Abschnitt nicht.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `SszItem9.betaOf._proof_1`

```lean
(4 + 1).AtLeastTwo
```

Transitive Axiome: `propext`.

### `SszItem9.betaOf._proof_2`

```lean
(1 + 1).AtLeastTwo
```

Transitive Axiome: `propext`.

### `SszItem9.betaOf.eq_1`

```lean
∀ (p : ℝ), SszItem9.betaOf p = 5 / 2 - p / 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszItem9.beta_p0_eq_5_half`

```lean
SszItem9.betaOf 0 = 5 / 2
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszItem9.beta_p3_eq_1`

```lean
SszItem9.betaOf 3 = 1
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszItem9.counterexample_nonzero`

```lean
∀ (a : ℝ), a ≠ 0 → deriv (fun x => 1 + 2 * a * x) 0 ≠ 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszItem9.decoupling_slope`

```lean
∀ (b : ℝ), deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszItem9.deriv_A2_quadratic_at_zero`

```lean
∀ (b : ℝ), deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszItem9.deriv_linear_coupling_at_zero`

```lean
∀ (a : ℝ), deriv (fun x => 1 + 2 * a * x) 0 = 2 * a
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.

### `SszItem9.endpoints_differ`

```lean
SszItem9.betaOf 0 ≠ SszItem9.betaOf 3
```

Transitive Axiome: `propext`, `Classical.choice`, `Quot.sound`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
