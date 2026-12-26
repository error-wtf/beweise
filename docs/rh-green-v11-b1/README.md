# Revision 11 — B1: Arithmetic Height and Tensor Lattice Core

Standalone rational specialization of the signed family height calculus, rational product formula,
Kronecker-chain tensor volume, rational twisted-lattice determinant inequality, and anti-circularity
control against artificial scalar-scaling gains.

**Scope & Status:** Elementares, vollständig in Lean 4 (`v4.35.0-rc4`, nur Mathlib, `-DwarningAsError=true`)
formalisiertes Fundament. **Kein** RH-Beweis, **kein** Beweis der Höhenschranke
`b_volume ≤ D(b + E - h)` für eine eigene Lift-Konstruktion, und **kein** Ersatz für die
vollständige algebraische `TwistedLattice`-Struktur in `lsernau/grh-lean@72fead1`.

## Module (5 Lean-Dateien, 89 öffentliche Theoreme, 197 geprüfte `GreenV11`-Konstanten)

| Modul | Öff. Theoreme | Inhalt |
| --- | ---: | --- |
| `RationalProductFormula.lean` | 32 | `padicAbsRat`, Produktformel (`log \|q\| + ∑_p log \|q\|_p = 0`), lokaler Ring `IsPIntegral` (`ℤ_{(p)}`), `padicValRat_det_nonneg_of_isPIntegral` |
| `RationalFamilyHeight.lean` | 19 | Vorzeichenbehaftetes `HeightLe` (keine nichtnegative Weil-Höhe!), Multiplikativität/Potenzen/Produkte, `familyHeight`, `optMultiplier`, exakte Äquivalenz `heightLe_iff_familyHeight_le`, Negativbeispiel `y_2=8, y_3=9 → -log 72, H_*=1/72` |
| `ArithmeticTensorVolume.lean` | 14 | `gramMat`, `volumeZ`, Positivdefinitheit/Positivität bei Injektivität, Basiswechsel & basisunabhängiges Volumenverhältnis, Kronecker-Kettenfaktorisierung `volumeZ_chainKron` und Bewertungsaddition |
| `RationalTwistedLattice.lean` | 12 | `blockScale`, `blockLift`, `local_gram_valuation_ge`, `log_det_gram_lower_bound`, Schur-Komplement `det_gram_le_sub_mul_norm_sq`, `log_det_gram_upper_bound`, `covolume_add_index_nonneg` (`0 ≤ c + 2δ + n'(b_short + b_denom) + b_volume`), `volume_height_le_iff_valuation_sum_ge`, bedingtes `lower_bound_from_volume_height` (`h_volume` explizit Hypothese!) |
| `ScalarGainCancellation.lean` | 12 | Gegenbeispiel `Θ₁ = I_D, Θ_{p₀} = p₀^{-k} I_D`: exakte Neutralisierung `2δ + b_volume = 0` für `C_{p₀} = p₀^k I_D`, `0 ≤ 2δ + b_volume` für jedes zulässige `C`, und allgemeine Invarianz `general_scalar_rescaling_invariant` |

Gesamt: **89** öffentliche Theoreme (zzgl. 3 privater Hilfstheoreme: `mulSupport_optMultiplier_subset`, `det_gram_reindex_eq`, `det_gram_snoc_le`).
Transitive Axiome aller 197 `GreenV11`-Konstanten (inkl. privater Theoreme und Definitionen): ausschließlich
`[propext, Classical.choice, Quot.sound]`.
Abhängigkeiten: ausschließlich Mathlib (`DEP_BAD=0` gegen `GreenV5..V10`, `RH`, `New`, `RiemannHypothesis`).

## Verifikation

```bash
bash docs/rh-green-v11-b1/verify.sh
```

Standardmodus (ohne `--update-hashes`):
1. Kompiliert alle 5 Module mit `-DwarningAsError=true`.
2. Führt `CheckB1.lean` aus (89× `#check`/`#print axioms` + `Lean.collectAxioms` und `DEPS`-Prüfung über alle `GreenV11`-Konstanten).
3. Führt `leanchecker` auf allen 5 Modulen aus (**Replay-only**, `nanoda` ist lokal nicht installiert).
4. Führt `verify_b1.py` mit harten Exakt-/Numerik-Gates (`Fraction` + `50` dps `mpmath`) in eine temporäre Datei aus und prüft den SHA-256-Hash **vor** Übernahme gegen `INPUTS.sha256` sowie Byte-Identität mit `certificate_b1.json`.
5. Prüft statisch auf `sorry`/`axiom`/`admit`/`native_decide`/`unsafe`/`partial`/`opaque`/`implemented_by`/`extern`/`maxHeartbeats` sowie private Pfade.
6. Verifiziert `sha256sum -c INPUTS.sha256`.

Zertifikat (`certificate_b1.json`, `schemaVersion: 1`):
- SHA-256: `ace30ce233a62ee42d7bd317b501bfc1602188650b837c52efb58a2d3326687b`
- `productFormulaMaxErr`: `5.34553e-51`
- `negativeHeightWitness`: `y_2=8, y_3=9`, `familyHeight = -4.276666119016055311042187`, `optMultiplier = 1/72`
- `kroneckerChainCheck`: `Z123 = 30739029171872467747772601` (`exactMatch: true`), `basisIndependenceRatio = 1/5`
- `twistedLatticeExample` (`D=3, n=2, n'=1`): `2`- und `3`-Ganzheit geprüft, `covolumeAddIndexSlack = 3.2958368660043290742`
- `scalarGainCancellation` (`D=4, p0=5, k=3`): `twoDeltaPlusBVolume = 0.0`, `generalRescalingInvariantVal = 2`

## Offene Probleme & Provenienz

- **Externe Referenz (`grh-lean@72fead1`):** `b_volume ≤ D(b + E - h)` ist im externen Referenzbeweis über E1 (Ketten-Faktorisierung), E2 (`FitTwistsExist`) und E3 (`LiftVolumeHeight`) bewiesen (nicht lokal gebaut; Provenienz getrennt vom eigenständigen Pfad).
- **Eigenständiger Weg (OFFEN):**
  - **E1:** Ketten-Faktorisierung eines eigenen injektiven PTATG-/arithmetischen Liftoperators.
  - **E2:** Existenz regulärer, arithmetisch zulässiger Twist-Familien mit kleinen Verhältnissen.
  - **E3:** Quantitative Ein-Lift-Volumenhöhenschranke `b_volume ≤ D(b + E - h)` bzw. äquivalent `∑_p ν_p(Z(Θ₁)/Z(Θ_p)) log p ≥ D(h - b - E)` gemeinsam mit Norm-, Rang-, Ganzheits- und Indexschranken für dieselbe Konstruktion.
  - **RH:** Ein unbedingter eigenständiger Beweis von `RiemannHypothesis` (`casu_casu_riemann_hypothesis`) ist weiterhin **streng offen**.
- Hinweis zur Zählung früherer Revisionen: `V6–V9` umfassen `144 + 85 + 182 + 78 = 489` öffentliche Theoreme. Eine Gesamtzahl einschließlich `V5` wird nicht behauptet, solange `V5` nicht vollständig inventarisiert ist.
