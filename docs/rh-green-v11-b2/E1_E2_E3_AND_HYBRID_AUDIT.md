# Quellenaudit: E1–E3 & Hybrid-Anschluss im gepinnten Referenzstand `grh-lean@72fead1`

**Referenz-Commit (read-only verifiziert):** `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Toolchain-Abweichung:** Referenz nutzt `leanprover/lean4:v4.35.0`, lokales `_base` nutzt `leanprover/lean4:v4.35.0-rc4`.  
**`.olean`-Kompatibilität wird ausdrücklich nicht angenommen.** Der Referenzstand ist lokal **nicht** kompiliert (Oleans fehlen; voller Build dauert Stunden).

---

## 1. Wichtige Korrektur am zitierten Hybrid-Theoremtyp

Im übermittelten Auftrag wurde `New.eventually_primeRemainder_le_rpow` (`New.Reduction.OneSidedBound`) genannt.  
Im **tatsächlich gepinnten Commit `72fead1`** existiert weder dieser Modulpfad noch dieser Theoremname. Die reale Signatur lautet:

- **Datei:** `src/New/Main.lean:149-150`
- **Theorem:** `eventually_primeError_le_rpow`
  ```lean
  lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
      ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)
  ```
- **Parameter-Struktur:** `src/New/Data/Different.lean:23-28`
  ```lean
  structure Parameters where
    (N₀ d : ℕ)
    dvd_N₀ : 18480 ∣ N₀
    d_prime : d.Prime
    d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1
  ```
- **Spezialisierung `N₀ = 18480`, `d ≡ 9239 [MOD 18480]`:**  
  Mathematisch gültig, da `18480 ∣ 18480` und `d ≡ 9239 [MOD 18480] ⇔ 18480 ∣ 2(d+1) ∧ ¬18480 ∣ d+1`.  
  *(Der im Auftrag skizzierte Adapter mit `New.Reduction.OneSidedBound` und `New.eventually_primeRemainder_le_rpow` würde gegen `72fead1` **nicht** kompilieren; zudem verlangt `eventually_primeError_le_rpow` das Strukturobjekt `Parameters` sowie `ε < 1/100` mit Exponent `8ε - 1/2` statt `-1/2 + ε`.)*
- **Anti-Zirkularität:** `eventually_primeError_le_rpow` enthält **keine** RH-Hypothese im Typ und schließt in `src/New/Main.lean:174-190` via `entireL_ne_zero_of_primeError_le` (`src/New/Endgame/OneSidedCriterion.lean:28`) auf `New.grh`.
- **Kompilierstatus des Adapters:** **nicht kompiliert** (wegen fehlender `v4.35.0`-Oleans; getrennt vom eigenständigen Pfad zu halten).

---

## 2. Exakte E1–E3-Abhängigkeitskette (Herkunft des Inert-Prime-Gewinns)

| Eingang | Exakter Fundort in `72fead1` | Mechanismus |
| --- | --- | --- |
| **E1** Kettenfaktorisierung | `src/New/Rows/RowVolume.lean:37` (`Data.volume_iota_eq_prod_liftVolume`) → `src/New/Endgame/LongForms.lean:19-32` (`Data.heightLe_volume_ratio_sq`) | Zerlegt das Kettenvolumen `𝔷(ϑ) = ‖c(ϑ)‖^D ∏_{j=1}^m λ_j(ϑ)` (über Rallis-Innenprodukt / `normDet_sq_eq_pow_mul_det`). |
| **E2** Reguläre Twist-Familie | `src/New/Selmer/FitTwistsExist.lean:24` (`exists_isFitFamily`) | Liefert `θ` mit `D.IsFitFamily θ` via `exists_mFoldTwist_selmerLengthLe`, `denominatorLe_rowBudget` und Selmer-/Ribet-Rangschranken; summiert Budgets über alle Primzahlen `ℓ`. |
| **E3** Ein-Lift-Volumenhöhe | `src/New/Rows/LiftVolumeHeight.lean:103-127` (`heightLe_liftVolume_ratio`) | Zerlegt `λ_j(1)/λ_j(θ(ι)^j)` in (a) `compressedGramOp` (Vergleichsformen + `DenominatorLe`, archimedisch & `ℓ`-adisch) und (b) **`heightLe_inv_heckeValueProd_div`** (`src/New/Rows/HeckeValueHeight.lean:223-237`). |
| **Inert-Prime-Gewinn** (`-D.dirCost`) | `src/New/Rows/HeckeValueHeight.lean:154-216` (`heightLe_inv_ratio`, Z. 170 & 188–190) | Erzwingt den Faktor `ℓ ^ (-D.forcedPart ℓ)` über Testformen `AuxPair.IsTestForm` (`exists_test_form_inner_kernelForm`, Z. 87) und `rank_one_bound`. |
| **Träger des Gewinns** | `src/New/Curve/LiveSum.lean:19-28` (`localAsk`, `forcedPart`) & `src/New/Data/AdmissibleData.lean:138-151` (`primeSum`, `dirCost`) | `localAsk` enthält den Faktor `(1 - chiK P.d p) / 2` über `e ≥ 1` mit `Odd e ∨ p = P.d` — exakt auf **inerten und verzweigten** Primzahlen getragen. |
| **Arithmetische Quelle** | `src/New/Curve/FormalParameter.lean:27` (`CMLattice.jet_theta_prod_integral`) & `src/New/Curve/KatzDivisibility.lean:15` (`CMLattice.katz_divisibility_limit`) | Erzwingt `p`-adische Teilbarkeit von Jets invarianter Ableitungen auf der **CM-formalen Gruppe** bei nicht-zerfallenden Primzahlen (Katz-Teilbarkeit / supersinguläre Reduktion). |
| **Endschritt Satz C** | `src/New/Endgame/LongForms.lean:63` (`Data.integral_forms_long`) | Kombiniert `heightLe_volume_rows` (Z. 39) und `heightLe_volume_ratio_sq` (Z. 19) mit `HeightLe.nonneg`. |

## 3. Kontrast zur B2-Graph-Lift-Klasse

- In **B2** (`QuadraticPrimeChannels.lean`) entsteht die Bewertung ausschließlich aus der primitiven quadratischen Norm `b^2 + d a^2`, die wegen `(-d/p) = (p/d)` exakt an den **zerfallenden** Primzahlen (`(p/d) = 1`) beliebig hoch wird und an den **inerten** Primzahlen (`(p/d) = -1`) identisch `0` bleibt.
- In **`grh-lean@72fead1`** stammt der **inert-prime Gewinn** (`forcedPart` / `dirCost`) gerade **nicht** aus Normen `b^2 + d a^2` rationaler Punkte, sondern aus der `p`-adischen Teilbarkeit von **CM-Theta-/Formalgruppen-Jets** (`KatzDivisibility`, `FormalParameter`), übertragen auf **Rank-1-Hecke-`L`-Wert-Verhältnisse** (`HeckeValueHeight`) über **Testformen** und **Selmer-Twists** (`FitTwistsExist`).

Damit ist eindeutig präzisiert, welche Struktur ein eigener Beweis von **E3** tatsächlich reproduzieren muss.
