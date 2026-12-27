# Hybrid-Adapter `HybridAdapter18480.lean` (`grh-compact@72fead1`, Lean `v4.35.0`)

**Provenienzhinweis:** Dies ist der strikt getrennte **HYBRID-Pfad**. Er baut auf dem gepinnten externen Referenz-Commit `lsernau/grh-lean@72fead1` (`grh-compact/`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) auf — ohne Wiederverwendung lokaler `v4.35.0-rc4`-`.olean`-Dateien und ohne Veränderung des Referenz-Commits oder seiner Lockfiles. Er ist **kein** eigenständiger RH-Beweis.

## Build & Transitiv-Audit

- **Referenz-Vollbuild:** `lake build New.Main` unter `leanprover/lean4:v4.35.0` → **`Build completed successfully (9839 jobs). GRH_COMPACT_NEW_MAIN_BUILD_OK`** (Exit `0`).
- **Adapter-Build:** `lake env lean --tstack=400000 HybridAdapter18480.lean` → **`EXIT=0`**, keine Fehler, keine Warnungen, kein `sorry`.
- **Deklarationen (5):**
  - `HybridB4.parameters18480`: konkreter `Parameters`-Beweis für `Q = 18480`, `d` prim, `d ≡ 9239 [MOD 18480]`.
  - `HybridB4.primeError_eq_R_dQ`: exakte propositionale Gleichheit `primeError d 18480 x = R_dQ d 18480 x` (`x > 0`).
  - `HybridB4.eventually_R_dQ_le_rpow`: `∀ ε > 0, ∀ᶠ x in atTop, R_dQ d 18480 x ≤ x ^ (-1/2 + ε)` über `η = min (ε/16) (1/200)` aus `eventually_primeError_le_rpow`.
  - `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re`: `1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0` über `entireL_ne_zero_of_primeError_le` (Einheit `9239² ≡ 1 mod 18480`).
  - `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis`: über die Funktionalgleichung (`completedRiemannZeta_one_sub`).
- **Transitives Axiom- & Abhängigkeitsaudit (`hybrid_lean.txt`):**
  - `HybridB4.eventually_R_dQ_le_rpow`: `[propext, Classical.choice, Quot.sound]`.
  - `HybridB4.hybrid_riemannHypothesis`: `[propext, Classical.choice, Quot.sound]`.
  - `HYBRID_AUDIT`: **`visited=207729`**, **`extra=[]`**, **`forbiddenHits=[]`** (keine Abhängigkeit von `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis` oder `Challenge`), **`BAD=0`**.

## Abgrenzung

- `eventually_primeError_le_rpow` enthält den vollständigen externen arithmetischen Beweis (`star_inequality` in `New.Main`). Daher belegt `HybridB4.hybrid_riemannHypothesis` den **formalen Hybridanschluss**, ersetzt jedoch **nicht** den offenen eigenständigen Beweis über unsere eigene CM-Theta-/PTATG-Konstruktion.
- `leanchecker`-Replay auf `grh-compact` wurde in diesem Lauf nicht ausgeführt (`NOT RUN`); `MODEL_REVIEW = NOT_REVIEWED`.
