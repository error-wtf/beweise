# E067RH_Volterra — STATUS (23.11., ehrlich)
## GRÜN (FORMALLY_PROVED, kein sorry)
- subtraction_identity: u₋ − u₊ = e^(−iαx)·Ξ(α) — saubere Axiome
  [propext, Classical.choice, Quot.sound]
- (plus die 8 grünen Sätze der anderen Stränge: LEAN A 4, A2 2, B-Teile)

## OFFEN — exakt diagnostiziert
1. volterra_ode_minus / volterra_ode_plus (Z. 50/72): die hW-Zeile
   `rw [← Complex.exp_add (α * x * I) (-(α * x) * I)]` scheitert mit
   „Type mismatch" + „Application type mismatch: The argument" an den
   beiden Lemma-Argumenten — die elaborierte Coercion-Form von
   `-(α * x) * I` (↑(−(α·x))·I) matcht nicht die erwartete Form.
   DIAGNOSE-Notwendigkeit: vollständige elaborierte Fehlerform in einer
   Lean-Feedback-Session (#print der elaborierten hPhase/hI-Typen), dann
   show-Normalisierung ODER Alternative: hW über mul_inv_cancel₀ mit
   sauber getrennten Faktor-Definitionen (W = cexp(αxI) als
   Definition statt rw-Form).
2. Dasselbe Muster in E067_LEAN_B (P22 field_simp-Restziel Z. 40/41/44,
   luminal_instance nonsing_inv_mul-Reihenfolge Z. 53).

## REGEL-STATUS (Lino: „wenn wirklich perfekt")
KEIN perfect-Claim. FAIL CLOSED angewandt. V3 + LEAN A 4/4 sind echt;
der Rest ist offengelegt.
