# A11-DIRECT – ZetaPoleFactor

**Lean-Modul:** [`ZetaPoleFactor.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ZetaPoleFactor.lean)  
**Namensraum:** `RH.A11.Zeta`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Globale Anbindung von `A11-DIRECT` an Mathlibs `riemannZeta` und das exakte
Prädikat `RiemannHypothesis`:

- `zetaJ s := if s = 0 then 1 else s * riemannZeta (1 + s)` mit `zetaJ_zero : zetaJ 0 = 1`.
- `zetaJ_differentiable`: `zetaJ` ist auf ganz `ℂ` komplex differenzierbar (ganze Funktion,
  hebbar bei `s = 0` über `riemannZeta_residue_one`).
- `zetaJ_ne_zero_of_re_nonneg`: `zetaJ s ≠ 0` für alle `s : ℂ` mit `0 ≤ s.re`.
- `zetaJ_eq_zero_of_zeta_zero`: Für jede Nullstelle `ρ ≠ 1` von `riemannZeta` gilt `zetaJ (ρ - 1) = 0`.
- `nontrivial_zero_mem_open_strip`: Jede nichttriviale Nullstelle von `riemannZeta` liegt in
  `0 < Re(ρ) < 1` (über `riemannZeta_one_sub`).
- `riemannHypothesis_of_elem_product_identity`: Existiert für jedes `ε ∈ (0, 1/2)` auf
  `Re(s) > -1/2 + ε` die holomorphe Produktidentität
  `zetaJ s * (F s - C / (s - (-1/2 + ε))) = (s - zetaJ s) * elemMellinClosed s`,
  so folgt Mathlibs `RiemannHypothesis` unmittelbar.

## Ehrlicher Status

Dies ist eine **bedingte Reduktion** von `RiemannHypothesis` auf die holomorphe
Produktidentität (d. h. auf den weiterhin **offenen** unbedingten arithmetischen Producer
`T_*(X) ≥ -C_ε X^{-1/2+ε}`). Ein unbedingter Beweis von `RiemannHypothesis` liegt
hiermit ausdrücklich **nicht** vor.
