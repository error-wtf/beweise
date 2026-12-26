# REVIEW — RH Revision 7

## Prüfstatus (interne Verifikation)

- **Toolchain:** `leanprover/lean4:v4.35.0-rc4` (`-DwarningAsError=true`)
- **Module:** 6 Lean-4-Module + `CheckV7.lean` (85 auditierte Theoreme, 0 `sorry`)
- **Axiome:** ausschließlich `[propext, Classical.choice, Quot.sound]`
- **Unabhängiger Replay:** `leanchecker` 6/6 Module; `nanoda` ist lokal nicht installiert.
- **Numerisches Zertifikat:** `check_v7.py` (50 Dezimalstellen via `mpmath` + `python-flint`/`arb`) → `certificate_v7.json`

## Inhaltliche Prüfhinweise & Grenzen

1. **Korrektur gegenüber Rohskizze (`TruncatedMoebiusDivisorSeam.lean`):** `cH_seam_eq_neg_moebius` setzt explizit `(hH : 1 ≤ H)` voraus, da für `H = 0, n = 1` gilt `c_0(1) = 0 ≠ -μ(1) = -1`.
2. **Exakte Potenzial-Randdarstellung (`TruncatedMoebiusDivisorSeam.lean`):** `integral_KHDeriv_div_sq` und `elemT_eq_potential_boundary_integral` formalisieren die `J_H`-Rand-Integral-Reduktion exakt per Induktion über `⌈y⌉₊ - ⌊x⌋₊` unter korrekter Behandlung aller halboffenen Intervalle.
3. **Konstante im Fubini-Majorant (`DirectThetaMoebiusInversion.lean`):** Für `d + n ≤ 2(dn)²` wird die Zerlegung `c/4` im Exponentialmajorant verwendet (`moebius_theta_term_le`).
4. **Zentriertes Restglied (`PeriodicBernoulliPrimitive.lean`):** Der zusätzliche Faktor `O(H/X)` gilt ausschließlich für den oszillierenden Anteil modulo dem expliziten Mittelwertterm `(∑_{d≤H} μ(d) d) / (12 (s+1) X^{s+1})`. Für `X ≍ H` genügt dies allein noch nicht zur RH-Schließung.
5. **Keine RH-Schließung:** Weder `T_*(X) ≥ -C_ε X^{-1/2+ε}` noch `B_w(X) ≥ -C_ε X^{1/2+ε}`, noch die zentrale Boundary-Layer-Auslöschung oder eine Mertens-Potenzschranke sind bewiesen. Die Ergebnisse sind streng anti-zirkulär und frei von Fitting.
6. **Klassischer Primzahlsatz (PNT):** Bereits seit 1896 bewiesen und ausdrücklich von den offenen RH-äquivalenten Fehlerschranken getrennt.
7. **Externe Begutachtung:** Dies ist eine interne formale Verifikation (Lean-Kernel + `leanchecker` + Arb/mpmath), noch kein externes Peer-Review.
