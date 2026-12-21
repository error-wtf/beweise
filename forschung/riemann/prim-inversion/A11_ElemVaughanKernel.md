# A11 — Harmonischer Vaughan-Summenkern `K_*(y)` und `O(y)`/`L¹`-Schranke für `W_*`

**Lean-Modul:** [`ElemVaughanKernel.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemVaughanKernel.lean)  
**Compile-Log:** [`ElemVaughanKernel.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemVaughanKernel.compile.log)  
**Status:** `7/7` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Mathematisches Ergebnis

Dieses Modul überträgt die Vaughan-Kernabschätzung (`K(y) = O(y)` und `k ∈ L¹(ℝ)`) auf den elementaren stückweise konstanten Zweifenster-Kern $W_*(y) = \mathbf{1}_{[6/5, 3/2)}(y) - \mathbf{1}_{[3/2, 15/8)}(y)$ **ohne** `C³`-Glattheit:

1. **`elemK_eq_zero_of_ge`**: $K_*(y) = 0$ für alle $y \ge 15/8$.
2. **`elemK_eq_two_harm_intervals`**: Für $y > 0$ gilt exakt
   $$K_*(y) = \sum_{\lceil A/y \rceil \le m < \lceil B/y \rceil} \frac{1}{m} - \sum_{\lceil B/y \rceil \le m < \lceil C/y \rceil} \frac{1}{m}.$$
3. **`harm_Ico_bounds`**: Klassische harmonische Vergleichsungleichung für $1 \le M \le N$:
   $$\log\frac{N}{M} \le \sum_{m=M}^{N-1} \frac{1}{m} \le \log\frac{N}{M} + \frac{1}{M} - \frac{1}{N}.$$
4. **`abs_elemK_le_linear`**: Da $\log(B/A) = \log(C/B) = \log(5/4)$ exakt kürzt, gilt für alle $y > 0$:
   $$|K_*(y)| \le 4y.$$
5. **`elemK_log_integrable`**: Das logarithmisch verschobene Profil $v \mapsto e^{-v/2} K_*(e^v)$ liegt unbedingt in $L^1(\mathbb{R})$.

## Ehrlicher Forschungsstatus

Damit ist die analytische `O(y)`-/`L¹`-Brücke des elementaren Vaughan-Kerns `K_*` formal geschlossen. Der unbedingte arithmetische Producer $T_*(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ und damit ein unbedingter Beweis von `RiemannHypothesis` bleiben weiterhin **offen**.
