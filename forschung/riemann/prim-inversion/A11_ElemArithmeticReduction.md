# A11 — Exakte endliche Möbius-Intervallreduktion für `elemT`

**Lean-Modul:** [`ElemArithmeticReduction.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemArithmeticReduction.lean)  
**Compile-Log:** [`ElemArithmeticReduction.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemArithmeticReduction.compile.log)  
**Status:** `8/8` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Mathematisches Ergebnis

Dieses Modul verbindet den analytisch geschlossenen Consumer [`A11DirectClosure.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/A11DirectClosure.lean) direkt mit der klassischen gewichteten Mertens-Partialsumme
$$M_1(N) = \sum_{1 \le n < N} \frac{\mu(n)}{n}.$$

1. **`elemT_eq_finset_two_intervals`**: Für jedes $X > 0$ ist $T_*(X)$ exakt die Differenz zweier endlicher Möbius-Intervalle:
   $$T_*(X) = \sum_{\lceil A X \rceil \le n < \lceil B X \rceil} \frac{\mu(n)}{n} - \sum_{\lceil B X \rceil \le n < \lceil C X \rceil} \frac{\mu(n)}{n}.$$
2. **`elemT_eq_second_diff_mertensHarm`**: Exakte zweite Differenz-Identität:
   $$T_*(X) = 2 M_1(\lceil B X \rceil) - M_1(\lceil A X \rceil) - M_1(\lceil C X \rceil).$$
3. **`elemT_producer_of_mertensHarm_bound`**: Jede Schranke $|M_1(N)| \le C N^a$ ($N \ge 1$, $a < 0$) impliziert den einseitigen Producer $-(4C) X^a \le T_*(X)$ für alle $X \ge 1$.
4. **`riemannHypothesis_of_mertensHarm_bound`**: Direkte Reduktion von Mathlibs `RiemannHypothesis` über `A11DirectClosure.riemannHypothesis_of_elem_producer`.

## Ehrlicher Status

Der unbedingte Beweis von $|M_1(N)| \le C_\varepsilon N^{-1/2+\varepsilon}$ (bzw. des einseitigen Producers für `elemT`) und damit ein unbedingter Beweis von `RiemannHypothesis` bleiben weiterhin **offen**.
