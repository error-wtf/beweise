# Arithmetischer Producer: Stand, Reduktionen und Grenzen (Phase II)

## 1. Bewiesene Struktur (`LEAN_VERIFIED` & `ANALYTIC_PROOF`)
- **Kubikfreier Träger von $\mu*\mu$ & $c_H(n)$:** `(μ∗μ)(d²m) = μ(m)τ(m)` (`MuMuCoefficients.lean`), `c_H(n) = (μ∗μ)(n)` für `n ≤ H` (`cH_eq_mumu_of_le`), `p³ ∣ n ⇒ c_H(n) = 0` (`cH_eq_zero_of_prime_cube_dvd`).
- **Exakte ggT-Summenbijektion:** `GcdRearrange.lean` und `GcdSplit.lean`.
- **Positive Primzahlinversion (`EulerTransfer.lean`, [`ENDPUNKT.md`](../prim-inversion/ENDPUNKT.md)):** Am Endpunkt $\varepsilon = 0$ hat die positive Norm $D(H) = \sum_{u,v \le H} c(u,v)/\sqrt{uv}$ die exakte Größenordnung $\log H$; für $\varepsilon > 0$ ist das Eulerprodukt absolut beschränkt.
- **Unbedingte Mertens-Box ([`RH_GRENZEN.md`](../prim-inversion/RH_GRENZEN.md)):** $T_W(X) \ll \log X \cdot \exp(-c\sqrt{\log X})$.
- **Row-$a=1$-Äquivalenz ([`RH_GRENZEN.md`](../prim-inversion/RH_GRENZEN.md)):** $|S(X)| \ll_{K,\varepsilon} X^{-1/2+\varepsilon} \iff \mathrm{RH}$.
- **Mod-9-Mertens-Brücke (`ModularPhaseMod9.lean`):** $M(X) = O_\varepsilon(X^{1/2+\varepsilon}) \iff A(X) = O_\varepsilon(X^{1/2+\varepsilon})$.

## 2. Verbleibende Hauptaufgabe
Eine unbedingte einseitige oder zweiseitige Schranke auf Skala $X^{-1/2+\varepsilon}$ mit Consumer-Anschluss (z. B. Kontrolle von $\operatorname{Re}\int_{\mathbb{R}} \widehat{k}(t)e^{-it\log X} M_H(t)^2\,dt \le C_\varepsilon X^\varepsilon$ unter Berücksichtigung der Nahfrequenzen $\log(n+1)-\log n \sim 1/n$).
