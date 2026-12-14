# Arithmetischer Producer: Stand, Reduktionen und Grenzen (Phase II)

## 1. Bewiesene Struktur (`LEAN_VERIFIED` & `ANALYTIC_PROOF`)
- **Kubikfreier Träger von $\mu*\mu$ & $c_H(n)$:** Für **quadratfreie, teilerfremde** $d, m$ ($\gcd(d,m)=1$) gilt $(\mu*\mu)(d^2 m) = \mu(m)\tau(m)$ (`MuMuCoefficients.lean:mumu_coefficient`; Gegenprobe $d=m=2$: $(\mu*\mu)(8)=0 \neq -2$). Mit Cutoff $H$ gilt $c_H(n) = (\mu*\mu)(n)$ für $1 \le n \le H$ (`cH_eq_mumu_of_le`) und $p^3 \mid n \implies c_H(n) = 0$ für alle $H$ (`cH_eq_zero_of_prime_cube_dvd`).
- **Exakte ggT-Summenbijektion:** `GcdRearrange.lean` und `GcdSplit.lean`.
- **Positive Primzahlinversion (`EulerTransfer.lean`, [`ENDPUNKT.md`](../prim-inversion/ENDPUNKT.md)):** Am Endpunkt $\varepsilon = 0$ hat die positive Norm $D(H) = \sum_{u,v \le H} c(u,v)/\sqrt{uv}$ die exakte Größenordnung $\log H$; für $\varepsilon > 0$ ist das Eulerprodukt absolut beschränkt.
- **Unbedingte Mertens-Box ([`RH_GRENZEN.md`](../prim-inversion/RH_GRENZEN.md)):** $T_W(X) \ll \log X \cdot \exp(-c\sqrt{\log X})$.
- **Row-$a=1$-Äquivalenz ([`RH_GRENZEN.md`](../prim-inversion/RH_GRENZEN.md)):** $|S(X)| \ll_{K,\varepsilon} X^{-1/2+\varepsilon} \iff \mathrm{RH}$.
- **Mod-9-Mertens-Brücke (`ModularPhaseMod9.lean`):** $M(X) = O_\varepsilon(X^{1/2+\varepsilon}) \iff A(X) = O_\varepsilon(X^{1/2+\varepsilon})$.

## 2. Verbleibende Hauptaufgabe (Phase III)
Mit der konsistenten Vorzeichenkonvention $-B(X) = S(X) = I(X)$ ($S(X) := \sum_{a,b \le H} \frac{\mu(a)\mu(b)}{ab} K(ab/X)$, $H = \sqrt{RX}$, $K \in C_c^\infty((1,2))$ oder glatter Fensterkern mit $K(y) = \sqrt{y}\,k(\log y)$): eine unbedingte einseitige oder zweiseitige Schranke auf Skala $X^{-1/2+\varepsilon}$ (z. B. $\operatorname{Re} \int_{\mathbb{R}} \widehat{k}(t) e^{-it\log X} M_H(t)^2\,dt \le C_\varepsilon X^\varepsilon$ mit ausdrücklicher Kontrolle über $H, X, R, K, \varepsilon$ und Verbraucheranschluss, ohne das gerichtete Quadrat $M_H(t)^2$ ungeprüft durch $|M_H(t)|^2$ zu ersetzen).
