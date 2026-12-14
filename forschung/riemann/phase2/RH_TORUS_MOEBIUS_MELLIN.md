# Torus–Möbius–Mellin-Brücke: Vollständige Ausarbeitung (Phase II)

## 1. Exakte Fourier-Darstellung (`TorusMoebiusMellin.lean`)
Für $K(y) = \sqrt{y}\,k(\log y)$ mit $k(v) = \frac{1}{2\pi}\int_{\mathbb{R}} \widehat{k}(t)e^{itv}\,dt$ (`Integrable khat`) und $M_H(t) = \sum_{n=1}^{H}\frac{\mu(n)}{\sqrt{n}}e^{it\log n}$ gilt exakt (`bilinear_B_eq_fourier_M_sq`):
$$-\sum_{a,b=1}^{H}\frac{\mu(a)\mu(b)}{ab}K\!\left(\frac{ab}{X}\right) = \frac{1}{2\pi\sqrt{X}}\int_{\mathbb{R}}\widehat{k}(t)e^{-it\log X}M_H(t)^2\,dt.$$
Dieselbe Struktur gilt für die mit dem Primorial-Indikator $\mathbf{1}_{\gcd(a,b)\mid P}$ gesiebte Rechtecksumme (`F1_eq_fourier_M_div`).

## 2. Gerichtete vs. ungerichtete Korrelation (`DirectedCorrelationAndTorus.lean`)
| Größe | Frequenzstruktur | Bedeutung unter $t \mapsto -t$ | Torus-Haar-Mittel auf $\mathbb{T}^d$ |
|---|---|---|---|
| $M_H(t)^2$ | Produktfrequenzen $\log(ab)$ | Phasenwechsel, $\frac{M_H(t)^2 + M_H(-t)^2}{2} = \operatorname{Re}(M_H(t)^2)$ | $1$ (`torusAvg_sq_eq_one`) |
| $M_H(t)M_H(-t) = \|M_H(t)\|^2$ | Quotientenfrequenzen $\log(a/b)$ | Invariant unter $t \mapsto -t$ | $\sum_{n=1}^H \frac{\mu(n)^2}{n}$ (`torusAvg_normSq_eq`) |

Exakte Polarisation: $\|M_H(t)\|^2 - \operatorname{Re}(M_H(t)^2) = 2(\operatorname{Im} M_H(t))^2 \ge 0$ (`normSq_sub_re_sq`).

## 3. Abgeschnittene Faltungskoeffizienten $c_H(n)$ (`DirectedCorrelationAndTorus.lean`)
Mit $c_H(n) = \sum_{ab=n,\, 1\le a,b \le H} \mu(a)\mu(b)$ gilt:
- $M_H(t)^2 = \sum_{n=1}^{H^2} \frac{c_H(n)}{\sqrt{n}}e^{it\log n}$ (`M_poly_sq_eq_sum_cH`).
- Für $1 \le n \le H$ gilt exakt $c_H(n) = (\mu * \mu)(n)$ (`cH_eq_mumu_of_le`).
- Für alle $H$ gilt $p^3 \mid n \implies c_H(n) = 0$ (`cH_eq_zero_of_prime_cube_dvd`).
