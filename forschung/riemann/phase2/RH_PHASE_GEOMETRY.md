# Phasengeometrie, Richtungsumkehr und Selbstdualität (Phase II)

## 1. Carmens Primzahlphasentorus
Für jede Primzahl $p$ sei $z_p = e^{it\log p} = e^{i\theta_p}$. Auf dem quadratfreien Träger von $\mu(n)$ ist $v_p(n) \in \{0, 1\}$, sodass
$$e^{it\log n} = \prod_{p \in \mathrm{primeFactors}(n)} z_p^{v_p(n)} \qquad \text{(\texttt{prime\_phase\_factorization})}.$$

## 2. Wirkung der Richtungsumkehr
- **$t \mapsto -t$:** `M_poly_neg_eq_star` beweist $\overline{M_H(t)} = M_H(-t)$. Symmetrische Mittelung von $M_H(t)^2$ isoliert $\operatorname{Re}(M_H(t)^2)$, antisymmetrische Differenz isoliert $2i\operatorname{Im}(M_H(t))^2$ (`M_poly_sq_even_part`, `M_poly_sq_odd_part`).
- **Mod 9 Symmetrien (`ModularPhaseMod9.lean`):** Multiplikative Inversion ($2 \leftrightarrow 5$, $4 \leftrightarrow 7$; $1, 8$ fest) und Vorzeichenumkehr ($1 \leftrightarrow 8$, $2 \leftrightarrow 7$, $4 \leftrightarrow 5$) sind verschiedene Operationen auf $(\mathbb{Z}/9\mathbb{Z})^\times \cong C_2 \times C_3$.
- **$\alpha \mapsto -\alpha$ / $s \mapsto 1-s$ (Volterra):** In `volterra_off_axis_re_im` ist der Realteil von $D(\eta+i\beta)$ gerade in $\beta$ ($\cosh(\beta x)$) und der Imaginärteil ungerade in $\beta$ ($\sinh(\beta x)$).

## 3. Grenzen (Gegenbeispiele)
Keine der Symmetrie- oder Richtungsumkehroperationen allein erzwingt ohne echte Primzahlarithmetik eine Off-Axis-Nullstellenfreiheit (vgl. CE-02, CE-03, CE-04, CE-05 in [`RH_COUNTEREXAMPLE_REGISTRY.md`](RH_COUNTEREXAMPLE_REGISTRY.md)).
