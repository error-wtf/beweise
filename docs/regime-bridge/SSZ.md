# A radial calibration for M1 and a sharper core comparison

Carmen Casu and Lino Casu research programme · AI-assisted derivation · 2027-01-01. **Analytical draft for review.** Only the local statements linked below have Lean proofs. This note uses the [V27 profile class](../ssz-v27/README.md), [V31 capacity](../ssz-v31/KAPAZITAET.md) and [V33 vacuum flow](../ssz-v33/README.md). It does not choose a dynamical action or establish an empirical gravity law. The portal's V37 far-field series is a separate calculation.

## 1. The endpoint problem

Use the inward variable $u=-\log(r/\ell)$, $q=r y_r$, $b=\ell e^y q/r$ and $t=\log b$. With $F=(1+b^2(3q-2))/(1+6b^2)$, the equations are $q_u=qF$ and $t_u=1-q+F$. Hence on the strip $0\le q\le2/3$, with $z=e^{-2t}$,

$$q_t=H(t,q)=\frac{q(z+3q-2)}{(2-q)z+4-3q}.$$

The denominator is positive and $t_u>0$. Solve backwards from $q_T(T)=2/3$. The top edge has strictly positive forward velocity and zero is invariant. Uniqueness and continuation on finite closed time intervals give $0<q_T<2/3$ before T. Increasing T decreases these solutions on their common domain by uniqueness. For $t\ge 0$ the lower curve $l=2/3-z/9$ satisfies $l'>H(t,l)$, so backwards comparison gives $q_T\ge l$ there. The pointwise limit solves the integral equation on each compact interval by bounded convergence. It is positive by uniqueness and strictly below the top by the forward velocity there.

At $+\infty$, $H_q\to1$ along any sequence approaching the top. Differences between two solutions tending to the top therefore grow at least as $e^{t/2}$ eventually unless zero. This proves uniqueness. The upper curve $h=l+z^2/18$ satisfies $h'<H(t,h)$. If the limit solution ever exceeded h for $t\ge0$, it could never cross back and its positive excess would eventually grow at least as $e^{t/2}$. Thus

$$0\le q(t)-(2/3-e^{-2t}/9)\le e^{-4t}/18\qquad(t\ge0).$$

[SSZTail.lean](SSZTail.lean) checks the derivatives, denominator and both strict residual signs. The upper comparison applies to the limit, not to the terminal data.

At the other end $H/q\ge1/8$ for $z\ge 6$ by the strip bounds. Thus $q=O(e^{t/8})$ there. Direct subtraction gives $H/q-1/2=O(q+e^{2t})$, integrable at that end. Consequently $q\sim C e^{t/2}$ for a finite strictly positive C.

## 2. A potential for the radial energy

Write $x=t-\log q$, $B=e^{2t}$. Then

$$x_t=\frac{(1-q)(1+6B)}{2-q+B(4-3q)}>0.$$

The two asymptotics make x a smooth coordinate onto the real line. Use its inverse to regard $q,B$ as functions of x. Put

$$s=q(1+2B)-q^2(1+3B)/2,\qquad S(r,y)=r s(y+\log(\ell/r)).$$

Differentiating along t gives $s_t=(q-q_t)(1+2B)$ and hence $s_x=q(1+2B)$. For any locally absolutely continuous competitor on an annulus put $u=r y_r$ (here u denotes the slope), $a=(\ell e^y/r)^2$. Evaluate q at $x=y+\log(\ell/r)$, so $B=a q^2$. The full derivative along the graph gives

$$\frac{u^2+a u^4}{2}-\frac{dS}{dr}
=\frac{(u-q)^2}{2}\left[1+a((u+q)^2+2q^2)\right].$$

[SSZCalibration.lean](SSZCalibration.lean) checks the ODE algebra, polynomial identity and lower bound. The first term on the left integrates to $G W$ in radial coordinates. No stationarity of a constrained minimizer is needed.

At infinity $y\to0$, $q/e^x=q^2/e^t\to C^2$, hence $S\to\ell C^2$. At zero use

$$0\le S\le 4r/9+(8/27)\ell^2 Z^4/r,\qquad Z=e^{y/2}.$$

Indeed $q-q^2/2$ and $2q^3-3q^4/2$ increase on the strip. V31's weighted Hölder bound makes $Z^4/r\to0$ for the singular radial class. Integrate first on annuli and pass to the endpoints. Every such profile satisfies

$$G W-\ell C^2\ge\tfrac12\int_0^\infty (r y_r-q(y+\log(\ell/r)))^2\,dr.$$

## 3. Attainment and normalization

In the x coordinate define

$$y(x)=-\int_{-\infty}^x\frac{q(v)}{1-q(v)}\,dv,\qquad r(x)=\ell e^{y(x)-x}.$$

The first integral converges at the lower end because $q\sim C^2 e^x$. The radius decreases from infinity to zero with $(\log r)_x=-1/(1-q)$. Hence $r y_r=q$. Near infinity $y\sim-\ell C^2/r$. Near the centre $q=2/3+O(e^{-2x})$, since $t=x+\log q$. Thus $y=-2x+O(1)$ and $y=(2/3)\log(r/\ell)+O(1)$. These imply $y\in L^6$, $Z\asymp r^{1/3}$ at zero and $Z'=qZ/(2r)$ integrable there. The radial quadratic density is bounded near zero and the quartic one is $O(r^{-2/3})$. At infinity they are respectively $O(r^{-2})$ and $O(r^{-6})$. This profile attains equality. Any equality profile solves the same first-order equation a.e., so changing variables to x and using the normalization at infinity gives the same integral formula. The radial minimum is $\ell C^2/G$, with $L_\star=C^{-2}$ in the V36 convention. No numerical value was used.

## 4. Core comparison and the full field class

For any M1 field truncate and rearrange as in [V27 §1](../ssz-v27/PLATEAU.md). Explicitly take $t=(-y)_+$, $Y=-t^*$ and $Z=e^{Y/2}$. Pólya–Szegő for t and for $1-e^{-t/2}$ gives $W(Y)\le W(y)$ since the latter rearranges to $1-Z$. For homogeneous gradients apply the inequalities first to bounded truncations above positive levels (finite support measure by $L^6$), then pass by lower semicontinuity. The nondecreasing Z tends to 1 at infinity. Its continuous radial representative at zero exists by the weighted fourth-power gradient estimate. No rearrangement of the potential energy is assumed.

For any radius r keep Y outside and insert $Y(r)+p\log(s/r)$ inside, $p=2/3$. Matching traces and $s^2|\log s|\to0$ give the weak gradient. The two inner costs multiplied by G are $p^2r/2$ and $p^4\ell^2 Z(r)^4/[2(2p-1)r]$. The coefficient of the latter is minimal at this p among $p>1/2$. Apply §2 to the patched singular field. With $K=\ell C^2/G$ and $d=K-W(y)>0$ this gives

$$Gd\le 2r/9+8\ell^2 Z(r)^4/(27r).$$

For $r\le Gd$ it follows that $\ell^2 Z^4\ge(21/8)Gdr$; outside, monotonicity gives $\ell^2 Z^4\ge(21/8)(Gd)^2$. See [SSZDeficit.lean](SSZDeficit.lean) for the scalar implications.

Set $A=(8/21)^2\ell^4/G^2$, $B_0=(8/21)\ell^2/G^2$ and write $R_y=(d^2e^{-4y}-B_0e^{-2y})_+$. Then $d^2\le B_0$ since $Z\le1$, and pointwise $d^2e^{-4y}\le B_0e^{-2y}+R_y$. The excess $R_y$ vanishes on $y\ge0$ and is a nondecreasing function of t. Its rearrangement is bounded by $A/r^2$ inside and zero outside. Thus, for $\rho=|f|^2$, Hardy–Littlewood gives $\int R_y\rho\le\int R_y^*\rho^*$; the three-dimensional Hardy inequality and Pólya–Szegő for $|f|$ now give

$$d^2J\le 4AT+B_0 U/m_\star^2\le D(T+U),\qquad D=\max(4A,B_0/m_\star^2).$$

Since $4a(d-a)\le d^2$ for $a=T+U>0$, this yields $4J(K-W-T-U)\le D$, also immediate for $d\le0$. Thus $e(Q)\ge K$ for $Q\ge\sqrt D$.

For the converse use §3's field and $f_\epsilon=\epsilon^{-1/3}\psi(x/\epsilon)$ with a fixed nonzero smooth bump in $1<|x|<2$. The centre asymptotic gives $J\asymp\epsilon^{-1/3}$, $T=O(\epsilon^{1/3})$ and $U=O(\epsilon)$ by the quadratic upper bound. Each profile is admissible. Here Q is the explicit free parameter of `quarticEnergy` and `quarticFunctional`, not a constraint tying it to the matter norm; no charge rescaling of $f_\epsilon$ is needed ([corrected M1 definitions](../../forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/SSZAnalyticTargets.lean#L134-L153)). For each fixed Q the matter costs vanish, giving $e(Q)\le K$. This derives $E_\star=K$ in the analytical argument.

**Scope.** The sharper constants refer to this comparison only. The comparison does not locate the first plateau charge, prove attainment below it, or settle endpoint attainment. Sobolev rearrangement, global ODE analysis, recovery and the identification with the M1 infimum remain prose arguments awaiting external human review and formalization.

## 5. Separate compactness argument below the plateau

Here is a way to supply the uniform lower bound used in [V27 §§3–4](../ssz-v27/PLATEAU.md) without a logarithmic contradiction. Assume the strict binding input $e(Q)<mQ$ from that route, $Q>0$, and $e(Q)<K$. Discard finitely many terms so $W\le K-\eta$ for a fixed $\eta>0$. Put $R=G\eta$, $c^4=21G\eta/(8\ell^2)$ and $M=GK/(8\ell^2)$. The rearranged field satisfies $Z(r)\ge c r^{1/4}$ for $0<r\le R$ and $\int r^2 Z'^4\le M$.

Write $a=Z(0)$ and $F=Z-a$. Integration by parts on $[\epsilon,R]$ gives

$$I_\epsilon=\int_\epsilon^R F^4/r^2\le F(\epsilon)^4/\epsilon+4I_\epsilon^{3/4}M^{1/4}.$$

The boundary term is at most $27\int_0^\epsilon r^2 Z'^4\to0$. This first bounds the integrals uniformly and then gives $I_0\le256 M$. Where $r\ge(2a/c)^4$, $F\ge c r^{1/4}/2$ up to R. Integration therefore yields the explicit uniform bound

$$a\ge (c/2) R^{1/4}\exp(-1024 M/c^4).$$

This also covers $(2a/c)^4\ge R$. Equimeasurability transfers the bound to $e^{y/2}$. For the opposite bound truncate $e^{y/2}$ at any height above 1. Its gradient has uniformly bounded fourth power integral. On every unit ball the uniform $L^6$ bound for y supplies a point with bounded y. Morrey's inequality controls oscillation independently of the truncation. Thus y is bounded on both sides, the gradients are bounded in $L^2\cap L^4$, f is bounded in $H^1$ and J stays in a compact subinterval of $(0,\infty)$.

For clarity, the remaining compactness steps use these bounds as follows.

1. Vanishing of local matter mass would force $f_n\to0$ in $L^{10/3}$ by summing the unit-cube interpolation inequality with the local Sobolev bound, hence in $L^{12/5}$ and $L^4$ by interpolation. The weight errors are controlled by $O(\|y_n\|_6\|f_n\|_{12/5}^2)$ and the logarithmic potential error by $O(\|f_n\|_4^4)$. Then $U_n=m^2 J_n+o(1)$, contradicting strict binding by AM–GM.
2. Translate to retain positive local mass. Rellich and Morrey give local strong $L^2$ convergence of f and locally uniform convergence of y along a subsequence. Weak gradient limits agree distributionally. The local weighted quartic term is lower semicontinuous by uniform convergence of the weights and weak $L^4$ convergence. The potential is handled by Fatou. The limit u has $0<j_0=J(u)\le j=\lim J_n$.
3. To separate a possible remainder, for each k consider k disjoint annuli with radii $2^i k$ to $2^{i+1}k$, $0\le i<k$. Choose an increasing subsequence so all the corresponding ball J integrals differ from their limit-profile values by at most $1/k$. Choose the annulus minimizing the integral of $|f|^2+|\nabla f|^2+|y|^6+|\nabla y|^2+|\nabla y|^4$, hence of cost $O(1/k)$. Cut both fields to zero inside its inner radius R and retain them beyond $2R$, with derivative bounded by a constant over R. The squared field cutoff error is bounded by a constant times the annular sixth-power integral to the one-third power, the fourth-power error by $O(1/R)$ using bounded y. All matter errors vanish by the annulus choice. Thus the exterior profiles have J tending to $j-j_0$. Exhaustion from fixed inner balls gives the splitting lower bound for $H=T+U+W$.
4. If $j_0<j$, assign charge $q=Qj_0/j$ to u and the rest to the exterior. The two limiting charge terms add exactly to $Q^2/(4j)$, giving $e(Q)\ge E_q(u)+e(Q-q)$. Scaling f by $\sqrt{Q/q}$ strictly improves the linear comparison for u because the logarithmic potential is strictly concave and f is nonzero. Thus $E_q(u)>(q/Q)e(Q)$. For the other infimum put $\lambda=Q/(Q-q)$ and scale a competitor at charge $Q-q$ by $f\mapsto\sqrt\lambda f$: its charge becomes Q, the charge and gradient terms scale by $\lambda$, W is unchanged and $V(\lambda\rho)\le\lambda V(\rho)$. Hence $e(Q)\le\lambda e(Q-q)$, equivalently $e(Q-q)\ge(1-q/Q)e(Q)$, a contradiction.
5. Hence $j_0=j$ and lower semicontinuity gives attainment under the stated inputs. There is no uniform margin $\eta$ at the threshold. This analytic argument does not imply attainment there.

The functional-analytic steps here reuse V27, with an explicit field floor. They have not been independently refereed or translated to Lean. The formal T09 target remains open.
