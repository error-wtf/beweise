# Innere Segmentierung, endliche Traversal-Uhr, gemischte Zustände, Trägheit und Symmetrie

Stand: 08.12.2026 (`research/prime-inversion-traversal`). Vollständige technische Übersicht der sieben neuen Lean-4-Module (62 exportierte Deklarationen) unter `forschung/ssz/traversal-uhr/`, geprüft in einem zusammenhängenden frischen Durchlauf mit Lean `v4.35.0-rc4` (`-DwarningAsError=true`, ohne `sorry`), `leanexport` und `nanoda_bin` (nur `propext`, `Classical.choice`, `Quot.sound`). Quittung und SHA-256-Hashes: [REGISTER.md](../../REGISTER.md). Nachtrag 10.12.2026: Die 13 Module sind als Gruppe `SSZ-Uhr` Teil des strikten Replays aller Gruppen; Quittung jetzt [quittung.json](../../belege/quittung.json) (die Quittung vom 08.12.2026 liegt im Git-Verlauf), Grenzen im [Prüfstand](../../PRUEFSTAND.md).

## Leitprinzipien und Fragestellung

Untersucht wird, wie weit sich Zeitdilatation, effektive räumliche Geometrie, Trägheit und die endliche Gitterdynamik des archivierten Referenzwalks (`ReferenceQuantumWalk.lean`) aus einer inneren Zwei-Komponenten-Segmentierung ohne Zusatzparameter charakterisieren lassen:

- Kein künstliches $\kappa$, keine doppelte Anwendung des Lorentzfaktors, keine Änderung des äußeren Plattformradius und keine Gleichsetzung von Segmentierung mit dissipativer Reibung.
- Konsequente Trennung zwischen **algebraischen Faktorisierungen** (inklusive Galilei-Gegenkontrollen), **bedingten ODE-/Dynamik-Eindeutigkeiten** und **unbewiesenen physikalischen Herleitungen** aus SSZ-Postulaten.

## Modulübersicht (7 Module, 62 Nanoda-geprüfte Deklarationen)

| Modul | Dekl. | Kernresultat | Eingebaute Gegenkontrolle / Grenze |
|---|---:|---|---|
| [SagnacFactorization.lean](SagnacFactorization.lean) | 8 | Rapiditätsfaktorisierung $T_\pm = T_0 \cosh\eta\,e^{\pm\eta}$, $\sqrt{T_+T_-}/T_0 = \gamma$, Eigenzeit- & Radarumfangsidentitäten | [`galilean_acoustic_counterexample`](SagnacFactorization.lean#L196): identische Algebra für Schall $c_s$ bei trivialer Uhr $D=1$ |
| [TwoComponentTransfer.lean](TwoComponentTransfer.lean) | 7 | Skalar-No-Go ohne Stetigkeit, globale Eindeutigkeit $(S,J)=(\cosh,\sinh)$ für $S'=J, J'=S$, Spinorstrom-Invariante $S^2-J^2=4\rho_+\rho_-$ | Benötigt gekoppeltes Zweikomponenten-System statt skalarer Dichte |
| [InnerOuterSegmentation.lean](InnerOuterSegmentation.lean) | 7 | Logarithmische Zerlegung, Eichmehrdeutigkeit $(S_{\text{innen}},S_{\text{außen}})\mapsto(hS_{\text{innen}},S_{\text{außen}}/h)$, stationäre ZAMO-Metrikfaktorisierung, 3-Plattform-Test | [`coord_vs_local_velocity_mismatch`](InnerOuterSegmentation.lean#L125): Koordinatengeschwindigkeit $\Omega\sqrt{B}$ bricht Faktorisierung |
| [FiniteTraversalClock.lean](FiniteTraversalClock.lean) | 15 | Exakte Ableitungen am Referenzwalk $\beta_g=\frac{\cos\theta\sin q}{\sin\varepsilon}$, $D_{\mathrm{SR}}=\frac{\sin\theta}{\sin\varepsilon}$, $D_{\text{gap}}=D_{\mathrm{SR}}\cos q$, Festgeschwindigkeitsformel, Legendre-Einhüllende, **Bloch-Vektor-Trinität** | Trennt exakt $D_{\text{Strom}}=D_{\mathrm{SR}}$ (null Abweichung) von $D_{\text{gap}}=D_{\mathrm{SR}}\cos q$ |
| [MixedStateClock.lean](MixedStateClock.lean) | 6 | Allgemeine $2\times 2$-Bloch-Dichtematrix, Positivität $\iff |\vec{r}|^2\le 1$, Reinheit $\operatorname{Tr}(\rho^2)=\frac{1+|\vec{r}|^2}{2}$, Uhrenlücke $D_{\text{Strom}}^2 - D_\perp^2 = 2(1-\operatorname{Tr}\rho^2)\ge 0$ | [`maximally_mixed_counterexample`](MixedStateClock.lean#L201): $\rho=\frac{1}{2}I$ hat $D_\perp=0$, $D_{\text{Strom}}=1$ |
| [SegmentationInertia.lean](SegmentationInertia.lean) | 9 | Bedingte Eindeutigkeit $S(v)=\gamma(v)$ aus $dE=v\,dp$, 3D-Kraftgesetz $F_\parallel=mS^3 a_\parallel, F_\perp=mSa_\perp$, exakte Walk-Massenschale $\mathcal{E}^2-c^2\mathcal{P}^2=\mathcal{M}^2c^4$ | [`canonical_mass_shell_violation_at_half_pi`](SegmentationInertia.lean#L314): kanonisch $E^2-c^2p^2=0\ne m^2c^4$ bei $q=\frac{\pi}{2}$ |
| [ComovingPhaseAndSymmetry.lean](ComovingPhaseAndSymmetry.lean) | 10 | Glatte Fortsetzung $\varepsilon(\theta,q_*)=\arcsin(\gamma\sin\theta)$, exakte FTC-Integration $\mathcal{L}(\theta,\beta)=\frac{1}{\gamma}\int_0^\theta\sqrt{1-u^2\tan^2 s}\,ds$, 3-Uhren-Vergleich, unitäre Konjugation $U_{\text{sym}}=S_{\text{half}}^\dagger U_{\text{phys}} S_{\text{half}}$ | [`M_sym_eq_rotated_pauli`](ComovingPhaseAndSymmetry.lean#L534) & [`U_sym_eigenstate_bloch_and_mass_invariance`](ComovingPhaseAndSymmetry.lean#L566): trotz Rotation auf $(D_{\mathrm{SR}},0)$ bleibt $\langle M_{\text{sym}}\rangle = D_{\text{gap}}$ |

---

## 1. Sagnac-Faktorisierung und die Galilei-Falle ([SagnacFactorization.lean](SagnacFactorization.lean))

Für die Labor-Umlaufzeiten $T_\pm = \frac{L}{c\mp v}$ mit $T_0 = L/c$, $\beta = v/c \in (-1,1)$ und $\eta = \operatorname{artanh}(\beta)$ gelten:

- **Geometrisches und arithmetisches Mittel** ([`sagnac_geom_mean`](SagnacFactorization.lean#L60), [`sagnac_arith_mean`](SagnacFactorization.lean#L79)):
  $$\frac{\sqrt{T_+ T_-}}{T_0} = \gamma, \qquad \frac{T_+ + T_-}{2 T_0} = \gamma^2.$$
- **Rapiditätsfaktorisierung** ([`exp_rapidity`](SagnacFactorization.lean#L96), [`cosh_rapidity`](SagnacFactorization.lean#L117), [`sinh_rapidity`](SagnacFactorization.lean#L136), [`sagnac_rapidity_factorization`](SagnacFactorization.lean#L165)):
  $$T_\pm = T_0 \cosh\eta\, e^{\pm\eta}, \qquad \frac{T_+}{T_-} = e^{2\eta}.$$
- **Galilei-Akustik-Gegenkontrolle** ([`galilean_acoustic_counterexample`](SagnacFactorization.lean#L196)): Für beliebige Signalgeschwindigkeiten $c_s > 0$ (z. B. Schall in einem ruhenden Medium) und triviale Galilei-Uhr $D=1$ gelten **dieselben** algebraischen Mittelwerts- und Faktorisierungsidentitäten mit $\gamma_s = (1 - v^2/c_s^2)^{-1/2}$. Die algebraische Struktur allein erzwingt keine physikalische Zeitdilatation.
- **Eigenzeit- und Radarumfangsidentitäten** ([`proper_time_identities`](SagnacFactorization.lean#L223)): Erst unter der zusätzlichen Uhrenrate $D_{\text{innen}} = 1/\cosh\eta$ folgen simultan $\tau_+ \tau_- = T_0^2$, $\tau_+ + \tau_- = 2 T_0 \gamma$ (Radarumfang $\gamma L$) und $\tau_+ - \tau_- = 2 T_0 \gamma\beta$.

## 2. Zweikomponenten-Transfer und Skalar-No-Go ([TwoComponentTransfer.lean](TwoComponentTransfer.lean))

- **Skalar-Ausschlusssatz** ([`scalar_composition_nogo`](TwoComponentTransfer.lean#L24)): Jeder positive, gerade, bezüglich additiver Rapidität multiplikative Skalarfaktor $S:\mathbb{R}\to\mathbb{R}_{>0}$ mit $S(\eta_1+\eta_2)=S(\eta_1)S(\eta_2)$ und $S(-\eta)=S(\eta)$ ist ohne jede Stetigkeitsannahme identisch $S(\eta)=1$. Ein einzelner Skalar kann $\gamma=\cosh\eta$ unter Rapiditätskomposition nicht erzeugen.
- **Globale Eindeutigkeit der hyperbolischen Transfer-ODE** ([`transfer_ode_solution`](TwoComponentTransfer.lean#L43), [`transfer_invariant_deriv`](TwoComponentTransfer.lean#L50), [`transfer_ode_unique`](TwoComponentTransfer.lean#L60), [`transfer_lorentz_factor`](TwoComponentTransfer.lean#L98)): Das gekoppelte System $S' = J$, $J' = S$ mit $S(0)=1, J(0)=0$ hat eindeutig die Lösung $(S,J) = (\cosh,\sinh)$ mit Invariante $S^2 - J^2 = 1$ und $S = 1/\sqrt{1-(J/S)^2}$.
- **Spinorstrom-Darstellung** ([`spinor_current_identity`](TwoComponentTransfer.lean#L117), [`spinor_current_lorentz`](TwoComponentTransfer.lean#L128)): Für $\psi\in\mathbb{C}^2$ mit $\rho_\pm = |\psi_\pm|^2$, $S=\rho_++\rho_-$, $J=\rho_+-\rho_-$ und $n = \sqrt{S^2-J^2} = 2\sqrt{\rho_+\rho_-}$ gilt $S/n = 1/\sqrt{1-(J/S)^2}$.

## 3. Innere vs. äußere Segmentierung und stationäre Metriken ([InnerOuterSegmentation.lean](InnerOuterSegmentation.lean))

- **Logarithmische Zerlegung und Eichmehrdeutigkeit** ([`log_decomposition_deriv`](InnerOuterSegmentation.lean#L29), [`log_decomposition_path`](InnerOuterSegmentation.lean#L57), [`gauge_ambiguity`](InnerOuterSegmentation.lean#L74), [`gauge_factor_exists`](InnerOuterSegmentation.lean#L79)): Für $D = (S_{\text{innen}} S_{\text{außen}})^{-1}$ gilt exakt $-\frac{d}{dt}\log D = \frac{d}{dt}\log S_{\text{innen}} + \frac{d}{dt}\log S_{\text{außen}}$. Die Produktzerlegung bleibt unter $(S_{\text{innen}}, S_{\text{außen}}) \mapsto (h S_{\text{innen}}, S_{\text{außen}}/h)$ für jedes $h>0$ invariant; eine eindeutige Trennung erfordert zusätzliche physikalische Struktur (z. B. stationäre ZAMO-Bezugssysteme).
- **Stationär rotierende Metriken** ([`stationary_metric_factorization`](InnerOuterSegmentation.lean#L96)): Für $ds^2 = -A c^2 dt^2 + B(d\varphi - \varpi dt)^2$ faktorisiert die Eigenzeitrate exakt über $S_{\text{außen}} = 1/\sqrt{A}$ und $S_{\text{innen}} = \gamma(v_{\text{lokal}})$ mit der lokalen ZAMO-Relativgeschwindigkeit $v_{\text{lokal}} = \frac{\sqrt{B}(\Omega-\varpi)}{\sqrt{A}}$.
- **Gegenkontrolle Koordinatengeschwindigkeit & 3-Plattform-Test** ([`coord_vs_local_velocity_mismatch`](InnerOuterSegmentation.lean#L125), [`three_platform_acceleration_invariance`](InnerOuterSegmentation.lean#L146)): Naives Einsetzen der Koordinatengeschwindigkeit $\Omega\sqrt{B}$ bricht die Faktorisierung bei $A\ne 1$. Drei Plattformen gleicher Bahngeschwindigkeit $v$ bei verschiedenen Radien $R_1 \ne R_2$ besitzen dieselbe SR-Uhrenrate, aber verschiedene Eigenbeschleunigungen $a_{\text{proper}} = \gamma^2 v^2 / R \propto 1/R$.

## 4. Endliche Traversal-Uhr und Bloch-Vektor-Trinität ([FiniteTraversalClock.lean](FiniteTraversalClock.lean))

Direkt am archivierten Referenzwalk $U_{\text{phys}}(\theta,q) = \operatorname{diag}(e^{-iq}, e^{+iq})\,C(\theta)$ mit $\varepsilon(\theta,q) = \arccos(\cos\theta\cos q)$ für $0 < \theta < \frac{\pi}{2}$ und alle $q\in\mathbb{R}$:

- **Exakte Ableitungen** ([`hasDerivAt_eps_q`](FiniteTraversalClock.lean#L103), [`hasDerivAt_omega_k`](FiniteTraversalClock.lean#L117), [`dSR_eq_sin_div_sin`](FiniteTraversalClock.lean#L131), [`hasDerivAt_eps_theta`](FiniteTraversalClock.lean#L148), [`hasDerivAt_omega_alpha`](FiniteTraversalClock.lean#L162)):
  $$\beta_g = \frac{v_g}{c} = \frac{\cos\theta\sin q}{\sin\varepsilon},\qquad D_{\mathrm{SR}} = \sqrt{1-\beta_g^2} = \frac{\sin\theta}{\sin\varepsilon},\qquad D_{\text{gap}} = \left.\frac{\partial\omega}{\partial\alpha}\right|_k = \frac{\sin\theta\cos q}{\sin\varepsilon}.$$
- **Zentrale Relation, Schranken und Festgeschwindigkeitsformel** ([`dGap_eq_dSR_mul_cos`](FiniteTraversalClock.lean#L177), [`dGap_div_dSR`](FiniteTraversalClock.lean#L183), [`dGap_continuum_limit`](FiniteTraversalClock.lean#L190), [`walk_density_ratio`](FiniteTraversalClock.lean#L198), [`secant_taylor_sixth_order`](FiniteTraversalClock.lean#L207), [`dGap_ratio_taylor_bounds`](FiniteTraversalClock.lean#L214), [`dGap_fixed_velocity`](FiniteTraversalClock.lean#L306)):
  $$D_{\text{gap}} = D_{\mathrm{SR}}\cos q,\qquad 1 - \frac{q^2}{2} \le \frac{D_{\text{gap}}}{D_{\mathrm{SR}}} \le 1 - \frac{q^2}{2} + \frac{q^4}{24},$$
  sowie für $\cos q \ge 0$, $|\beta_g| \le \cos\theta$:
  $$\sin q = \frac{\beta_g}{\sqrt{1-\beta_g^2}}\tan\theta,\qquad \frac{D_{\text{gap}}}{D_{\mathrm{SR}}} = \sqrt{1 - \frac{\beta_g^2}{1-\beta_g^2}\tan^2\theta}.$$
- **Legendre-Einhüllenden-Satz** ([`legendre_envelope_fixed_vg`](FiniteTraversalClock.lean#L347)): Auch bei fest gehaltener Gruppengeschwindigkeit $v_g$ (mit implizitem $k(\alpha)$) differenziert sich die mitbewegte Phasenrate $\omega(\alpha, k(\alpha)) - k(\alpha) v_g$ nach $\alpha$ exakt zu $D_{\text{gap}}$.
- **Bloch-Vektor-Trinität am endlichen Walk-Eigenzustand** ([`walk_eigenstate_eq`](FiniteTraversalClock.lean#L412), [`walk_eigenstate_bloch_trinity`](FiniteTraversalClock.lean#L472)): Für den positiven Eigenzustand $v_+(\theta,q)$ von $U_{\text{phys}}(\theta,q)$ gilt exakt
  $$\langle\sigma_z\rangle = \frac{J}{S} = \beta_g,\qquad \langle\sigma_x\rangle = D_{\mathrm{SR}}\cos q = D_{\text{gap}},\qquad \langle\sigma_y\rangle = D_{\mathrm{SR}}\sin q,$$
  $$D_{\text{Strom}} = \frac{\sqrt{S^2-J^2}}{S} = \sqrt{\langle\sigma_x\rangle^2 + \langle\sigma_y\rangle^2} = D_{\mathrm{SR}}.$$
  **Befund:** Eine endliche Gitterweite erzeugt für den Strom-/Transversalkohärenz-Mechanismus ($D_{\text{Strom}}$) **keinerlei** Abweichung von der SR-Rate; die $\cos q$-Abweichung gehört spezifisch zur internen Frequenzantwort $D_{\text{gap}} = \langle\sigma_x\rangle$.

## 5. Gemischte Zustände und Dekohärenz-Lücke ([MixedStateClock.lean](MixedStateClock.lean))

Für die allgemeine normierte $2\times 2$-Dichtematrix $\rho(x,y,z) = \frac{1}{2}(I + x\sigma_x + y\sigma_y + z\sigma_z)$:

- **Struktur und Positivität** ([`rho_hermitian_and_trace`](MixedStateClock.lean#L48), [`rho_pos_iff_bloch_ball`](MixedStateClock.lean#L69), [`rho_purity_and_det`](MixedStateClock.lean#L147)): $\rho$ ist genau dann positiv semidefinit, wenn $|\vec{r}|^2 = x^2+y^2+z^2 \le 1$; Reinheit $\operatorname{Tr}(\rho^2) = \frac{1+|\vec{r}|^2}{2}$ und $\det(\rho) = \frac{1-|\vec{r}|^2}{4}$.
- **Exakte Uhrenlücke und Reinheitsäquivalenz** ([`mixed_state_clock_gap`](MixedStateClock.lean#L159), [`purity_iff_clock_eq`](MixedStateClock.lean#L174)): Mit $D_{\text{Strom}} = \sqrt{1-z^2}$ und $D_\perp = \sqrt{x^2+y^2}$ gilt
  $$D_{\text{Strom}}^2 - D_\perp^2 = 1 - |\vec{r}|^2 = 2\bigl(1 - \operatorname{Tr}(\rho^2)\bigr) \ge 0,\qquad D_\perp = D_{\text{Strom}} \iff \operatorname{Tr}(\rho^2) = 1.$$
- **Gegenbeispiel** ([`maximally_mixed_counterexample`](MixedStateClock.lean#L201)): Der maximal gemischte Zustand $\rho = \frac{1}{2}I$ ($\vec{r}=0$) liefert $D_\perp = 0$ (vollständig verschwundene transversale Kohärenz) bei gleichzeitigem $D_{\text{Strom}} = 1$.

## 6. Bedingte Trägheit, 3D-Kraftgesetz und Walk-Massenschale ([SegmentationInertia.lean](SegmentationInertia.lean))

- **Bedingte Eindeutigkeit aus Arbeits-Energie-Bilanz** ([`work_energy_ode_from_segmentation`](SegmentationInertia.lean#L38), [`segmentation_ode_unique_lorentz`](SegmentationInertia.lean#L64)): Unter den Modellannahmen $E = mc^2 S(v)$, $p = mv S(v)$, $S(0)=1$ ist $dE = v\,dp$ äquivalent zu $(c^2-v^2)S'(v) = vS(v)$ und bestimmt auf $(-c,c)$ eindeutig $S(v) = (1 - v^2/c^2)^{-1/2}$.
- **3D-Kraftgesetz und Rotation** ([`hasDerivAt_S_vec`](SegmentationInertia.lean#L141), [`relativistic_force_law`](SegmentationInertia.lean#L178), [`force_parallel_inertia`](SegmentationInertia.lean#L191), [`force_perp_and_stationary_rotation`](SegmentationInertia.lean#L218)):
  $$\vec{F} = \frac{d}{dt}(mS\vec{v}) = mS\vec{a} + \frac{mS^3}{c^2}(\vec{v}\cdot\vec{a})\vec{v},\qquad F_\parallel = mS^3 a_\parallel,\qquad F_\perp = mSa_\perp,$$
  und bei stationärer Kreisbewegung ($\vec{v}\cdot\vec{a}=0$) bleibt $S'(t) = 0$.
- **Effektive vs. kanonische Massenschale im endlichen Walk** ([`finite_walk_mass_shell`](SegmentationInertia.lean#L243), [`canonical_vs_effective_strict_ineq`](SegmentationInertia.lean#L271), [`canonical_mass_shell_violation_at_half_pi`](SegmentationInertia.lean#L314)):
  $$\mathcal{E}^2 - c^2\mathcal{P}^2 = \mathcal{M}^2 c^4,\qquad v_g = \frac{c^2\mathcal{P}}{\mathcal{E}},\qquad \frac{\mathcal{E}}{\mathcal{M}c^2} = \frac{\sin\varepsilon}{\sin\theta} = \frac{1}{D_{\mathrm{SR}}},$$
  während die kanonischen Größen $E = \hbar\varepsilon/\tau$, $p = \hbar q/a$, $m = \hbar\theta/(c^2\tau)$ strikt größer sind ($\mathcal{E}<E, \mathcal{P}<p, \mathcal{M}<m$ auf $(0,\frac{\pi}{2})^2$) und bei $q=\frac{\pi}{2}$ exakt $E^2 - c^2 p^2 = 0 \ne m^2 c^4$ liefern.

## 7. Integrierte mitbewegte Phase und unitäre Konjugation ([ComovingPhaseAndSymmetry.lean](ComovingPhaseAndSymmetry.lean))

- **Niederenergiezweig und glatte Fortsetzung über $\theta = 0$** ([`abs_beta_lt_cos_iff`](ComovingPhaseAndSymmetry.lean#L78), [`qStar_and_eps_identity`](ComovingPhaseAndSymmetry.lean#L128), [`hasDerivAt_comovingPhaseSmooth`](ComovingPhaseAndSymmetry.lean#L172), [`hasDerivAt_comovingPhase`](ComovingPhaseAndSymmetry.lean#L240)): Mit $u=\gamma\beta$ und $q_*(\theta,\beta)=\arcsin(u\tan\theta)$ gilt $|\beta|<\cos\theta \iff |u\tan\theta|<1 \iff \gamma\sin\theta<1$. Während $\varepsilon(\theta,q_*)=\arccos(\cos\theta\cos q_*)\ge 0$ bei $\theta=0$ eine echte Spitze besitzt, stimmt es auf $0\le\theta<\frac{\pi}{2}$ mit der durch $\theta=0$ glatten Funktion $\arcsin(\gamma\sin\theta)$ überein.
- **Exakte FTC-Integration und Drei-Uhren-Vergleich** ([`comovingPhase_integral`](ComovingPhaseAndSymmetry.lean#L257), [`comovingPhase_three_clock_comparison`](ComovingPhaseAndSymmetry.lean#L305)):
  $$\mathcal{L}(\theta,\beta) = \varepsilon(\theta,q_*) - \beta q_* = \frac{1}{\gamma}\int_0^\theta \sqrt{1 - u^2\tan^2 s}\,ds,$$
  mit nicht-asymptotischer Hierarchie ($u^2\tan^2\theta \le 1$)
  $$\frac{D_{\text{gap}}}{D_{\mathrm{SR}}} \le 1 - \frac{u^2}{2}\theta^2, \qquad \frac{\mathcal{L}(\theta,\beta)}{\theta/\gamma} \le 1 - \frac{u^2}{6}\theta^2, \qquad \frac{D_{\text{Strom}}}{D_{\mathrm{SR}}} = 1$$
  sowie den exakten Integralkoeffizienten 4. Ordnung $-\frac{u^2}{6}$ und $-\left(\frac{u^2}{15}+\frac{u^4}{40}\right)$.
- **Operatorordnung und Invarianz der Massenkopplung** ([`S_half_unitary`](ComovingPhaseAndSymmetry.lean#L491), [`U_sym_unitary_conj`](ComovingPhaseAndSymmetry.lean#L512), [`M_sym_eq_rotated_pauli`](ComovingPhaseAndSymmetry.lean#L534), [`U_sym_eigenstate_bloch_and_mass_invariance`](ComovingPhaseAndSymmetry.lean#L566)):
  Unter der unitären Transformation $S_{\text{half}} = \operatorname{diag}(e^{-iq/2}, e^{+iq/2})$ geht der Walk-Schritt in die symmetrische Ordnung $U_{\text{sym}} = S_{\text{half}}^\dagger U_{\text{phys}} S_{\text{half}}$ über. Am konjugierten Eigenzustand $v_{\text{sym}} = S_{\text{half}}^\dagger v_+$ bleiben Quasienergie $e^{-i\varepsilon}$, $\langle\sigma_z\rangle_{\text{sym}}=\beta_g$ und $D_{\text{Strom}}=D_{\mathrm{SR}}$ exakt erhalten, der transversale Bloch-Vektor dreht sich sauber auf $(\langle\sigma_x\rangle_{\text{sym}}, \langle\sigma_y\rangle_{\text{sym}}) = (D_{\mathrm{SR}}, 0)$ — **aber** der mitkonjugierte Massenoperator $M_{\text{sym}} = S_{\text{half}}^\dagger \sigma_x S_{\text{half}} = \cos q\,\sigma_x - \sin q\,\sigma_y$ behält exakt denselben Erwartungswert $\langle M_{\text{sym}}\rangle_{\text{sym}} = D_{\text{gap}} = D_{\mathrm{SR}}\cos q$.

## Explizite Grenzen

1. Die Sätze charakterisieren exakt den archivierten homogenen Referenzwalk, allgemeine $2\times 2$-Bloch-Dichtematrizen, stationäre Metrikfaktorisierungen und die bedingte Arbeits-Energie-Dynamik.
2. Sie leiten **nicht** aus SSZ-Postulaten ab: eine physikalische Gitterweite $a$, die Metrikfunktionen $(A, B, \varpi)$, die Zustandsreinheit $\operatorname{Tr}(\rho^2)=1$ oder die Arbeits-Energie-Relation $dE = v\,dp$.
3. Sie entscheiden **nicht**, welcher der formal getrennten Uhrenmechanismen ($D_{\text{Strom}}$, $D_\perp$, $D_{\text{gap}}$ oder $\mathcal{L}/\theta$) durch eine konkrete materielle Uhr realisiert wird.
