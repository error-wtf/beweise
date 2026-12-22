# V27 — Nichtstationäre 3D-Rotation, Euler-, Coriolis- und Zentrifugalterme & Born-Metrik

**Lean-Modul:** [`NonStationaryRotation.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/NonStationaryRotation.lean)  
**Compile-Log:** [`NonStationaryRotation.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/NonStationaryRotation.compile.log)  
**Namensraum:** `SSZ.V26.NonStationary`  
**Status:** `17/17` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Bewiesene Ergebnisse

1. **Dreidimensionale Vektoralgebra (`dot3_cross3_left`, `dot3_cross3_right`, `cross3_anticomm`, `dot3_cross3_cyclic`, `bac_cab`, `dot3_centrifugal`):**
   Exakte Kreuzprodukt-Identitäten einschließlich $\boldsymbol\omega \times (\boldsymbol\omega \times \mathbf r) = (\boldsymbol\omega \cdot \mathbf r)\boldsymbol\omega - \|\boldsymbol\omega\|^2\mathbf r$ und $\mathbf r \cdot (\boldsymbol\omega \times (\boldsymbol\omega \times \mathbf r)) = -\|\boldsymbol\omega \times \mathbf r\|^2$.
2. **Nichtstationäres Transporttheorem (`hasDerivAt_matVec`, `inertialVel_eq`, `inertialAcc_eq`):**
   Für jede zeitabhängige 3D-Rotationsmatrix $Q(t)$ mit $Q'(t)\mathbf e_k = Q(t)(\boldsymbol\omega(t)\times \mathbf e_k)$ und jede zweifach differenzierbare Bahn $\mathbf r(t)$ gilt exakt:
   $$\frac{d}{dt}(Q\mathbf r) = Q(\mathbf r' + \boldsymbol\omega \times \mathbf r),$$
   $$\frac{d^2}{dt^2}(Q\mathbf r) = Q\bigl(\mathbf r'' + \underbrace{\boldsymbol\omega' \times \mathbf r}_{\text{Euler}} + \underbrace{2\boldsymbol\omega \times \mathbf r'}_{\text{Coriolis}} + \underbrace{\boldsymbol\omega \times (\boldsymbol\omega \times \mathbf r)}_{\text{Zentrifugal}}\bigr).$$
3. **Leistungs- und Potenzialidentitäten:**
   - **`coriolis_power_zero`**: $\mathbf v \cdot (2\boldsymbol\omega \times \mathbf v) = 0$.
   - **`euler_power_eq_angular_momentum`**: $\mathbf v \cdot (\boldsymbol\omega' \times \mathbf r) = \boldsymbol\omega' \cdot (\mathbf r \times \mathbf v)$.
   - **`centrifugal_potential_hasDerivAt`**: $\frac{d}{dt}\bigl(-\frac12\|\boldsymbol\omega \times \mathbf r(t)\|^2\bigr) = \mathbf r'(t) \cdot (\boldsymbol\omega \times (\boldsymbol\omega \times \mathbf r(t)))$ für festes $\boldsymbol\omega$.
4. **Ebene Born–Langevin-Metrik & instantaner Sagnac-Effekt:**
   - **`born_metric_det_2d`**: $g_{tt} g_{\varphi\varphi} - g_{t\varphi}^2 = -R^2$ (unabhängig von $\omega$).
   - **`born_null_sagnac_dt`**: Für $|\omega R| < c$ lösen $dt_\pm = R / (c \mp \omega R)$ die Nullbedingung $ds^2 = 0$ auf dem Ring $r = R, z = 0$ exakt und ergeben $\Delta t_{\mathrm{Sagnac}} = 2\pi(dt_+ - dt_-) = 4\pi \omega R^2 / (c^2 - \omega^2 R^2)$.
   - **`born_clock_rate_eq_D`**: Ruhende Ringuhr $d\tau / dt = \sqrt{g_{tt}} = \sqrt{1 - (\omega R / c)^2}$.
   - **`sagnac_phase_rate_nonstationary`**: $\frac{d}{dt}\bigl(\frac{4\pi A}{c\lambda}\omega(t)\bigr) = \frac{4\pi A}{c\lambda}\omega'(t)$.

## Ehrlicher Status

Die kinematische und metrische Born–Langevin-Basis nichtstationärer 3D-Rotationen ist formal geschlossen. Die unabhängige physikalische Selektion von $D_{\mathrm{in}} = \operatorname{sech}\eta$, die physikalische Bedeutung von $\tau, N, m$, eine gemeinsame dynamische 3D-Raumzeitmetrik jenseits der Born-Referenz sowie empirische Prüfungen bleiben weiterhin **offen**.
