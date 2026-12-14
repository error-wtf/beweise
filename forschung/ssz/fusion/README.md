# SSZ-Fusion — Tetraedrische Momentenhierarchie, Uhren-Kovarianz & No-Go-Resultate

Dieser Forschungszweig ist **strikt von Carmens ursprünglichem SSZ-Kern getrennt** ([`forschung/ssz/originale/`](../originale/README.md), [`forschung/ssz/carmen-core/`](../carmen-core/README.md)). Er untersucht mathematisch präzise, welche geometrischen Momenteneigenschaften, Zeitreparametrisierungs-Effekte und quantenmechanischen Grenzen aus segmentierten Zustands- und Richtungsstrukturen folgen — einschließlich expliziter **No-Go-Sätze**.

**Prüfstatus (Voll-Replay vom 14.12.2026, Commit `cf0e4ba`):**
- Gruppe `SSZ-Fusion` in [`forschung/module.json`](../../module.json)
- `1` Modul ([`TetrahedralMomentsAndClocks.lean`](TetrahedralMomentsAndClocks.lean)), `13` `#print axioms`-Deklarationen, `31` Replay-Theoreme, `31` Nanoda-Nachrechnungen, `-DwarningAsError=true`, nur `[propext, Classical.choice, Quot.sound]`.

---

## 1. Bewiesene Sätze in [`TetrahedralMomentsAndClocks.lean`](TetrahedralMomentsAndClocks.lean)

### A. Tetraedrische Momentenhierarchie & 14-Punkte-Quadratur (`F09`–`F12`, `F29`)

| ID | Lean-Satz | Bewiesene Aussage |
|---|---|---|
| `F09a` | `SSZ.Fusion.tet_first_moment_zero` | $\sum_{a=1}^4 n_{a,i} = 0$ für die vier normierten tetraedrischen Richtungen $n_a = \frac{1}{\sqrt{3}}(\pm 1, \pm 1, \pm 1)$ |
| `F09` | `SSZ.Fusion.tet_second_moment_iso` | $\frac{1}{4}\sum_{a=1}^4 n_{a,i} n_{a,j} = \frac{1}{3}\delta_{ij}$ (exakte Isotropie 2. Ordnung) |
| `F10` | `SSZ.Fusion.tet_third_moment_nonzero` | **No-Go:** $\frac{1}{4}\sum_{a=1}^4 n_{a,0} n_{a,1} n_{a,2} = \frac{1}{3\sqrt{3}} \neq 0$ (Tetraeder ist nicht in allen Momenten isotrop) |
| `F11` | `SSZ.Fusion.antipodal_odd_moments_zero` | Antipodale Symmetrisierung $\mathcal{C} = \{\pm n_a\}$ (8 kubische Richtungen) tilgt alle ungeraden Monomialmomente ($p+q+r$ ungerade) |
| — | `SSZ.Fusion.tet_fourth_moment_defect` | $\langle x^4 \rangle_{\mathrm{Tet}} = \frac{1}{9}$, Defekt zur Kugel: $\frac{1}{5} - \frac{1}{9} = \frac{4}{45}$ |
| `F12` | `SSZ.Fusion.lebedev14_fourth_moments` | Gewichtete Kombination aus 6 axialen ($\alpha = \frac{2}{5}$) und 8 kubischen ($\frac{3}{5}$) Richtungen reproduziert exakt $\langle x^4 \rangle = \frac{1}{5}$ und $\langle x^2 y^2 \rangle = \frac{1}{15}$ |
| `F29` | `SSZ.Fusion.lebedev14_sixth_moment_defect` | Sechstes Moment der 14-Punkte-Quadratur: $\langle x^6 \rangle_{14} = \frac{7}{45}$, Defekt zur Kugel: $\frac{7}{45} - \frac{1}{7} = \frac{4}{315}$ |

### B. Segmentierung, Kovarianz & No-Go-Resultate (`F04`, `F18`, `F24`, `F26`, `F33`, `F35`)

| ID | Lean-Satz | Bewiesene Aussage |
|---|---|---|
| `F04` | `SSZ.Fusion.segmentation_log_additive` | $\frac{1}{(1+\xi_{\mathrm{in}})(1+\xi_{\mathrm{out}})} = \exp\bigl(-(\log(1+\xi_{\mathrm{in}}) + \log(1+\xi_{\mathrm{out}}))\bigr)$ für $\xi_{\mathrm{in}}, \xi_{\mathrm{out}} > -1$ |
| `F18` | `SSZ.Fusion.torus_winding_clock_invariant` | **No-Go:** Unter gemeinsamer positiver Uhrenrate $D \neq 0$ kürzt sich $D$ im Windungsverhältnis $\frac{D\omega_1}{D\omega_2} = \frac{\omega_1}{\omega_2}$ exakt heraus |
| `F24` | `SSZ.Fusion.clock_covariance_identity` | Exakte Kovarianzidentität $\frac{\mathbb{E}[AW]}{\mathbb{E}[W]} - \mathbb{E}[A] = \frac{\mathrm{Cov}(A,W)}{\mathbb{E}[W]}$ für endliche normierte Gewichte |
| `F35` | `SSZ.Fusion.clock_constant_mean_invariant` | Bei konstanter Uhrenrate $W = c \neq 0$ bleibt jeder normierte Erwartungswert invariant |
| `F26` | `SSZ.Fusion.inner_outer_covariance_split` | $\mathrm{Cov}(A, (1+\xi_{\mathrm{in}})(1+\xi_{\mathrm{out}})) = \mathrm{Cov}(A,\xi_{\mathrm{in}}) + \mathrm{Cov}(A,\xi_{\mathrm{out}}) + \mathrm{Cov}(A,\xi_{\mathrm{in}}\xi_{\mathrm{out}})$ |
| `F33` | `SSZ.Fusion.purity_energy_independence` | **No-Go:** Zwei reine Zustände $\rho_0 = \mathrm{diag}(1,0)$, $\rho_1 = \mathrm{diag}(0,1)$ erfüllen $\mathrm{Tr}(\rho_0^2)=\mathrm{Tr}(\rho_1^2)=1$, aber $\mathrm{Tr}(\rho_0 H) \neq \mathrm{Tr}(\rho_1 H)$ für $E_0 \neq E_1$ |

---

## 2. Abgrenzung & offene Verpflichtungen

- **Keine physikalische Behauptung über reale Kernkräfte oder Fusionsreaktoren:** Die Sätze in `SSZ-Fusion` sind reine mathematische Struktur- und No-Go-Aussagen.
- **Weiterhin offen:**
  - `F01`–`F03`: Anbindung an die `M1`-Superadditivität ($B(Q+P) > B(Q)+B(P)$) und Monotonie-No-Go für die direkte Identifikation von $Q$ mit der Nukleonenzahl.
  - `F19`–`F23`, `F31`, `F32`: Analytische Maßtransformationen, schwache Konvergenz vs. Momentenkonvergenz und Wasserstein-$W_2$-Tensorabschätzungen.
