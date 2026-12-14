# Unabhängigkeits- und Axiom-Audit (Phase II)

## 1. Axiom-Audit aller neuen und bestehenden RH-Module
Alle RH-Module unter `forschung/riemann/prim-inversion/`, `forschung/riemann/xi/` und `eigen/riemann/replay/src/` werden im strengen Replay (`forschung/replay.py`) mit `-DwarningAsError=true` kompiliert, mittels `leanexport` exportiert und durch `nanoda_bin` unabhängig nachgerechnet.

Zugelassene Axiome:
- `propext`
- `Classical.choice`
- `Quot.sound`

Ausgeschlossen:
- Kein `sorry`, kein `sorryAx`
- Keine eigenen `axiom`-Deklarationen
- Keine Zirkularität über `Mathlib.RiemannHypothesis` oder `GRH`

## 2. Abgrenzung gegenüber Alpöge–Sernau (`third-party/alpoge-sernau-20261125/`)
- Kein Modul der eigenen RH-Beweiskette importiert Dateien aus `third-party/alpoge-sernau-20261125/`.
- Die eigene Forschung nutzt **keine** iterierten automorphen Theta-Lifts, Shimura-/Hermiteschen Räume oder CM-Gitter, sondern arbeitet direkt mit:
  1. dem Volterra-Zustandsmatching (`TraceCriterion.lean`, `RHXiSeam.lean`),
  2. der positiven Primzahlinversion & kubikfreien `μ∗μ`-Arithmetik (`MuMuCoefficients.lean`, `GcdRearrange.lean`, `EulerTransfer.lean`),
  3. dem Primzahlphasen-Torus & der exakten Fourier-Brücke (`ModularPhaseMod9.lean`, `TorusMoebiusMellin.lean`, `DirectedCorrelationAndTorus.lean`),
  4. der Mellin-Landau-Brücke & dem Off-Axis-Energiedetektor (`LandauMellinBridge.lean`, `DirectedCorrelationAndTorus.lean`).
- Historische Provenienz: `Riemann-Zeta-Zero-Finding-Suite` (10.10.2025) und `RH_PROOF_CANDIDATE_COMPLETE.md` (07.08.2026) dokumentieren die frühere eigenständige Volterra-Route vor der Veröffentlichung von Alpöge–Claude (20.11.2026).
