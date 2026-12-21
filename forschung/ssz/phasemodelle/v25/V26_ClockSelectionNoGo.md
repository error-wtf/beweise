# V26: `ClockSelectionNoGo` — Nicht-Eindeutigkeit von `sech η` aus bloßen Symmetrien

- **Lean-Datei:** [`beweisversuche/V26_SagnacClosure/ClockSelectionNoGo.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/ClockSelectionNoGo.lean)
- **Axiom-/Compile-Protokoll:** [`ClockSelectionNoGo.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/ClockSelectionNoGo.compile.log)
- **Prüfstand:** **8/8 Sätze** mit Lean 4 `v4.35.0-rc4`, `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich `[propext, Classical.choice, Quot.sound]`. *(Außerhalb des zentralen Voll-Replays.)*

## Bewiesene Sätze

Für die Gegenfamilie $D_\lambda(\eta) = \operatorname{sech}\eta \cdot \exp(-\lambda\tanh^4\eta)$ ($\lambda \ge 0$):
- `Dlam_zero_param`: $D_0(\eta) = \operatorname{sech}\eta$.
- `Dlam_at_zero`: $D_\lambda(0) = 1$ (Ruhenormierung).
- `Dlam_pos`: $0 < D_\lambda(\eta)$ (strikte Positivität).
- `Dlam_even`: $D_\lambda(-\eta) = D_\lambda(\eta)$ (gerade Symmetrie).
- `Dlam_le_sech` & `Dlam_strictly_lt_sech`: für $\lambda > 0$, $\eta \neq 0$ gilt $D_\lambda(\eta) < \operatorname{sech}\eta$.
- `Dlam_tendsto_zero`: $D_\lambda(\eta) \to 0$ für $\eta \to \infty$.
- **`Dlam_ne_sech`:** Für jedes $\lambda > 0$ ist $D_\lambda \neq \operatorname{sech}$.

## Bedeutung für V26
Ruhenormierung, Positivität, gerade Symmetrie und Verschwinden bei $\eta \to \infty$ genügen allein **nicht**, um $D_{\mathrm{in}}(\eta) = \operatorname{sech}\eta$ eindeutig zu selektieren. Es ist ein unabhängiges zusätzliches Selektionsprinzip erforderlich.
