# V26 — Dynamische reziproke Frequenzrekonstruktion (algebraischer Kern)

**Lean-Modul:** [`DynamicReciprocalFrequencyReconstruction.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean)  
**Compile-Log:** [`DynamicReciprocalFrequencyReconstruction.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.compile.log)  
**Namensraum:** `SSZ.V26.Freq`  
**Status:** `41/41` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`); alle 12 Dossier-Module frisch mitkompiliert (Exit 0).

## Inhalt

Frequenzperspektive der Euler–Sagnac-Rekonstruktion: statt aus Tick-Anzahlen
(n₊, n₋, Modul `DiscreteSagnacTicks`, Namespace `SSZ.V27`) werden β, γ und D aus
einem reziproken Doppler-Paar f₊, f₋ mit Referenzfrequenz f₀ rekonstruiert.

| Theorem | Aussage |
| :--- | :--- |
| `sqrt_fPlus_fMinus` | Aus der Produktidentität folgt `√(f₊·f₋) = f₀`. |
| `betaRec_lt_one`, `neg_one_lt_betaRec` | Strikte Subluminalität `−1 < β < 1` aus der Positivität der Frequenzen. |
| `gammaRec_eq_div`, `dRec_eq_div` | Vereinfachte Formen `γ = (f₊+f₋)/(2f₀)`, `D = 2f₀/(f₊+f₋)`. |
| `dRec_eq_inv_gammaRec` | Reziprozität `D = 1/γ`. |
| `betaRec_sq_add_dRec_sq` | Einheitskreisidentität in Frequenzform `β² + D² = 1`. |
| `one_le_gammaRec` | `γ ≥ 1` (AM-GM auf f₊, f₋). |
| `ratio_eq` | `(1+β)/(1−β) = f₊/f₋`. |
| `artanh_betaRec`, `betaRec_eq_tanh_rapidity` | Rapidität `η = ½·log(f₊/f₋) = artanh β`, also `β = tanh η`. |
| `dRec_eq_sqrt_one_sub_betaRec_sq`, `gammaRec_eq_cosh_rapidity` | `D = √(1−β²)` und `γ = cosh η`. |
| `betaRec_ofRatio`, `gammaRec_ofRatio`, `rapidityRec_ofRatio` | Konstruktive Instanz `f₊ = f₀·u`, `f₋ = f₀/u`: `β = (u²−1)/(u²+1)`, `γ = (u²+1)/(2u)`, `η = log u`. |
| `betaRec_ofTicks`, `dRec_ofTicks`, `gammaRec_ofTicks` | **Brücke zur diskreten Rekonstruktion:** mit `u = √(n₊/n₋)` reproduziert die Frequenz-Rekonstruktion exakt `SSZ.V27.tickBeta`, `tickD`, `tickGamma`. |
| `tickProperTime_eq_meanTime_div_tickGamma` | Eigenzeitrekonstruktion `τ̃ = √(n₊·n₋)/f₀ = t̃/γ` mit `t̃ = (n₊+n₋)/(2f₀)`. |
| `tickPhase_eq_f0_mul_tickProperTime` | Phasenrekonstruktion `J̃ = √(n₊·n₋) = f₀·τ̃`. |
| `gammaRec_mul_tickProperTime_eq_tickMeanTime` | Kombiniert: `γ·τ̃ = t̃` mit dem frequenzrekonstruierten γ. |

Zahlenbeispiel (als `example`-Blöcke im Modul): n₊ = 16, n₋ = 4, f₀ = 10 Hz ergibt
β = 3/5, γ = 5/4, t̃ = 1 s, τ̃ = 4/5 s, J̃ = 8.

## Dynamik-Erweiterung (zeitabhängige Frequenzen)

| Theorem | Aussage |
| :--- | :--- |
| `DynRecipDoppler`, `atTime`, `betaDyn`/`gammaDyn`/`dDyn`/`rapidityDyn` | Zeitabhängiges Doppler-Paar; punktweise gelten alle Kern-Identitäten (`β(t) = tanh η(t)`, `γ(t) = cosh η(t)`, `D(t) = 1/γ(t)`). |
| `hasDerivAt_betaDyn` | Quotientenregel: `dβ/dt = 2·(f₋·ḟ₊ − f₊·ḟ₋)/(f₊+f₋)²` (HasDerivAt-Hypothesen). |
| `hasDerivAt_coordAccel` | Koordinatenbeschleunigung `a = c·dβ/dt`. |
| `hasDerivAt_rapidityDyn` | `η̇ = ½·(ḟ₊/f₊ − ḟ₋/f₋)`. |
| `sech`, `sech_sq_eq_one_sub_tanh_sq`, `hasDerivAt_tanh_chain` | `sech = 1/cosh`, `sech² = 1 − tanh²`, Kettenregel `d/dt tanh(f(t)) = sech²·f'`. |
| `hasDerivAt_betaDyn_sech`, `hasDerivAt_coordAccel_sech` | Rapiditätsform: `dβ/dt = sech²η·η̇`, `a = c·sech²η·η̇`. |
| `properTimeIntegrand_eq`, `properTimeIntegrand_eq_inv_gammaDyn` | Eigenzeitintegrand `= 2f₀/(f₊+f₋) = 1/γ(t)`. |
| `integral_properTime_eq` | `τ = ∫_a^b dRec dt = ∫_a^b 2f₀/(f₊+f₋) dt` (Integranden-Gleichheit, kein Grenzwert-Verdrehen). |

## Methodische Einordnung (verbindlich)

- Die reziproke Doppler-Beziehung `f₊ · f₋ = f₀²` ist eine **Hypothese** der Struktur
  `RecipDoppler` (analog zum Leibniz-Axiom der Struktur `TotDeriv`), **keine** aus der
  Physik abgeleitete Aussage. Aus diesem Modul folgt **keine** unabhängige
  physikalische Uhrenselektion.
- Die Messanordnung (Synchronisation, Signalrichtung, Signallaufzeit) und die Frage,
  ob gemessene Doppler-Frequenzen mit gezählten Traversal-Zeiten gleichgesetzt werden
  dürfen, bleiben außerhalb dieses Moduls.
- Differenzierbarkeit wird in der Dynamik-Erweiterung als `HasDerivAt`-Hypothese
  getragen; die physikalische Interpretation (Messanordnung, Uhrenselektion,
  Signallaufzeit) bleibt außerhalb.
- **Weiter offen:** die Konvergenz der diskreten Approximation.
