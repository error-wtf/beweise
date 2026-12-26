# Revision 11 — B2: Concrete Injective PTATG Graph Lift & Quadratic Prime Channels

Konkrete Erweiterung von **Revision 11 (B1)** (`2a26d12`, direkter `.olean`-Import ohne redundante Neuformalisierung):
Konstruktion des injektiven Graph-Lift-Operators `A_d(t) = (I_r, t I_r, …, t I_r)^T`, exakte minimale Indexkosten
mittels Bézout-Linksinverser, vollständige lokale/globale Volumenbilanz sowie Charakterisierung der inerten vs.
zerfallenden Primzahlkanäle für `d ≡ 9239 [MOD 18480]`.

**Scope & Status:** Vollständig in Lean 4 (`v4.35.0-rc4`, Mathlib + B1, `-DwarningAsError=true`) formalisiert.
**Kein** RH-Beweis, **kein** Beweis des inert-prime Gewinns (`E3`) für einen eigenen Lift — im Gegenteil: B2
beweist exakt, dass diese rationale quadratische Graph-Lift-Klasse an inerten Primzahlen (`(p/d) = -1`) **keinen**
primitiven Normgewinn liefert. Dies ist eine Aussage über **diese** Lift-Klasse, kein allgemeiner Unmöglichkeitssatz
für alle PTATG-Konstruktionen.

## Module (2 Lean-Dateien, 30 öffentliche Theoreme, 78 geprüfte `GreenV11.B2`-Konstanten)

| Modul | Öff. Theoreme | Inhalt |
| --- | ---: | --- |
| `GraphLiftPrimitive.lean` | 21 | `graphBlock`, `graphBlock_injective`, `gramMat_graphBlock`, `volumeZ_graphBlock`, `graphChain` (via B1 `chainKron`), `volumeZ_graphChain`, `primChain`/`leftInvChain` (`L_ξ * P_ξ = I_D` per Bézout für `d ≥ 1`), `volumeZ_graphChain_prim`, `isPIntegral_graphChain_mul_iff`, `min_index_cost_ge`, `min_index_cost_achieved`, `local_volume_balance_eq`, `global_volume_balance_eq`, `global_volume_balance_nonneg` |
| `QuadraticPrimeChannels.lean` | 9 | `mod_four_eq_three_of_mod_18480`, `legendreSym_neg_d_eq` (`(-d/p) = (p/d)`), `inert_not_dvd_quad_norm`, `inert_padicValRat_chainN_eq_zero`, `inert_local_balance_eq_const`, `split_exists_pow_dvd_norm` (Hensel/Newton), `split_finset_simultaneous_pow_dvd` (CRT), `producer_weight_inert`, `producer_weight_split` |

Ergänzende Analyse:
- [`E1_E2_E3_AND_HYBRID_AUDIT.md`](E1_E2_E3_AND_HYBRID_AUDIT.md): Quellenaudit von `grh-lean@72fead1` (exakte Fundorte von E1–E3, Herkunft des inert-prime Gewinns über `KatzDivisibility` / `FormalParameter` / `LiveSum.forcedPart` / `HeckeValueHeight`, sowie Korrektur des Hybrid-Theoremnamens `eventually_primeError_le_rpow` in `src/New/Main.lean:149` und Hinweis auf die Toolchain-Differenz `v4.35.0` vs. `v4.35.0-rc4`).

## Verifikation

```bash
bash docs/rh-green-v11-b2/verify.sh
```

- `AXIOM_ENTRIES=30 BAD=0 ALL_CONSTANTS=78 AXIOM_BAD=0 DEP_BAD=0` (ausschließlich `[propext, Classical.choice, Quot.sound]`, null Abhängigkeiten von `GreenV5..V10`, `RH`, `New`, `RiemannHypothesis`).
- `leanchecker` `2/2` Exit `0` (**Replay-only**, `nanoda` ist lokal nicht installiert).
- `verify_b2.py` (`certificate_b2.json`, SHA-256 `aa38098e7d334a2980ab02626b9eb317a45d97cf4082c90dda8872d58d7e7b78`, `globalBalanceErr = 0.0`, `94` ungerade Primzahlen `< 500`, `inertPrimes = [19, 23, 29, 31, 41]`, `splitPrimes = [3, 5, 7]`, Hensel-Ordnung `5`, simultaner CRT-Zeuge `a = 12574888096`).

## Offene Probleme

- **E1–E3 eigenständig:** Rekonstruktion eines eigenen Lifts mit `p`-adischer CM-/Formalgruppen-Teilbarkeit an inerten Primzahlen (`forcedPart`/`dirCost`) und gemeinsamer Norm-, Rang-, Ganzheits- und Indexkontrolle.
- **Hybrid-Adapter:** Nicht kompiliert (`grh-lean@72fead1` nutzt `v4.35.0` ohne lokale Oleans; lokal liegt `v4.35.0-rc4`).
- **RH:** Weiterhin **streng offen**.
- **Unabhängige Replays:** Stehen für `ea3069c` (Rev 9 Cert-Fix), `2a26d12` (B1) und diesen B2-Commit noch aus.
