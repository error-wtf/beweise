# Verschiebungsinvarianz und Nichtverschwinden der Materie (M1)

Stand: 13. Dezember 2026 (UTC, gemessen). Herleitung: ZCode im Auftrag von Lino und Carmen Casu.
Zugehörige Formalisierung (kernelgeprüft, nur Standardaxiome `propext`, `Classical.choice`, `Quot.sound`;
kein `sorry`, keine neuen Axiome):

| Modul | Inhalt | Sätze |
|---|---|---|
| `korrektur/M1Verschiebung.lean` | Translationssinvarianz von Integralen, Integrabilität und L^p auf `Space = Fin 3 → ℝ` | 6 |
| `korrektur/M1SchwachVerschiebung.lean` | Verschiebungsinvarianz der schwachen Gradientenrelation (`weakGradient_comp_add_right`) | 9 |
| `korrektur/M1Nichtverschwunden.lean` | Markov-Chebyshev für die Materiedichte; Nichtverschwinden (T08 Schritt A) | 2 |

## 0. Warum diese drei Module

Die offenen Ziele T01/T03/T04/T05/T07/T08/T09 reduzieren alle auf denselben klassischen
Kompaktheitsbeweis: Lions-Kompaktheit auf ℝ³ (RelKompaktheit der Sobolev-Einbettung,
Tightness/Konzentrations-Kompaktheit, gemeinsame Verschiebung, schwere Unterhalbstetigkeit,
starker Normschluss). Die gepinnte Mathlib (2da3ab0a) enthält **keine** RelKompaktheit der
Sobolev-Einbettung, keine Tightness-Aussage und keine Lions-Dichotomie — das sind eigene
Forschungsverpflichtungen (siehe `M1_T08_Kompaktheitsstrasse.md`, Schritte S1–S5, außerhalb
dieses Repos unter `.local/share/ssz-abdeckung`). Die hier bewiesenen Sätze sind die ersten
ehrlichen, kernelgeprüften Bausteine dieser Straße: die Verschiebungsinvarianz (damit
Energiefunktionale translationsinvariant sind und Kompaktheitsziele eine verschobene Folge gegen
einen festen Grenzwert messen können) und das Nichtverschwinden der Materie (Schritt A der
T08-Kompaktheitsstraße).

## 1. Befund: die Variablensubstitution ist bedingungslos

Der zentrale technische Punkt, der earlieren Fehleinschätzungen zugrunde lag: In der gepinnten
Mathlib trägt `MeasurePreserving.integral_comp` **keine** Integrierbarkeitshypothese. Die Behauptung

```lean
MeasurePreserving.integral_comp : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν
```

gilt für jedeabbildung `f` und **jede** Funktion `g`; wenn `g` nicht integrierbar ist, sind beide
Seiten gleich `0` (das Bochner-Integral ist totalisiert). Damit ist die Verschiebungsinvarianz
keine Research-Hürde, sondern eine direkte Konsequenz aus `measurePreserving_add_right` /
`measurePreserving_sub_right` und `measurableEmbedding_addRight` / `measurableEmbedding_subRight`
(Mathlib, `to_additive` aus `measurePreserving_mul_right`).

Die frühere Annahme, es werde eine `Integrable`-Hypothese verlangt, stammte aus dem eigenen
Wrapper `integral_comp_add_right` in `M1Verschiebung`, dessen Binder `_hF` unbenutzt ist. Die
Unabhängigkeit von der Integrierbarkeit ist hier bewusst durch `cv_add_right` / `cv_sub_right`
(beide ohne Integrierbarkeitsvoraussetzung) festgehalten.

## 2. `M1Verschiebung` — 6 Sätze

Alle über `measurePreserving_add_right`/`_sub_right` und `measurableEmbedding_addRight`/`_subRight`:

- `integral_comp_add_right`, `integral_comp_sub_right`: `∫ x, F (x ± a) = ∫ x, F x`.
- `integrable_comp_add_right`, `integrable_comp_sub_right`: Integrierbarkeit ist translationinvariant.
- `memLp_comp_add_right`, `memLp_comp_sub_right`: L^p-Mitgliedschaft ist translationinvariant.

## 3. `M1SchwachVerschiebung` — 9 Sätze

- `hasCompactSupport_comp_add_right`, `hasCompactSupport_comp_sub_right`: kompakter Träger bleibt kompakt.
- `contDiff_comp_add_right`, `contDiff_comp_sub_right`: `C^∞` ist translationinvariant.
- `cv_add_right`, `cv_sub_right`: bedingungslose Variablensubstitution (siehe Abschnitt 1).
- `fderiv_trans_sub`, `fderiv_trans_add`: Kettenregel für `fderiv` der verschobenen Testfunktion
  (`fderiv ℝ (test ∘ (· ∓ a)) x = fderiv ℝ test (x ∓ a)`), über `hasFDerivAt_id.sub_const`/`.add_const`,
  `.hasFDerivAt.comp` und `.congr_fderiv`.
- **`weakGradient_comp_add_right`**: `WeakGradient f g → WeakGradient (f ∘ (+a)) (g ∘ (+a))`.
  Beweis: die definierende Relation von `WeakGradient` wird auf die verschobene Testfunktion
  `x ↦ test (x - a)` angewendet; dann Variablensubstitution `x ↦ x + a` in beiden Integralen und
  die fderiv-Kettenregel. Damit ist die schwache Gradientenrelation translationsinvariant.

## 4. `M1Nichtverschwunden` — 2 Sätze (T08 Schritt A)

- `chebyshev_markov_rho2`: Markov-Chebyshev für die Materiedichte `rho2 s = density² = |f|⁴`.
  Ist `rho2 s` integrierbar mit nichtnegativen Werten, so gilt für jedes `0 < ε`:
  `ε • μ {x | ε ≤ rho2 s x} ≤ ∫ rho2 s`. Beweis über die `ofReal`-Brücke
  (`ofReal_integral_eq_lintegral_ofReal`), `setLIntegral_const`, `lintegral_mono_ae` (mit
  `ae_restrict_mem₀`), `lintegral_mono_set` und `setLIntegral_univ`. Die Superlevel-Menge ist
  null-messbar als Präimage unter der stark messbaren `rho2 s` (`AEMeasurable.nullMeasurableSet_preimage`).
- `nichtverschwunden`: aus der positiven globalen L⁴-Untergrenze `minimizing_rho2_gap`
  (∫ rho2 ≥ δ für minimierende Folgen kleiner Ladung) folgt via Markov, dass die Superlevel-Mengen
  der Materiedichte für hinreichend kleine Ladung endliches, positives Maß tragen — die Materie
  verschwindet nicht. Das ist der erste ehrliche Baustein der lokalen Materiekonzentration.

**Grenze.** `nichtverschwunden` ist eine globale Maß-Aussage (Markov-Ungleichung), keine lokale
Kugel-Konzentration. Die volle lokale Konzentration (ChatGPT-Schritt A via Mollifikation), die
gemeinsame Tightness (Schritt B, Diagonalargument) und der starke Normschluss bleiben eigene
Forschungsverpflichtungen und sind **nicht** bewiesen.

## 5. Prüfebenen

| Ebene | Stand |
|---|---|
| Lean-Kernel | Alle 17 Sätze kompilieren mit `-DwarningAsError=true`; `#print axioms` je Satz nur `propext`, `Classical.choice`, `Quot.sound`; 0 `sorryAx`. |
| Axiomaudit | nur die drei erlaubten Standardaxiome, keine deklarierten Axiome. |
| Nanoda | läuft im vollständigen Replay (Lauf 23); Ergebnis in `../PRUEFUNG/` bzw. `forschung/belege/quittung.json`. |
| Semantik | `WeakGradient` in M1 hat Testklasse `ContDiff ℝ ∞` (glatt), nicht analytisch (M0 `⊤`); die Verschiebungsinvarianz ist damit ein echter, nicht-vaküöer Satz. |