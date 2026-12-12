# M1 – T06 (O1): Stufe H-b – Mollifikation, Optimierung, Konstante, Grenzübergang; Hauptsatz und T06

Herleitung: ZCode (im Auftrag von Lino und Carmen Casu). Stand 2026-12-11T22:57:21Z (UTC, gemessen; Prüfstand nachgetragen).
Ebene A (Herleitung) zu den Bausteinen 08–10 des Moduls `korrektur.M1MorreyMixed`
(SHA-256 `867d21d6040d7d1736c784c168cd4829e2024cee5d1c53cc8058bf7b3a1716a2`, 140 Theoreme, 8 Definitionen; Stand bis 22:41Z war `89ed4baa8c737c1f…`, siehe Abschnitt 8)
und zum Modul `korrektur.M1MorreyMixedNichtVakuum` (Baustein 11, SHA-256 `5494ec9e…`, 1 Theorem).
Quellen: `m1/ssz/korrektur/M1MorreyMixed.lean`, Bausteine unter `m1/parts/M1MM_08_hb_moll.lean`,
`M1MM_09_hb_opt.lean`, `M1MM_10_hb_limit.lean`, `M1MM_11_nicht_vakuum.lean`.
Die Stufen R, N Teil 1, H-a und N Teil 2 stehen in `M1_T06_StufeN2_Darstellungsformel.md` (dort Abschnitte 3–4)
und bleiben unverändert gültig.

**Prüfstand (nur Verifiziertes).**
- Ebene 1 (Kernel): Sonde `korrektur/SondeM33` (Bausteine 01–10) ENDE 0 um 21:45:22Z; mit Baustein 11 ENDE 0 um 21:56:50Z.
  Modul `korrektur.M1MorreyMixed` ENDE 0 um 21:46:23Z, Modul `korrektur.M1MorreyMixedNichtVakuum` ENDE 0 um 21:57:36Z
  (`-DwarningAsError=true`, Toolchain `leanprover--lean4---v4.35.0-rc4`).
- Ebene 2 (Axiomaudit): der eigene `#print axioms`-Block des Moduls (139 Zeilen) und, unabhängig davon, die Volldiagnose des
  Prüfwerkzeugs über alle 160 Deklarationen des Moduls (140 erklärte Theoreme und 20 automatisch erzeugte: 3
  Definitionsgleichungen, 15 simp-Hilfslemmata, 2 Beweispflichten von Definitionen): ausnahmslos
  `[propext, Classical.choice, Quot.sound]`, 0 fremde, 0 deklarierte Axiome, 0 Abfragen außerhalb; darunter `morreyMixed`,
  `quartic_positive_infimum`, `four_pi_abs_le_newton`. Der eigene Block führt das apostrophierte `le_of_forall_pos_le_add'`
  nicht (der Zählausdruck `^theorem (\w+)` schneidet das Apostroph ab); die Volldiagnose deckt es ab.
  Das Nichtvakuitätsmodul: 3 Deklarationen, ebenso.
- Ebene 3 (Compile, Diagnose, Leanexport, Nanoda): pruefung-korrektur-2 (18 Module, 21:47:14–21:59:14Z) und
  pruefung-korrektur-4 (19 Module, 22:03:10–22:15:39Z), ausnahmslos STRENG_NANODA; nach der Umbenennung zweier Lemmata
  (Abschnitt 8) erneut pruefung-korrektur-6 (20 Module, 22:42:15–22:57:21Z), ausnahmslos STRENG_NANODA; Zahlen in Abschnitt 7.
- Ebene 5 (Nichtvakuität): `morreyMixed_nicht_vakuum` (Abschnitt 2, Schritt 6), Ebenen 1–3.
- Platzhalter: keine (`sorry`, `admit`, `axiom`, `native_decide` kommen in den Bausteinen 01–11 nicht vor).

## 1. Aussage

Der Zieltyp ist seit P0 unverändert (`korrektur.M1Morrey`, SHA-256 `ba4550ca…`):

```lean
def MorreyMixed (v : Space → ℝ) (g : Fin 3 → Space → ℝ) : Prop :=
  AEStronglyMeasurable v volume → (∀ i, AEStronglyMeasurable (g i) volume) →
    Integrable (fun x => |v x|^6) → Integrable (fun z => gnormSq g z) →
      Integrable (fun z => (gnormSq g z)^2) → WeakGradient v g → ∀ᵐ x ∂volume,
        |v x|^3 ≤ morreyK * Real.sqrt (∫ z, gnormSq g z) * Real.sqrt (∫ z, (gnormSq g z)^2)

theorem morreyMixed : ∀ v g, MorreyMixed v g            -- Baustein 10
theorem quartic_positive_infimum (p : Parameters) : QuarticPositiveInfimumTarget p   -- Baustein 10
```

`QuarticPositiveInfimumTarget p` ist der ursprüngliche Zieltyp (`korrektur.SSZAnalyticTargets`, Zeile 177):
`∀ Q > 0, ∃ e > 0, SSZPaper.InfimumWitness (quarticFunctional p Q) e`.

Mathematisch: Ist v ∈ L⁶(ℝ³) messbar mit schwachem Gradienten g (Testfunktionen C^∞ mit kompaktem Träger),
|g| ∈ L² ∩ L⁴, so gilt fast überall

    |v(x)|³ ≤ (81√3/(16π))·√(∫|g|²)·√(∫|g|⁴) = (81√3/(16π))·‖g‖₂·‖g‖₄².

Die Konstante ist die ursprüngliche; die vom Nutzer erlaubte größere Konstante wurde nicht gebraucht.
T06 folgt aus (O1) = `morreyMixed` und (O2) = `majorantChainRule` (korrektur.M1Kette) über
`quartic_positive_infimum_of_obligations` (Konstante morreyC p = 36√3·G/ℓ).

## 2. Beweis

Sei κₙ = `(kern n).normed volume` (glatte Kerne, Masse 1, Träger in B(0, 1/(n+1)); korrektur.M1Faltung),
vₙ := M_{κₙ}v, gₙ,ᵢ := M_{κₙ}gᵢ, J₂ := ∫|g|², J₄ := ∫|g|⁴, J₂(n) := ∫|gₙ|², J₄(n) := ∫|gₙ|⁴.

**(1) Mollifikation (Baustein 08).**
- `moll_pow_le`: für gerade n ist punktweise (M_κ f)(x)ⁿ ≤ M_κ(fⁿ)(x). Beweis: Jensen
  (`ConvexOn.map_integral_le`, `Even.convexOn_pow`) auf dem Wahrscheinlichkeitsmaß mit Dichte κ(x − ·);
  dieselbe Technik wie `integral_moll_sq_le` in korrektur.M1Moll.
- `memLp_six_moll` (Young (6,1)): vₙ ∈ L⁶ und ∫vₙ⁶ ≤ ∫v⁶ (Jensen mit n = 6, dann `integral_moll_eq`).
  Dies war die Lücke der älteren Fassung (M1_T06_MorreyMixed.md, Abschnitt 5).
- `gnormSq_moll_le` (Vektor-Jensen): Σᵢ gₙ,ᵢ(x)² ≤ M_κ(|g|²)(x), Summation der punktweisen Jensen-Ungleichung n = 2.
- `gnormSq_moll_bounds`: 0 ≤ |gₙ|² ≤ M_{κₙ}(|g|²) liefert J₂(n) ≤ J₂ (`integral_moll_eq`) und J₄(n) ≤ J₄
  (`integral_moll_sq_le` auf |g|² ∈ L²).
- `eLpNorm_two_sq_gen`: Umrechnung eLpNorm (p = 2, beliebiges Maß) ↔ Integral des Quadrats.
- Zusammen mit korrektur.M1Moll/M1Kette: vₙ ist stetig differenzierbar, ∂ᵢvₙ = gₙ,ᵢ (`moll_weak_commute`),
  gₙ,ᵢ ∈ L² (`memLp_two_moll`).

**(2) Satz N für das Paar (vₙ, gₙ) (Baustein 09).**
`four_pi_abs_le_newton` (Stufe N) liefert in jedem Punkt 4π|vₙ(x)| ≤ Φₙ(x) := ∫ |x−z|⁻²|gₙ(z)| dz.
`newton_estimate_pow_four` (`newton_estimate` mit r = s⁴, s > 0):
Φₙ(x) ≤ (12π)^{3/4}·s·J₄(n)^{1/4} + (4π)^{1/2}·s⁻²·J₂(n)^{1/2} ≤ a·s + b·s⁻²
mit a := (12π)^{3/4}·J₄^{1/4}, b := (4π)^{1/2}·J₂^{1/2} (Monotonie von x ↦ x^q, J₄(n) ≤ J₄, J₂(n) ≤ J₂).
Exponenten: ((s⁴)^{1/3})^{3/4} = s, (s⁴)^{1/2} = s² (`Real.rpow_mul`, `Real.rpow_natCast`).

**(3) Optimierung (`cube_le_of_le`).** a, b, c ≥ 0 und c ≤ a·s + b·s⁻² für alle s > 0 ⟹ c³ ≤ (27/4)·a²·b.
Für c = 0 trivial. Für a = 0: c ≤ b/s² für alle s ⟹ c ≤ 0. Sonst s = 2c/(3a): a·s = 2c/3, also c/3 ≤ b/s²,
d. h. b ≥ (c/3)·(2c/(3a))² = 4c³/(27a²). (Keine Kubikwurzeln.)

**(4) Konstante (`morrey_const_identity`, `morrey_cube_of_newton`).**
(27/4)·((12π)^{3/4}·J₄^{1/4})²·((4π)^{1/2}·J₂^{1/2})/(4π)³ = morreyK·√J₂·√J₄:
((12π)^{3/4})² = 12π·√(12π), √(12π)·√(4π) = √(48π²) = 4√3·π, (J₄^{1/4})² = √J₄, also
(27/4)·12π·4√3·π/(64π³) = 81√3/(16π). Mit c := 4π|vₙ(x)| folgt
`morrey_cube_moll`: **für alle n und alle x ist |vₙ(x)|³ ≤ morreyK·√J₂·√J₄.**

**(5) Grenzübergang (Baustein 10).**
- `tendstoInMeasure_moll_restrict`: Für K ⊆ B̄(0,R₀) abgeschlossen konvergiert vₙ auf K im Maß gegen v.
  Auf K ist vₙ = M_{κₙ}(v·1_B) und v = v·1_B (`moll_eq_moll_cut`, `cutBall_eq`, B = B(0,R₀+2));
  v·1_B ∈ L², also ∫(M_{κₙ}(v·1_B) − v·1_B)² → 0 (`tendsto_integral_sq_moll_sub`, korrektur.M1Moll);
  das Integral über K ist höchstens das ganze; Umrechnung in eLpNorm, dann
  `tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top`.
- `morrey_cube_ae_on_closedBall`: `TendstoInMeasure.exists_seq_tendsto_ae` gibt eine Teilfolge k ↦ n_k mit
  vₙ_k → v fast überall auf K. In |vₙ_k(x)|³ ≤ morreyK·√J₂·√J₄ (Schritt 4) ist die rechte Seite von k unabhängig;
  Grenzübergang mit `le_of_tendsto``: |v(x)|³ ≤ morreyK·√J₂·√J₄ fast überall auf K = B̄(0, m+1).
- `morreyMixed`: Die Aussagen für alle m ∈ ℕ werden mit `ae_all_iff` (abzählbar) vereinigt; jedes x liegt in
  B̄(0, ⌈‖x‖⌉₊ + 1). Die Voraussetzungen werden umgerechnet: ∫|v|⁶ < ∞ ⟹ v ∈ L⁶ (`memLp_six_of_integrable`),
  ∫|g|² < ∞ ⟹ gᵢ ∈ L² (Komponente ≤ Summe).
- `quartic_positive_infimum p := quartic_positive_infimum_of_morrey_mixed p morreyMixed`: T06.

**(6) Nichtvakuität (`morreyMixed_nicht_vakuum`, eigenes Modul).**
Die sechs Voraussetzungen von `MorreyMixed` sind für ein nicht triviales Paar gleichzeitig erfüllt:
v = η₁ (Abschneider aus Baustein 2 um den Ursprung; stetig, C¹, Werte in [0,1], v(0) = 1, kompakter Träger),
gᵢ = ∂ᵢv klassisch. Die schwache Gradientenrelation ist partielle Integration
(`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`). g ≠ 0: im Punkt z₀ = √(3/2)·e₀ ist
∂₀v(z₀) = θ′(3/2)·2·√(3/2) = (−3/2)·2·√(3/2) = −3√(3/2) ≠ 0.

## 3. Semantik (Prüfebene 4)

- **Normen und Geometrie.** `gnormSq g z = Σᵢ gᵢ(z)²` und `Gmag` sind die euklidische Länge; die Kerne κₙ benutzen
  die Raumnorm von `Fin 3 → ℝ` nur für ihren Träger (Abschätzung `kern_rOut_le_one`, korrektur.M1Kette).
  Das Maß ist `volume` = Lebesguemaß auf `Fin 3 → ℝ` (euklidisch über `MeasurableEquiv.toLp 2`, korrektur.M1Kern).
- **Gradient.** `WeakGradient v g` ist die ungeänderte Definition aus korrektur.SSZAnalyticTargets (Testfunktionen
  `ContDiff ℝ ∞` mit kompaktem Träger). Für die Mollifikationen wird der klassische Gradient benutzt
  (`fderiv ℝ vₙ z (Pi.single i 1)`, Fréchet-Ableitung; in endlicher Dimension normunabhängig).
- **Konstante.** morreyK = 81√3/(16π) ≈ 2,791. Skalierungstest v(x) ↦ v(λx): ‖g_λ‖₂ = λ^{-1/2}‖g‖₂,
  ‖g_λ‖₄ = λ^{1/4}‖g‖₄, also rechte Seite invariant wie sup|v| – konsistent.
- **Keine versteckte Annahme.** `morreyMixed` hat außer dem Zieltyp keine Argumente. Die Messbarkeitsvoraussetzungen
  sind die von P0. In `morrey_cube_moll` wird die Messbarkeit von g nicht gebraucht (gₙ ist stetig); sie dient nur
  der Umrechnung gᵢ ∈ L².
- **Zieltyp T06.** `QuarticPositiveInfimumTarget` ist unverändert; der Schluss erfolgt über das bereits geprüfte
  `quartic_positive_infimum_of_obligations` (korrektur.M1Morrey) mit (O2) = `majorantChainRule` (korrektur.M1Kette).

## 4. Warum dieser Weg

- Jensen für die sechste Potenz ist für L⁶-Erhalt nötig; über Cauchy–Schwarz allein (n = 2) ist ∫|vₙ|⁶ nicht zu haben.
- Die Optimierung mit s = 2c/(3a) vermeidet Kubikwurzeln; die exakte Konstante ist eine reelle Identität
  (`morrey_const_identity`), kein Schätzwert.
- Der Grenzübergang braucht keinen Lebesgueschen Differenzierungssatz: Konvergenz im Maß auf abzählbar vielen Kugeln,
  eine Teilfolge je Kugel, Abzählbarkeit der Ausnahmemengen. Die rechte Seite ist für alle n dieselbe, deshalb genügt
  eine Teilfolge je Kugel ohne Diagonalargument.
- Das ältere Dokument M1_T06_MorreyMixed.md (SHA-256 f1d0dcd0…, bleibt byteidentisch) bleibt als Gesamtherleitung
  erhalten. Durch dieses Dokument überholt sind dort: Abschnitt 0 (Aussage ohne Messbarkeit), Abschnitt 3 (δ-Regularisierung
  und zwei Grenzübergänge statt Kegelkern und Schritt ε), Abschnitt 5 (L⁶-Erhalt „nicht begründet“ – jetzt bewiesen),
  Abschnitt 6 (Konstante als Plan – jetzt als reelle Identität bewiesen).

## 5. Mathlib-Protokoll (fremde Vorleistung)

Elaborierte Typen aller verwendeten Mathlib-Sätze: `MATHLIB_TYPEN_STUFE_HB.txt` (113 Abfragen, alle aufgelöst,
Sonde ENDE 0 um 21:49:36Z) und `MATHLIB_TYPEN_STUFE_N2.txt` (98 Abfragen, Bausteine 01–07).

| Mathlib-Satz | Rolle | Voraussetzungen erfüllt durch (Baustein) |
|---|---|---|
| `ConvexOn.map_integral_le`, `Even.convexOn_pow` | Jensen für t ↦ tⁿ auf dem Maß mit Dichte κ(x − ·) | `moll_pow_le` (08): Wahrscheinlichkeitsmaß, Integrierbarkeit von f und fⁿ bzgl. der Dichte |
| `integrable_withDensity_iff_integrable_smul₀'`, `integral_withDensity_eq_integral_toReal_smul₀`, `ofReal_integral_eq_lintegral_ofReal` | Rechnen mit dem Dichtemaß | `moll_pow_le` (08) |
| `integral_moll_eq`, `integral_moll_sq_le` (korrektur.M1Moll, eigen, fremd: Fubini) | Schranken J₂(n) ≤ J₂, J₄(n) ≤ J₄, ∫vₙ⁶ ≤ ∫v⁶ | `gnormSq_moll_bounds`, `memLp_six_moll` (08) |
| `eLpNorm_nnreal_pow_eq_lintegral` | eLpNorm (p = 2) ↔ Integral des Quadrats | `eLpNorm_two_sq_gen` (08) |
| `tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top` | L²-Konvergenz ⟹ Konvergenz im Maß | `tendstoInMeasure_moll_restrict` (10) |
| `TendstoInMeasure.exists_seq_tendsto_ae` | Teilfolge mit fast überall Konvergenz | `morrey_cube_ae_on_closedBall` (10) |
| `IntegrableOn.congr_fun_ae`, `setIntegral_congr_ae`, `setIntegral_le_integral` | Integral über K | `tendstoInMeasure_moll_restrict` (10) |
| `ae_all_iff`, `ae_imp_of_ae_restrict` | Abzählbare Vereinigung der Kugelaussagen | `morreyMixed` (10) |
| `le_of_tendsto'` | Grenzübergang in der Ungleichung | `morrey_cube_ae_on_closedBall` (10) |
| `Real.rpow_mul`, `Real.rpow_add'`, `Real.rpow_natCast`, `Real.mul_rpow`, `Real.div_rpow`, `Real.rpow_le_rpow`, `Real.sqrt_mul`, `Real.sqrt_sq`, `Real.sq_sqrt` | Potenz- und Wurzelidentitäten | `newton_estimate_pow_four`, `morrey_const_identity`, `rpow_quarter_sq`, `rpow_three_quarter_sq` (09) |
| `le_of_forall_pos_le_add` | Fall a = 0 der Optimierung | `cube_le_of_le` (09) |
| `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` | schwacher Gradient von η₁ | `morreyMixed_nicht_vakuum` (11) |

## 6. Fünf getrennte Kategorien

**(1) Wiederverwendete Mathlib-Sätze:** Abschnitt 5; vollständig in `MATHLIB_TYPEN_STUFE_HB.txt` (226 Zeilen)
und `MATHLIB_TYPEN_STUFE_N2.txt` (236 Zeilen).

**(2) Eigene Hilfssätze (kernelgeprüft):** Modul `korrektur.M1MorreyMixed`: 140 Theoreme, 8 Definitionen
(Bausteine 01–07: 123 Theoreme; 08: 6; 09: 7; 10: 4). Modul `korrektur.M1MorreyMixedNichtVakuum`: 1 Theorem.
Das Prüfwerkzeug zählt zusätzlich die 20 automatisch erzeugten Deklarationen des Moduls (160 insgesamt).

**(3) Eigene analytische Forschungsresultate (kernelgeprüft, Ebenen 1–3):**
- Satz N, Punktversion (Stufe N): 4π|u(x)| ≤ ∫|x−z|⁻²|g(z)| dz für differenzierbares u ∈ L⁶.
- L⁶-Erhalt der Mollifikation (Young (6,1)) und Vektor-Jensen: ∫|M_κv|⁶ ≤ ∫|v|⁶, |M_κg|² ≤ M_κ(|g|²).
- Optimaler Schluss von der Newton-Abschätzung auf |v|³ mit der exakten Konstante 81√3/(16π).
- Grenzübergang von der punktweisen Abschätzung der Mollifikationen zur fast überall gültigen Abschätzung.

**(4) Vollständig bewiesene ursprüngliche Hauptziele:**
- T02: unverändert (pruefung-m1-1, STRENG_NANODA).
- **T06**: `quartic_positive_infimum (p) : QuarticPositiveInfimumTarget p`, Zieltyp unverändert, keine offene Prämisse.
  Prüfstand nach Ebenen in Abschnitt 7.

**(5) Offene Beweisverpflichtungen (Reihenfolge):** P3 (direkte Abschneidungen C₋ = 81√3G/(32ℓ), C± = 81√3G/(16ℓ));
P4 (Bingsis globale obere Feldschranke); P5 (T07, T08, T09, übrige Hauptziele, zweiseitige Morrey-Abschätzung).
Prüfebene 6 (physikalische Brücke) ist nicht Gegenstand dieses Dokuments.

## 7. Prüfstand im Detail

Werkzeug: `werkzeug/lean_pruefung.py` (Compile mit `-DwarningAsError=true`, Volldiagnose mit `#print axioms` über alle
Deklarationen des Moduls, Leanexport, Nanoda). Quittungen `ergebnis.json` je Lauf; Zeiten UTC, gemessen.

| Ebene | Gegenstand | Stand |
|---|---|---|
| 1 Kernel | SondeM33 (01–10) ENDE 0, 21:45:22Z; mit 11: ENDE 0, 21:56:50Z | erledigt |
| 1 Kernel | Modul korrektur.M1MorreyMixed ENDE 0, 21:46:23Z; Modul …NichtVakuum ENDE 0, 21:57:36Z | erledigt |
| 2 Axiome | eigene 139 Abfragen und Volldiagnose über 160 Deklarationen: nur propext, Classical.choice, Quot.sound | erledigt |
| 3 Nanoda | pruefung-korrektur-2: 18 Module STRENG_NANODA, 21:47:14–21:59:14Z, 684 Nanoda-Sätze; korrektur.M1MorreyMixed 160/160, 0 fehlend, Export 370 192 573 Byte, Compile 18,5 s | erledigt |
| 3 Nanoda | pruefung-korrektur-4: 19 Module STRENG_NANODA, 22:03:10–22:15:39Z, 687 Nanoda-Sätze (zweiter vollständiger Lauf der Kette); korrektur.M1MorreyMixedNichtVakuum 3/3, 0 fehlend, Export 264 751 817 Byte | erledigt (Stand vor der Umbenennung) |
| 3 Nanoda | pruefung-korrektur-5: 20 Module STRENG_NANODA, 22:25:13–22:38:58Z, 699 Nanoda-Sätze (mit korrektur.M1T06Schranke 12/12) | erledigt (Stand vor der Umbenennung) |
| 3 Nanoda | **pruefung-korrektur-6 (maßgeblich): 20 Module STRENG_NANODA, 22:42:15–22:57:21Z, 699 Nanoda-Sätze**; korrektur.M1Kern 24/24, korrektur.M1MorreyMixed 160/160, korrektur.M1MorreyMixedNichtVakuum 3/3, korrektur.M1T06Schranke 12/12; je 0 fehlend, 0 fremde Axiome | erledigt |
| 4 Semantik | Abschnitt 3 | erledigt (Dokument) |
| 5 Nichtvakuität | morreyMixed_nicht_vakuum | Ebenen 1–3 erledigt |
| 6 Physikalische Brücke, Manuskriptabgleich | Abbildung der Lean-Definitionen auf das Manuskript (Seiten- und Formelebene) | offen (wie bei T02) |

Quittungen (SHA-256): pruefung-korrektur-2/ergebnis.json `6c3040b3712ee63cd1844e9e28b514c32de803febe5fbc5ff31671755f038e5f`,
Log `b8a477d2abc849ea6fbbf43f498605b411ba6c07e9d07ca4f20c0686ce608ec2`;
pruefung-korrektur-4/ergebnis.json `414408226fda013b55c972dfbe55e5ee66c29ed8ce6d9b50d7ca728038c77763`,
Log `21fecaed6f82354656e8b9f6b8b73b00edc566af52ee06da9b8f330a41a5aabe`;
pruefung-korrektur-5/ergebnis.json `6213f9be4add3c67a7efb622b140671e0f6391357548fe04220a25ea15a66029`,
Log `cca99610ab56496099348b32983bcce95d9a57387b6217000c7e2cef1e5f040f`;
pruefung-korrektur-6/ergebnis.json `e66abee127ba6382c7b770441b5aeb13cabc3c70d76811f66488e45c3ca89c9e`,
Log `c6b99d8fdad2e2b548e069526130c1d48c5ca0bff7c80ee6b484b6e635c860df`.
Modulquellen (Stand 22:41Z, in korrektur-6): korrektur.M1MorreyMixed `867d21d6040d7d1736c784c168cd4829e2024cee5d1c53cc8058bf7b3a1716a2`,
korrektur.M1Kern `5d0625caa92d3711a062c95159383825f2948384d9073b8bcbbc19868a5b5254`,
korrektur.M1MorreyMixedNichtVakuum `5494ec9e2770df31dec05d5a480ad5210819bd7cb5106b237b800992e2fc4326`.
In jedem Lauf stimmt `source_sha256` der Quittung mit dem damals geprüften Stand überein (Manifest MANIFEST_SSZ_ANALYTIK.json ordnet
Quittung und Quellstand über diese Hashes zu).

Fehlversuch (Beleg): pruefung-korrektur-3 (22:02:26Z) brach nach 0,1 s ab, weil der Aufrufer als Bauverzeichnis ein
frisches Ausgabeverzeichnis übergab (die Abhängigkeiten fehlten dort). Fehler des Aufrufs, nicht des Moduls; deshalb der
vollständige Wiederholungslauf pruefung-korrektur-4.

**Zur eckigen Schranke des Prüfdokuments.** Die quantitative Aussage „inf E_Q⁽⁴⁾ ≥ min{ℓ/(288√3·G), m*·Q/4}“ ist
inhaltlich in der formalen Kette enthalten, aber noch kein eigener Satz: `quartic_functional_gap`
(korrektur.SSZEnergyBridges) beweist min{E₀, m*·Q/4} ≤ E_Q⁽⁴⁾(u) für alle admittierten u aus der Niedrigenergie-Lapse-
Schranke mit E₀; `morrey_cube_yields_lapse` liefert E₀ = 1/(8C) = ℓ/(288√3·G) aus der Würfelschranke mit
C = morreyC p = 36√3·G/ℓ (lapse_cube_estimate_of_morrey); `quartic_positive_infimum_from_morrey` und
`infimum_witness_from_lower_bound` erzeugen daraus den Infimumszeugen e ≥ min{E₀, m*·Q/4}. Die Loslösung als eigener
Satz mit ausdrücklichem e ist als Korollar offen (P0 der Integration).

## 8. Nachtrag 22:41Z: Umbenennung zweier Lemmata (keine Beweisänderung)

Der strikte Replay des Repos (`forschung/replay.py`) lehnte korrektur.M1Kern im Gruppenlauf um 22:37Z mit `AXIOMABFRAGE_UNBEKANNT`
ab: Sein Axiomzeilen-Parser liest Namen ohne Apostroph; für `integral_EuBall_radial'` und `integral_compl_EuBall_radial'` fielen die
Axiomabfragen deshalb mit denen der namensgleichen Sätze ohne Apostroph zusammen (18 aufgelöste statt 20 gestellte Abfragen).
Beweise, Aussagen und Axiombasis waren unbeanstandet (Compile, Volldiagnose und Nanoda hatten bestanden). Umbenannt in
`integral_EuBall_radial_mul` und `integral_compl_EuBall_radial_mul` (Multiplikationsform der Radialformel), in korrektur.M1Kern
(Definitionen, zwei Verwendungen, zwei Abfragen) und an einer Verwendung in Baustein 05 (`integral_one_EuBall`) sowie in den
Arbeitskopien holder_a.lean und SondeM33.lean. Danach: Gruppenlauf des Repo-Werkzeugs ABGESCHLOSSEN (25 Module, 802 Theoreme,
802 Nanoda, 22:42:23–22:50:49Z) und pruefung-korrektur-6 (20 Module STRENG_NANODA).
Lehre für das eigene Zählen: der reguläre Ausdruck `^theorem (\w+)` schneidet Apostrophe ebenfalls ab; künftig keine Apostrophe in
Namen eigener Sätze.
