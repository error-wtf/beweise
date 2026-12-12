# M1 – T06 (O1): Stufe N Teil 2 – Darstellungsformel mit Abschneider und Punktversion von Satz N

Herleitung: ZCode (im Auftrag von Lino und Carmen Casu). Stand 2026-12-11T21:03Z (UTC, gemessen).
Ebene A (Herleitung) zu den Bausteinen 01–07 der Arbeitsquelle unter
`/home/error/.local/share/ssz-abdeckung/2026-12-11/m1/parts/` (`M1MM_01_holder.lean` … `M1MM_07_haupt.lean`;
zusammengesetzt zu `holder_a.lean`, SHA-256 `f1cef49b03a7bc2dc1d98f0bbd86097ac768246eaf1e88e3e7d8966efe6f099e`, 1578 Zeilen).
Einzelne SHA-256 der Bausteine: Kopf von `MATHLIB_TYPEN_STUFE_N2.txt`.

**Prüfstand (nur Verifiziertes).** Ebene 1 (Kernel): Sonde `korrektur/SondeM33` ENDE 0 um 20:58:06Z, leeres Log,
`-DwarningAsError=true`, Toolchain `leanprover--lean4---v4.35.0-rc4`. Platzhalterprüfung über alle Bausteine (sorry, admit,
axiom, native_decide): keine Treffer. **Noch nicht erfolgt:** Modulbau mit `#print axioms` (Ebene 2), Nanoda-Replay (Ebene 3).
**T06 ist nicht bewiesen. `MorreyMixed v g` ist nicht bewiesen** (offen: Stufe H-b, Abschnitt 7).

## 1. Aussage (formal, Baustein 07)

```lean
theorem four_pi_abs_le_newton {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hdu : Differentiable ℝ u) (hgu : ∀ (i : Fin 3) (z : Space), fderiv ℝ u z (Pi.single i (1:ℝ)) = g i z)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (hG4 : Integrable (fun z => (gnormSq g z) ^ 2))
    (x : Space) : 4 * Real.pi * |u x| ≤ ∫ z, Nk (x - z) * Gmag g z ∂volume
```

Mathematisch: Ist u ∈ L⁶(ℝ³) klassisch differenzierbar mit ∂ᵢu = gᵢ, wobei gᵢ ∈ L² messbar und |g| ∈ L² ∩ L⁴ ist, so gilt
in **jedem** Punkt x

    4π·|u(x)| ≤ Φ(x) := ∫ |x−z|⁻²·|g(z)| dz.

Das ist die Punktversion der Newtondarstellung u(x) = (1/4π)·∫⟨x−z, g(z)⟩/|x−z|³ dz (Konvention div(y/(4π|y|³)) = δ₀),
abgeschätzt durch Cauchy–Schwarz im Integral.

## 2. Semantik-Kontrollen (zur Auflage, die Norm-, Kugel- und Maßgeometrie zu kontrollieren)

- **Geometrie.** Alle euklidischen Größen sind eigene Definitionen, nicht die Raumnorm von `Fin 3 → ℝ`:
  `Esq y = ∑ yᵢ²`, `EuBall c r = {z | Esq (z−c) < r²}`, `Nk y = (Esq y)^(−1)`, `emag h = √(∑ hᵢ²)`, `Gmag g z = √(∑ gᵢ(z)²)`.
  Die Supremumsnorm erscheint nur an zwei Stellen. (a) Träger des Kegelkerns: `coneK_eq_zero_of_norm_gt` – außerhalb der
  Sup-Norm-Kugel ist κ_ε null; das ist eine Abschätzung, der Kern ist in der euklidischen Kugel getragen.
  (b) Stetigkeit von u für Schritt ε; in endlicher Dimension sind alle Normen äquivalent.
- **Maß.** `volume` auf `Fin 3 → ℝ` ist über `MeasurableEquiv.toLp 2` maßtreu das Lebesguemaß auf `EuclideanSpace ℝ (Fin 3)`
  (`euc_norm`, `integral_euclid`, `integral_radial` in korrektur.M1Kern). Alle Kugelintegrale sind dort euklidisch gerechnet.
- **Gradientennorm.** `fderiv ℝ u z (Pi.single i 1)` ist die Richtungsableitung in Richtung eᵢ (Fréchet-Ableitung; in
  endlicher Dimension unabhängig von der erzeugenden Norm). Die Norm von g im Ziel ist die euklidische (`Gmag`).
- **Integrand.** `Nk 0` ist der rpow-Wert 0; eine Stelle ist eine Nullmenge.
- **Integrierbarkeit von Φ.** Φ ist endlich: Hölder (4/3, 4) auf einer Kugel (N ∈ L^{4/3}(B), |g| ∈ L⁴) und (2, 2) auf dem
  Komplement (N ∈ L²(Bᶜ), |g| ∈ L²) – `integrable_newton_mul` (Baustein 01). Nicht verwendet und falsch wäre (2, 2) auf der Kugel.

## 3. Beweis (Bausteine 01–07)

**(1) Regularisiertes Feld und Kegelkern** (korrektur.M1Potential, ENDE 0 um 18:48:13Z).
G_{ε,i}(y) = (4πε³)⁻¹·ψ(|y|²/ε²)·yᵢ mit ψ(s) = (5−3s)/2 für s ≤ 1 und s^{−3/2} für s > 1; für |y| > ε ist G_ε(y) = y/(4π|y|³).
div G_ε = κ_ε (κ_ε =: coneK ε: C¹, nichtnegativ, Masse 1, getragen in |y| ≤ ε).
Punktabschätzung (`Gpot_sq_mul`, `abs_dotG_le`): |⟨G_ε(y), h⟩| ≤ (1/4π)·N(y)·|h|, N(y) = |y|⁻².
Für |y| ≥ ε ist das die Newtonmajorante; für |y| < ε steht links (1/4π|y|²)·(5−3s)s^{3/2}/2 mit s = |y|²/ε², und
(5−3s)s^{3/2}/2 ≤ 0,951 < 1 (Maximum bei s = 5/6).

**(2) Darstellungsformel mit Abschneider** (`repr_cut`, `repr_cut_sum`, Baustein 03).
η_R(z) = θ(|z−x|²/R²) mit θ(s) = 1 (s ≤ 1), (2−s)²(2s−1) (1 < s ≤ 2), 0 (s > 2). Für ε > 0, R > 0:

    ∫ κ_ε(x−z)·u(z)·η_R(z) dz = Σᵢ ∫ G_{ε,i}(x−z)·∂ᵢ(u·η_R)(z) dz.

Partielle Integration (Mathlib `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) mit f = G_{ε,i}(x−·), g = u·η_R;
∂_v[G_{ε,i}(x−z)] = −Grow ε i (x−z) v (`fderiv_reflected_Gpot`); Σᵢ Grow ε i (x−z) eᵢ = κ_ε(x−z) (`div_Gpot`).
Integrierbarkeit: u·η_R als L⁶-Funktion mal beschränktem Faktor mit kompaktem Träger (`integrable_u_cut`);
∂ᵢ(u·η_R) = gᵢ·η_R + u·∂ᵢη_R nach Produktregel (`fderiv_w_apply`), beide Summanden integrierbar (`integrable_partial_w`);
G_ε(x−·) und Grow ε i (x−·) sind stetig, auf dem Träger also beschränkt (`integrable_bdd_on_compactSupport`).

**(3) Gradient des Abschneiders** (Bausteine 02, 04). θ' = 6(2−s)(1−s) auf (1,2], sonst 0 (an 1 und 2 stetig), |θ'| ≤ 3/2.
Mit s = |z−x|²/R² ist ∇η_R(z) = θ'(s)·2(z−x)/R², also

    |∇η_R(z)| ≤ (3/2)·2·√2R/R² = 3√2/R auf dem Ring R ≤ |z−x| ≤ √2R,  und = 0 außerhalb.

**(4) Majorante** (`emag_add_le`, `emag_grad_w_le`, `abs_repr_le`, Baustein 06). Dreiecksungleichung für `emag`
(Cauchy–Schwarz `Finset.sum_mul_sq_le_sq_mul_sq`), η_R ≤ 1:

    |Σᵢ G_{ε,i}(x−z)·∂ᵢ(u·η_R)(z)| ≤ (1/4π)·N(x−z)·( |g(z)| + |u(z)|·(3√2/R)·1_Ring(z) ).

Integriert (`norm_integral_le_integral_norm`, `integral_mono_ae`; die Majorante ist integrierbar: erstes Glied
`integrable_newton_mul`, zweites Glied `integrable_ring_newton_abs`):

    4π·|∫ κ_ε(x−z)u(z)η_R(z) dz| ≤ Φ(x) + (3√2/R)·J(R),   J(R) := ∫_Ring N(x−z)|u(z)| dz.

**(5) Der Fehlerterm** (Baustein 05). Hölder (2, 2) auf dem Ring (`integral_newton_abs_le_ring`):

    J(R) ≤ ‖N(x−·)‖_{L²(Ring)} · ‖u‖_{L²(B(x,√2R))}.

- ‖N‖²_{L²(Ring)} ≤ ∫_{|y|≥R} |y|⁻⁴ dy = 4π·∫_R^∞ ρ^{−2} dρ = 4π/R (Ring ⊂ Komplement der Kugel; `integral_compl_EuBall_kernel`).
- ‖u‖²_{L²(B)} ≤ (∫u⁶)^{1/3}·|B|^{2/3} (Hölder (3, 3/2), `integral_sq_le_of_memLp_six`) mit |B(x,√2R)| = (4π/3)·2√2·R³,
  also ‖u‖_{L²(B)} ≤ K·R, K := (∫u⁶)^{1/6}·(4π/3)^{1/3}·√2 (`integral_one_EuBall`, `sqrt_integral_sq_le`).

Damit (`four_pi_moll_le_with_error`):  4π|∫ κ_ε u η_R| ≤ Φ + (3√2/R)·(4π/R)^{1/2}·K·R = Φ + 3√2·(4π)^{1/2}·K·R^{−1/2}.

**(6) Schritt R** (`four_pi_moll_le_newton`). Für R ≥ ε ist η_R = 1 auf dem Träger von κ_ε(x−·), also exakt
∫ κ_ε u η_R = ∫ κ_ε u = moll u κ_ε x (`integral_coneK_cut`). Zu η > 0 wähle R ≥ max(ε, 1) mit R ≥ (C/η)²,
C := 3√2·(4π)^{1/2}K, also C/√R ≤ η (`exists_cut_radius`; benutzt nur K ≥ 0). Es folgt 4π|moll u κ_ε x| ≤ Φ(x) für alle ε > 0.

**(7) Schritt ε** (`exists_cone_tol`, Schluss). u ist stetig in x; zu δ > 0 gibt es ρ > 0 mit |u(y) − u(x)| ≤ δ für
|x−y| ≤ ρ. `abs_moll_sub_le_of_memLp_six` (M1Potential) mit r = ε = ρ/2 gibt |moll u κ_ε x − u(x)| ≤ δ. Mit δ = η/(4π) und
|u(x)| ≤ |moll u κ_ε x| + |moll u κ_ε x − u(x)| folgt 4π|u(x)| ≤ Φ(x) + η für alle η > 0. ∎

## 4. Warum der Beweis so geführt wird; Unterschied zur älteren Fassung

- **Im Fehlerterm muss N(x−z) stehen bleiben.** Schätzt man auf dem Ring N ≤ 1/R ab und wendet auf |u| Hölder (6, 6/5) an,
  erhält man J(R) ≲ R^{−1}·‖u‖₆·R^{5/2} = R^{3/2}·‖u‖₆ und nach Multiplikation mit 3√2/R etwas von der Größe R^{1/2} – divergent.
  Mit Hölder (2, 2) für N und u ist J(R) ∝ R^{−1/2}·R = R^{1/2} und der Fehler ∝ R^{−1/2}. Tragend sind drei Skalen:
  L⁶ ⇒ L²-Masse ∝ R² auf der Kugel vom Radius R; N hat außerhalb der Kugel die L²-Masse ∝ R^{−1/2}; |∇η_R| ∝ R^{−1}.
- **Abschneider um x.** Dadurch hängt der Ring nur von R ab, und die L²-Norm von N auf dem Ring ist durch die
  Komplementnorm 4π/R gegeben. Ein um 0 zentrierter Abschneider (ältere Fassung, Abschnitt 3 von M1_T06_MorreyMixed.md)
  erzwingt die Zusatzbedingung R ≥ 2‖x‖ und einen Grenzübergang mit majorisierter Konvergenz; beides entfällt hier.
- **Kegelkern statt δ-Regularisierung.** κ_ε ist kompakt getragen. Deshalb ist ∫ κ_ε u η_R = ∫ κ_ε u für R ≥ ε eine
  exakte Gleichheit, und Schritt R braucht keine Konvergenzaussage über Integranden, nur die Fehlerabschätzung (5).
- **Nur C¹ und nur differenzierbar.** Für die partielle Integration genügen η_R ∈ C¹ und u differenzierbar. Glätte wird
  erst in Stufe H-b gebraucht (dort für die Mollifikationen von v).
- **Alternative Wege.** (i) δ-Regularisierung mit majorisierter Konvergenz (ältere Fassung): mathematisch korrekt, formal
  aufwendiger. (ii) Fundamentallösung und Distributionen aus Mathlib: würden einen Transfer der Distributionstablette auf
  `Fin 3 → ℝ` und auf `WeakGradient` verlangen; in dieser Sitzung nicht untersucht, deshalb hier nicht benutzt und nicht
  als fehlend behauptet. (iii) Glatter statt C¹-Abschneider: ändert nur die Konstante 3√2, nicht die Skala R^{−1/2}.

## 5. Mathlib-Protokoll (fremde Vorleistung)

Elaborierte Typen aller verwendeten Mathlib-Sätze (92 Namen, alle aufgelöst): `MATHLIB_TYPEN_STUFE_N2.txt` in diesem
Verzeichnis, erzeugt 21:00:48Z mit `sonde.sh korrektur/MATHLIB_TYPEN_N2.lean` (ENDE 0).

| Mathlib-Satz | Rolle | Voraussetzungen erfüllt durch (Baustein) |
|---|---|---|
| `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` | partielle Integration | `repr_cut` (03): Integrierbarkeit von G_ε(x−·)·u·η_R, ∂ᵢ(u·η_R), ∂ᵢ[G_ε(x−·)]·u·η_R; Differenzierbarkeit beider Faktoren |
| `integral_mul_le_Lp_mul_Lq_of_nonneg` | Hölder auf Mengen | `holder_set` (01): Nichtnegativität, a.e.-Messbarkeit, Hölderkonjugation, Integrierbarkeit der Indikatorpotenzen |
| `MemLp.integrable_mul` | Produkt zweier L^p-Funktionen | `integrable_indicator_mul` (01) |
| `integrable_norm_rpow_iff` | L⁶ ⇒ ∫u⁶ < ∞ | `integrable_pow_six_of_memLp_six` (04) |
| `integral_rpow` | ∫₀^r t² dt = r³/3 | `integral_one_EuBall` (05); Kernnormen in M1Kern |
| `norm_integral_le_integral_norm` | Betrag des Integrals | `abs_repr_le` (06) |
| `integral_mono_ae` | Monotonie des Integrals | `abs_repr_le` (06), `setIntegral_le_setIntegral_of_subset` (05) |
| `le_of_forall_pos_le_add` | ε-Schluss | Schritt R, Schluss (07) |
| `Metric.continuousAt_iff` | Stetigkeit von u in x | `exists_cone_tol` (07) |
| `Continuous.comp_aestronglyMeasurable`, `AEStronglyMeasurable.indicator` | Messbarkeit der Integranden | 05, 06 |
| `Real.rpow_*`, `Real.sqrt_*`, `Real.le_sqrt`, `Real.sqrt_le_left` | Potenz- und Wurzelidentitäten | 04, 05, 06, 07 |

In M1Kern zusätzlich `integral_fun_norm_addHaar` (Radialintegration auf `EuclideanSpace`, Haarmaß).

## 6. Fünf getrennte Kategorien

**(1) Wiederverwendete Mathlib-Sätze:** Abschnitt 5; vollständig in `MATHLIB_TYPEN_STUFE_N2.txt` (236 Zeilen).

**(2) Eigene Hilfssätze (kernelgeprüft, Bausteine 01–07; zum Nachvollziehen: 123 Theoreme, 8 Definitionen):**
Hölder auf Mengen, Integrierbarkeit von Indikatorprodukten, Newtonkern `Nk`, euklidischer Betrag `emag` mit
Cauchy–Schwarz und Dreiecksungleichung, C¹-Abschneider, Darstellungsformel mit Abschneider, Kugelvolumen und Ringabschätzungen.

**(3) Eigene analytische Forschungsresultate (kernelgeprüft, Ebene 1):**
- Darstellungsformel mit x-zentriertem C¹-Abschneider und regularisiertem Feld für differenzierbares u ∈ L⁶ (Abschnitt 3 (2)).
- Fehlertermabschätzung der Skala R^{−1/2} durch Hölder (2, 2) auf dem Ring (Abschnitt 3 (5)).
- Punktversion von Satz N, `four_pi_abs_le_newton` (Abschnitt 1).

**(4) Vollständig bewiesene ursprüngliche Hauptziele:** unverändert nur T02 (pruefung-m1-1 STRENG_NANODA). T06 nicht bewiesen.
P0 ist erledigt: `MorreyMixed` enthält die Messbarkeitsvoraussetzungen (korrektur.M1Morrey, Nachweislauf 18:07:52–18:08:58Z).

**(5) Offene Beweisverpflichtungen (Reihenfolge):** Stufe H-b (Abschnitt 7); danach Modulbau `korrektur.M1MorreyMixed` mit
`#print axioms`; Nanoda-Replay für M1Kern, M1Potential, M1MorreyMixed; P2 (`quartic_positive_infimum` ohne offene Prämisse);
P3 (direkte Abschneidungen C₋ = 81√3G/(32ℓ), C± = 81√3G/(16ℓ)); P4 (globale obere Feldschranke); P5.

## 7. Stufe H-b: was noch zu beweisen ist

Plan und Herleitung stehen in M1_T06_MorreyMixed.md, Abschnitte 4 und 5 (Optimierungstrick mit s = 2c/(3a) ohne
Kubikwurzeln; Jensen-Ungleichungen; Grenzübergang mit Markov auf Würfeln). Dieser Plan bleibt gültig. Offen in Lean:

1. **Optimierung:** a, b, c ≥ 0 mit c ≤ a·s + b·s⁻² für alle s > 0 ⟹ c³ ≤ (27/4)·a²·b; Konstante
   (27/4)(12π)^{3/2}(4π)^{1/2}/(64π³) = 81√3/(16π) = morreyK.
2. **Mollifikation:** v_n := moll v κ_n, g_{n,i} := moll gᵢ κ_n; ∂ᵢv_n = g_{n,i} (`moll_weak_commute`), v_n differenzierbar
   (`hasFDerivAt_moll`). Zu beweisen: v_n ∈ L⁶ (Jensen; **in der älteren Fassung nicht begründet**, dort wird nur |g_n|
   behandelt), ∫|g_n|² ≤ ∫|g|² (Vektor-Jensen), ∫|g_n|⁴ ≤ ∫|g|⁴ (`integral_moll_sq_le` angewandt auf |g|² ∈ L²).
3. **Grenzübergang:** Satz N für (v_n, g_n) gibt |v_n(x)|³ ≤ morreyK·√J₂√J₄ für alle x und n mit J₂ = ∫|g|², J₄ = ∫|g|⁴;
   aus `tendsto_integral_sq_moll_sub` folgt die Ungleichung für v f.ü. (Markov auf Würfeln).
4. Danach `theorem morreyMixed : ∀ v g, MorreyMixed v g` und P2.

## 8. Verhältnis zum Dokument M1_T06_MorreyMixed.md (SHA-256 f1d0dcd09c54ba24530ff5543be9a5e7cb02903888cc3075b9174164f530af73)

Dieses bleibt als Gesamtherleitung erhalten und wird erst nach Kernelprüfung von H-b ersetzt. Abweichungen, die dieses
Dokument feststellt:
- Abschnitt 0: Aussage ohne die Messbarkeitsvoraussetzungen (P0); in Lean ist `MorreyMixed` seit 18:07Z mit ihnen formuliert.
- Abschnitt 3 (Satz N, Satz N′): dort δ-Regularisierung und glattes, kompakt getragenes w bzw. glatte v_n mit Abschneider um 0
  und zwei Grenzübergängen (majorisierte Konvergenz). Formalisiert ist stattdessen der Weg dieses Dokuments (Kegelkern,
  Abschneider um x, nur differenzierbar, punktweise).
- Abschnitt 3, Absatz „Warum das Abschneiden nötig ist“: bleibt gültig.
- Abschnitt 5: L⁶-Erhalt der Mollifikation fehlt (Punkt 2 oben).
- Abschnitt 7: war leer; kernelgeprüfter Inhalt steht jetzt hier (Stufe N) und in MATHLIB_TYPEN_STUFE_N2.txt.
- Eine früher von mir notierte Bedenken gegen ein Hölder-(2,2)-Argument in Abschnitt 3 lässt sich beim erneuten Lesen nicht
  bestätigen: die dortigen Schlüsse (2,2) für G_{δ,i}·g_{n,i} und (6/5, 6) für ρ_δ·v_n sind korrekt.
