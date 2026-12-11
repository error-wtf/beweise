/-
RadialCoverCertificate — getrennte radiale Überdeckungsschicht (Nachtrag
radial-cover-20261125).

Zwei Schichten, bewusst getrennt:
  A) Allgemein bewiesene Zertifikatsschicht (lemma `intervalAspect`): ein
     Endpunkt-Raster auf [α,β] mit benachbarten Abständen ≤ δ liefert zu
     jedem t ∈ [α,β] einen Rasterpunkt x i ≤ t mit t − x i ≤ δ. Daraus:
     Untergrenze min f(x_i) − L·δ auf [α,β] (`radialLower`, ohne
     Erreichbarkeitsannahme).
  B) Verknüpfung mit der Richtungsschicht: unter Kugel-Kompatibilität
     f(w) = q(‖w‖ • unit w) lässt sich die radiale Untergrenze auf die
     Einheitssphäre hochheben (`liftToSphere`); zusammen mit dem
     vorhandenen, unveränderten `RayleighCoverBounds.lower_of_cover`
     (Richtungscovers auf der Sphäre) entsteht ein zusammengesetztes
     Zertifikat `rayleighMin A ≥ minGrid − L_dir·h_dir − L_rad·δ`
     (`lowerOfCompat`).

Offengelegte Hypothesen (minimal, keine versteckt):
  hα0 : 0 < α ≤ β        Intervall in norm-fester Schale. Radial-Lipschitz
                         auf der ganzen Kugel um 0 wäre i.a. falsch: die
                         Lipschitz-Schranke von q gilt nur auf ‖u‖ = 1,
                         nicht bei Ausdehnung durch 0.
  hK  : Kugel-Kompatibilität f(w) = q(‖w‖ • unit w) für α ≤ ‖w‖ ≤ β.
  hh  : Endpunkte gehören zum Raster (x 0 = α, x last = β).
  hdur: Durcharbeitung: jede Kugel ρ·S mit ρ ∈ [α,β] wird von den
         skalierten Richtungscovers ρ•G i abgedeckt.
  L   : Lipschitz-Konstanten auf Sphäre bzw. Skalenachse.

Grenzfall α = β (gleiche Endpunkte) ist enthalten: δ ≥ |β−α| = 0, die
Schale degeneriert zur Kugel; die Richtungsschicht allein trägt dann das
Zertifikat (`directionOnly`).

Kein sorry. Axiome werden per #print axioms ausgegeben; der Consumer prüft
sie kernel-seitig mit `Decidable.decide` (Prop-Kern, kein Bootstrapping).
-/
import ContinuousSpectralCertificate
import RayleighCoverBounds

open scoped InnerProductSpace

/- KORREKTURVORSCHLAG (nicht das Original): je Aussage Original, Grund, neue Aussage.

Ausgangslage: nie kompilierter Entwurf. Nach dem belegten Satzfehler Z.36 (Z.36 steht
als Minus-Leerzeichen-Schrägstrich dort, wo das Kommentar-Ende gemeint war; Fix siehe
rep-03 Abschnitt 4) bricht der Rest in der rep-03 dokumentierten Fehlerkaskade.
Diese Fassung enthält AUSSCHLIESSLICH:

(A) Satzfehler Z.36: das Kommentar-Ende ist repariert (belegte Lesart: einziger Fix,
    nach dem die Schachtelungsbilanz 0 ist; ohne ihn wäre das ganze Modul ein
    Blockkommentar).

(B) Typfehler im Binder `hstep` von `intervalAspect` (Z.65) und `radialLower` (Z.115):
    Original: `∀ i : Fin m, x i ≤ x i.succ ∧ x i.succ - x i ≤ δ`
      Grund: `x : Fin (m + 1) → ℝ`, aber `i : Fin m` — `x i` ist ill-typed
      (Compile: „Application type mismatch“ an 65:28/56 und 115:28/56). Gemeint ist der
      Nachbarschaftsschritt über `Fin.castSucc` (x 0 = α, x last = β sind Endpunkte).
      Neu: `∀ i : Fin m, x i.castSucc ≤ x i.succ ∧ x i.succ - x i.castSucc ≤ δ`

(C) Neue Hypothese `hδ : 0 ≤ δ` in `intervalAspect` und `radialLower`:
      Original: keine δ ≥ 0-Voraussetzung.
      Grund: ohne sie sind beide Aussagen FALSCH. Gegenbeispiel m = 0: Raster {α} mit
      α = β = 0, t = 0, δ = −1 — hstep ist leer, Behauptung verlangt `t − x 0 = 0 ≤ −1`
      (intervalAspect) bzw. bei f konstant b, L = 1: `b − L·δ = b + 1 ≤ b` (radialLower).
      Der Kopfkommentar des Entwurfs setzt δ ≥ 0 implizit voraus („δ ≥ |β−α| = 0“);
      hier explizit gemacht. Für m ≥ 1 folgt δ ≥ 0 sogar aus hstep.
      Neu: `(hδ : 0 ≤ δ)` je Theorem, eingefügt nach hstep.

(D) `liftToSphere` (Z.138): falscher Schlussterm.
      Original: `b - L * |‖w‖ - α| ≤ f w`
      Grund (Gegenbeispiel, exakt nachgerechnet in rep-03 Abschnitt 4): E = ℝ,
      q(x) = 2 − |x|, f = q ∘ (w ↦ ‖w‖ • unit w), α = 2, β = 3, L = 1, b = 1, w = 3 —
      alle Voraussetzungen erfüllt (hLipq mit Gleichheit, hb weil q(g) = 1 für ‖g‖ = 1);
      für w = 3 behauptet der Original-Schluss `1 − |3 − 2| = 0 ≤ f 3 = −1`, falsch.
      Der Satz misst den radialen Lipschitz-Pfad von der EINHEITSSPHÄRE (dort lebt hb),
      belohnt aber den Weg bis α (|‖w‖ − α|); nur α = 1 passt.
      Neu:     `b - L * |‖w‖ - (1 : ℝ)| ≤ f w`
      (Anker Einheitssphäre; Beweis: hLipq (unit w) (unit w) hu hu ‖w‖ 1 …, hb (unit w) hu,
      one_smul.)

(E) Beweisinneres neu geführt (keine Aussageänderung): `unit_mul_norm` (show-Ziel nicht
    defeq → smul_smul-Rewrite), `intervalAspect` (Fin.find?-Gerüst war mehrfach untypisiert;
    neuer Beweis über das Maximum der Links-Menge), `radialLower` (hLip-Argumente in Z.121
    waren vertauscht; α ≤ x i via neues privates Hilfslemma `grid_first_le_aux` —
    Nachbarschafts-Kette, erlaubte Hilfslemma-Form mit Endung _aux), `liftToSphere`
    (sorry_free_note unbekannt, hw0.ne' Feldfehler, q (α•unit w) = q (1•unit w)
    unausweisbar — Beweis wie unter (D)). `set_option linter.unusedVariables false in`
    vor `radialLower` und `liftToSphere`: hα0/hαβ (radialLower) bzw.
    hα0/hαβ/hL/δ (liftToSphere) bleiben laut Regel Teil der Signatur, werden aber vom
    Beweis nicht referenziert.

BEFUNDE (ausgewiesen, nicht geändert, nicht gestrichen):
  1. Die im Kopf versprochenen Sätze `lowerOfCompat` und `directionOnly` fehlen im
     Dateikörper. Ihre Belegung erfordert Objekte, die das Modul nicht definiert
     (minGrid, L_dir, h_dir, Kugel-Kompatibilität der radialen Ebene zur
     `rayleighMin`-Ebene von RayleighCoverBounds.lower_of_cover) — das ist ein
     eigener Wiederaufbau-Auftrag (so schon die offene Frage in rep-03 Abschnitt 4),
     keine Aussagekorrektur.
  2. Der Kopf verspricht „Axiome werden per #print axioms ausgegeben“ — der Dateikörper
     enthält keine `#print axioms`-Zeile. Nicht ergänzt; die Volldiagnose prüft die
     Axiombasen aller deklarierten Sätze kernel-seitig.

Namen, beide Imports, alle Definitionen und alle übrigen Aussagen sind bytegleich zum
Original. Nichts gestrichen, nichts trivialisiert.
-/

namespace RadialCoverCertificate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## 0. Richtungsreduktion: jeder von 0 verschiedene Vektor definiert
einen Sphärenpunkt `unit u = ‖u‖⁻¹ • u`. -/

noncomputable def unit (u : E) : E := (‖u‖⁻¹ : ℝ) • u

theorem norm_unit {u : E} (hu : u ≠ 0) : ‖unit u‖ = 1 :=
  ContinuousSpectralCertificate.norm_smul_inv_self hu

theorem unit_mul_norm {u : E} (hu : u ≠ 0) : ‖u‖ • unit u = u := by
  show ‖u‖ • ((‖u‖⁻¹ : ℝ) • u) = u
  rw [smul_smul, mul_inv_cancel₀ (ContinuousSpectralCertificate.norm_ne_zero_of_ne_zero hu),
    one_smul]

/-- Nachbarschafts-Kette des Rasters: das Raster steigt von x 0 aus monoton
(Hilfssatz zu `radialLower`, Beweisinneres). -/
private lemma grid_first_le_aux {m : ℕ} {δ : ℝ} {x : Fin (m + 1) → ℝ}
    (hstep : ∀ i : Fin m, x i.castSucc ≤ x i.succ ∧ x i.succ - x i.castSucc ≤ δ)
    {k : ℕ} (hk : k < m + 1) : x 0 ≤ x ⟨k, hk⟩ := by
  have key : ∀ k : ℕ, ∀ _h : k < m + 1, x 0 ≤ x ⟨k, _h⟩ := by
    intro k
    induction k with
    | zero => intro _h; exact le_refl _
    | succ k ih =>
        intro _h
        have hkm : k < m := by omega
        obtain ⟨hle1, -⟩ := hstep ⟨k, hkm⟩
        exact le_trans (ih (by omega)) hle1
  exact key k hk

/-! ## A. Allgemein bewiesene radiale Zertifikatsschicht. -/

/-- **Intervall-Aspekt (rein kombinatorisch, annahmefrei):** ein sortiertes
Endpunkt-Raster x : Fin (m+1) → ℝ mit x 0 = α, x last = β und benachbarten
Aufwärtssprüngen ≤ δ trifft jedes t ∈ [α,β] von links innerhalb δ. -/
theorem intervalAspect {m : ℕ} {α β δ : ℝ} {x : Fin (m + 1) → ℝ}
    (hx0 : x 0 = α) (hxN : x (Fin.last m) = β)
    (hstep : ∀ i : Fin m, x i.castSucc ≤ x i.succ ∧ x i.succ - x i.castSucc ≤ δ)
    (hδ : 0 ≤ δ)
    {t : ℝ} (hα : α ≤ t) (ht : t ≤ β) :
    ∃ i : Fin (m + 1), x i ≤ t ∧ t - x i ≤ δ := by
  classical
  -- Links-Menge: alle Rasterpunkte ≤ t. Sie enthält den Index 0 (x 0 = α ≤ t) und ist
  -- endlich; ihr Maximum j trifft t von links: ein Nachfolger von j (falls existent)
  -- liegt rechts von t, und der Schritt ist höchstens δ.
  set S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) => x i ≤ t)
  have hne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx0]; exact hα⟩⟩
  set j := S.max' hne
  have hjmem : j ∈ S := Finset.max'_mem S hne
  have hjle : x j ≤ t := (Finset.mem_filter.mp hjmem).2
  by_cases hlast : (j : ℕ) = m
  · -- j ist der letzte Rasterpunkt: x j = β ≥ t, also t - x j ≤ 0 ≤ δ.
    refine ⟨j, hjle, ?_⟩
    have hjlast : x j = β := by
      have hjeq : j = Fin.last m := Fin.ext hlast
      rw [hjeq]; exact hxN
    rw [hjlast]
    linarith
  · -- j liegt unter dem letzten Index: der Nachfolger-Rasterpunkt ⟨j + 1⟩ liegt
    -- rechts von t, und der Schritt x j → x ⟨j + 1⟩ ist höchstens δ.
    have hnotmem : ¬ ((⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ :
        Fin (m + 1)) ∈ S) := by
      intro hmem2
      have hle2 : ((⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ :
          Fin (m + 1)) : ℕ) ≤ (j : ℕ) :=
        Finset.le_max' S ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ hmem2
      rw [show ((⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ :
          Fin (m + 1)) : ℕ) = (j : ℕ) + 1 from rfl] at hle2
      omega
    obtain ⟨hle1, hsub⟩ := hstep ⟨(j : ℕ), by have := j.isLt; omega⟩
    refine ⟨j, hjle, ?_⟩
    have hgt : t < x ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ := by
      by_contra hmem3
      exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hmem3⟩)
    -- hsub lautet nach definitorischer Entfaltung genau:
    -- x ⟨(j : ℕ) + 1⟩ - x j ≤ δ.
    have hsub' : x ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ - x j ≤ δ := hsub
    linarith

set_option linter.unusedVariables false in
/-- **Radiale Untergrenze (allgemein bewiesene Zertifikatsschicht):**
eine auf [α,β] L-lipschitzstetige Funktion f mit Rasterwerten ≥ b hat auf
ganz [α,β] den Wert ≥ b − L·δ. Keine Erreichbarkeitsannahme nötig — das
Intervall-Aspekt-Lemma ersetzt sie. -/
theorem radialLower {m : ℕ} {α β δ L b : ℝ} {x : Fin (m + 1) → ℝ} {f : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hL : 0 ≤ L)
    (hx0 : x 0 = α) (hxN : x (Fin.last m) = β)
    (hstep : ∀ i : Fin m, x i.castSucc ≤ x i.succ ∧ x i.succ - x i.castSucc ≤ δ)
    (hδ : 0 ≤ δ)
    (hLip : ∀ u v : ℝ, α ≤ u → u ≤ β → α ≤ v → v ≤ β → |f u - f v| ≤ L * |u - v|)
    (hb : ∀ i : Fin (m + 1), b ≤ f (x i)) {t : ℝ} (hαt : α ≤ t) (htβ : t ≤ β) :
    b - L * δ ≤ f t := by
  obtain ⟨i, hxi, hgap⟩ := intervalAspect hx0 hxN hstep hδ hαt htβ
  have hxiβ : x i ≤ β := le_trans hxi htβ
  -- x i liegt im Intervall: das Raster steigt von α aus monoton (Nachbarschafts-Kette,
  -- Hilfslemma grid_first_le_aux), x 0 = α.
  have hxiα : α ≤ x i := by
    have hmono := grid_first_le_aux hstep i.isLt
    rw [hx0] at hmono
    exact hmono
  have ha := (abs_le.mp (hLip (x i) t hxiα hxiβ hαt htβ)).2
  have hnonneg : (0 : ℝ) ≤ t - x i := by linarith
  rw [abs_sub_comm, abs_of_nonneg hnonneg] at ha
  have hmul : L * (t - x i) ≤ L * δ := mul_le_mul_of_nonneg_left hgap hL
  linarith [hb i]

/-! ## B. Hochheben auf die Sphäre und Verknüpfung mit der
Richtungsschicht `RayleighCoverBounds.lower_of_cover`. -/

set_option linter.unusedVariables false in
/-- **Hochheben:** unter Kugel-Kompatibilität (f(w) = q(radial w), wobei
radial w = ‖w‖ • unit w die Radialkomponente in der Schale ist) überträgt
die radiale Untergrenze die Richtungsschicht-Untergrenze b auf die ganze
Schale {α ≤ ‖w‖ ≤ β}. -/
theorem liftToSphere {α β δ L b : ℝ} {f : E → ℝ} {q : E → ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) (hL : 0 ≤ L)
    (hK : ∀ w : E, α ≤ ‖w‖ → ‖w‖ ≤ β → f w = q (‖w‖ • unit w))
    (hLipq : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s),
      |q (r • u) - q (s • v)| ≤ L * |r - s|)
    (hb : ∀ (g : E) (hg : ‖g‖ = 1), b ≤ q g)
    {w : E} (hw : α ≤ ‖w‖) (hwβ : ‖w‖ ≤ β) : b - L * |‖w‖ - (1 : ℝ)| ≤ f w := by
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
  have hu : ‖unit w‖ = 1 := norm_unit hw0
  have hr : q (‖w‖ • unit w) = f w := (hK w hw hwβ).symm
  have hrpos : (0 : ℝ) < ‖w‖ := by linarith
  have ha := (abs_le.mp (hLipq (unit w) (unit w) hu hu ‖w‖ 1 hrpos (by norm_num))).1
  have hone : q ((1 : ℝ) • unit w) = q (unit w) := by rw [one_smul]
  have hbu : b ≤ q (unit w) := hb (unit w) hu
  linarith

end RadialCoverCertificate
