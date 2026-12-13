import Mathlib

noncomputable section
namespace SSZ.D064

/- D064, pp. 1–2. Cartesian derivatives with physical coordinates (t,x,y,z).
   They commute on C² functions. No commutation of arbitrary covariant derivatives
   is used. Vector fields are stored by component. -/

abbrev Point := Fin 4 → ℝ
abbrev Scalar := Point → ℝ
abbrev Field := Fin 3 → Scalar

def P (i : Fin 4) (f : Scalar) : Scalar :=
  fun x => fderiv ℝ f x (Pi.single i (1:ℝ))

def pd (i : Fin 4) (F : Field) : Field := fun j => P i (F j)
def curl (F : Field) : Field :=
  ![P 2 (F 2) - P 3 (F 1), P 3 (F 0) - P 1 (F 2), P 1 (F 1) - P 2 (F 0)]
def divergence (F : Field) : Scalar := P 1 (F 0) + P 2 (F 1) + P 3 (F 2)
def grad (f : Scalar) : Field := ![P 1 f, P 2 f, P 3 f]
def lap (F : Field) : Field := pd 1 (pd 1 F) + pd 2 (pd 2 F) + pd 3 (pd 3 F)
def cross (F G : Field) : Field :=
  ![F 1 * G 2 - F 2 * G 1, F 2 * G 0 - F 0 * G 2, F 0 * G 1 - F 1 * G 0]
def dot (F G : Field) : Scalar := F 0 * G 0 + F 1 * G 1 + F 2 * G 2
def C1 (F : Field) := ∀ i, Differentiable ℝ (F i)
def C2 (F : Field) := ∀ i, ContDiff ℝ 2 (F i)

theorem P_zero (i : Fin 4) : P i 0 = 0 := by
  funext x
  simp [P, fderiv_zero]

theorem P_neg (i : Fin 4) (f : Scalar) : P i (-f) = -P i f := by
  funext x
  simp [P, fderiv_neg]

theorem P_const (i : Fin 4) (c : ℝ) : P i (fun _ => c) = 0 := by
  funext x
  simp [P]

theorem P_add (i : Fin 4) {f g : Scalar} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : P i (f + g) = P i f + P i g := by
  funext x
  simp [P, fderiv_add (hf x) (hg x)]

theorem P_sub (i : Fin 4) {f g : Scalar} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : P i (f - g) = P i f - P i g := by
  funext x
  simp [P, fderiv_sub (hf x) (hg x)]

theorem P_mul (i : Fin 4) {f g : Scalar} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : P i (f*g) = f * P i g + g * P i f := by
  funext x
  simp [P, fderiv_mul (hf x) (hg x)]

theorem P_smul (i : Fin 4) (c : ℝ) {f : Scalar} (hf : Differentiable ℝ f) :
    P i (c • f) = c • P i f := by
  funext x
  change fderiv ℝ (fun y => c * f y) x _ = c * _
  simp [fderiv_const_mul (hf x), P]

theorem P_diff (i : Fin 4) {f : Scalar} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (P i f) := by
  have hh : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (hh.differentiable (by norm_num)).clm_apply (differentiable_const _)

theorem P_second (i j : Fin 4) {f : Scalar} (hf : ContDiff ℝ 2 f) (x : Point) :
    P i (P j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hh : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : Differentiable ℝ (fderiv ℝ f) := hh.differentiable (by norm_num)
  have hv : Differentiable ℝ (fun _ : Point => (Pi.single j 1 : Point)) := differentiable_const _
  unfold P
  rw [fderiv_clm_apply (hc x) (hv x)]
  simp

theorem P_comm (i j : Fin 4) {f : Scalar} (hf : ContDiff ℝ 2 f) :
    P i (P j f) = P j (P i f) := by
  funext x
  rw [P_second i j hf, P_second j i hf]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

theorem C2.toC1 {F : Field} (h : C2 F) : C1 F :=
  fun i => (h i).differentiable (by norm_num)

theorem curl_C1 {F : Field} (h : C2 F) : C1 (curl F) := by
  intro i
  fin_cases i <;> simp [curl] <;> exact (P_diff _ (h _)).sub (P_diff _ (h _))

theorem cross_C1 {F G : Field} (hf : C1 F) (hg : C1 G) : C1 (cross F G) := by
  intro i
  fin_cases i <;> simp [cross] <;> exact ((hf _).mul (hg _)).sub ((hf _).mul (hg _))

theorem pd_add (i : Fin 4) {F G : Field} (hf : C1 F) (hg : C1 G) :
    pd i (F + G) = pd i F + pd i G :=
  funext fun j => P_add i (hf j) (hg j)

theorem pd_smul (i : Fin 4) (c : ℝ) {F : Field} (hf : C1 F) :
    pd i (c • F) = c • pd i F :=
  funext fun j => P_smul i c (hf j)

theorem pd_curl (i : Fin 4) {F : Field} (hf : C2 F) :
    pd i (curl F) = curl (pd i F) := by
  funext j
  fin_cases j <;> simp [pd, curl] <;>
    rw [P_sub i (P_diff _ (hf _)) (P_diff _ (hf _)),
        P_comm i _ (hf _), P_comm i _ (hf _)]

theorem pd_cross (i : Fin 4) {F G : Field} (hf : C1 F) (hg : C1 G) :
    pd i (cross F G) = cross (pd i F) G + cross F (pd i G) := by
  funext j
  fin_cases j <;> simp [pd,cross] <;>
    rw [P_sub i ((hf _).mul (hg _)) ((hf _).mul (hg _)),
        P_mul i (hf _) (hg _), P_mul i (hf _) (hg _)] <;> ring


theorem curl_add {F G : Field} (hf : C1 F) (hg : C1 G) :
    curl (F + G) = curl F + curl G := by
  funext j
  fin_cases j <;> simp [curl] <;> rw [P_add _ (hf _) (hg _), P_add _ (hf _) (hg _)] <;> ring

theorem curl_smul (c : ℝ) {F : Field} (hf : C1 F) :
    curl (c • F) = c • curl F := by
  funext j
  fin_cases j <;> simp [curl] <;> rw [P_smul _ c (hf _), P_smul _ c (hf _), smul_sub]

theorem curl_curl {F : Field} (hf : C2 F) :
    curl (curl F) = grad (divergence F) - lap F := by
  have hd (i j) := P_diff i (hf j)
  funext j
  fin_cases j <;> simp [curl,grad,divergence,lap,pd] <;>
    rw [P_sub _ (hd _ _) (hd _ _), P_sub _ (hd _ _) (hd _ _),
        P_add _ ((hd _ _).add (hd _ _)) (hd _ _), P_add _ (hd _ _) (hd _ _)]
  · rw [P_comm 2 1 (hf _), P_comm 3 1 (hf _)]
    ring
  · rw [P_comm 3 2 (hf _), P_comm 1 2 (hf _)]
    ring
  · rw [P_comm 1 3 (hf _), P_comm 2 3 (hf _)]
    ring

theorem divergence_curl {F : Field} (hf : C2 F) : divergence (curl F) = 0 := by
  have hd (i j) := P_diff i (hf j)
  simp [curl,divergence]
  rw [P_sub _ (hd _ _) (hd _ _), P_sub _ (hd _ _) (hd _ _),
      P_sub _ (hd _ _) (hd _ _), P_comm 1 2 (hf _), P_comm 1 3 (hf _), P_comm 2 3 (hf _)]
  ring

theorem divergence_cross {F G : Field} (hf : C1 F) (hg : C1 G) :
    divergence (cross F G) = dot G (curl F) - dot F (curl G) := by
  have hm (i j) := (hf i).mul (hg j)
  simp [curl,divergence,cross,dot]
  rw [P_sub _ (hm _ _) (hm _ _), P_sub _ (hm _ _) (hm _ _),
      P_sub _ (hm _ _) (hm _ _)]
  repeat rw [P_mul _ (hf _) (hg _)]
  ring

theorem curl_curl_zero {F : Field} (hf : C2 F) (hd : divergence F = 0) :
    curl (curl F) = -lap F := by
  rw [curl_curl hf, hd]
  have h : grad 0 = 0 := by
    funext j
    fin_cases j <;> simp [grad, P_zero]
  rw [h, zero_sub]

theorem C1.smul {F : Field} (hf : C1 F) (c : ℝ) : C1 (c • F) :=
  fun i => (hf i).const_smul c

/-- D064 §1 with vanishing shear and expansion in the commuting Cartesian case.
The units of the magnetic field are chosen so that c multiplies both curls.
Setting c=1 gives the printed pair exactly. -/
structure RotSystem (c : ℝ) (W E B : Field) : Prop where
  rot : C1 W
  elec : C2 E
  magn : C2 B
  faraday : pd 0 B = (-c) • curl E + cross W B
  ampere : pd 0 E = c • curl B + cross W E
  divE : divergence E = 0
  divB : divergence B = 0

/-- The extra curl is not removed by taking the rotation constant. -/
theorem wave {c : ℝ} {W E B : Field} (h : RotSystem c W E B) :
    pd 0 (pd 0 E) - (c^2) • lap E =
    c • curl (cross W B) + cross (pd 0 W) E + cross W (pd 0 E) := by
  have he := h.elec.toC1
  have hb := h.magn.toC1
  have hc := curl_C1 h.magn
  have hh : pd 0 (pd 0 E) =
      pd 0 (c • curl B + cross W E) := congrArg (pd 0) h.ampere
  rw [hh, pd_add _ (hc.smul c) (cross_C1 h.rot he),
      pd_smul _ _ hc, pd_curl 0 h.magn, h.faraday,
      curl_add ((curl_C1 h.elec).smul _) (cross_C1 h.rot hb),
      curl_smul _ (curl_C1 h.elec), curl_curl_zero h.elec h.divE, pd_cross _ h.rot he]
  module

theorem magnetic_wave {c : ℝ} {W E B : Field} (h : RotSystem c W E B) :
    pd 0 (pd 0 B) - (c^2) • lap B =
    (-c) • curl (cross W E) + cross (pd 0 W) B + cross W (pd 0 B) := by
  have he := h.elec.toC1
  have hb := h.magn.toC1
  have hc := curl_C1 h.elec
  have hh : pd 0 (pd 0 B) =
      pd 0 ((-c) • curl E + cross W B) := congrArg (pd 0) h.faraday
  rw [hh, pd_add _ (hc.smul _) (cross_C1 h.rot hb),
      pd_smul _ _ hc, pd_curl 0 h.elec, h.ampere,
      curl_add ((curl_C1 h.magn).smul _) (cross_C1 h.rot he),
      curl_smul _ (curl_C1 h.magn), curl_curl_zero h.magn h.divB, pd_cross _ h.rot hb]
  module


theorem divergence_pd {F : Field} (hf : C2 F) (i : Fin 4) :
    P i (divergence F) = divergence (pd i F) := by
  have hd (j k) := P_diff j (hf k)
  unfold divergence pd
  rw [P_add _ ((hd _ _).add (hd _ _)) (hd _ _), P_add _ (hd _ _) (hd _ _),
      P_comm i _ (hf _), P_comm i _ (hf _), P_comm i _ (hf _)]

theorem divergence_source {F G W : Field} {c : ℝ} (hf : C2 F) (hg : C2 G)
    (hw : C1 W) (hdiv : divergence F = 0)
    (he : pd 0 F = c • curl G + cross W F) :
    dot F (curl W) = dot W (curl F) := by
  have hd := divergence_pd hf 0
  rw [hdiv, P_zero, he] at hd
  have hlin : divergence (c • curl G + cross W F) =
      c • divergence (curl G) + divergence (cross W F) := by
    have hc := curl_C1 hg
    have hcs := hc.smul c
    have hx := cross_C1 hw hf.toC1
    unfold divergence
    simp only [Pi.add_apply]
    rw [P_add _ (hcs _) (hx _), P_add _ (hcs _) (hx _), P_add _ (hcs _) (hx _)]
    simp only [Pi.smul_apply, P_smul _ c (hc _), smul_add]
    abel
  rw [hlin, divergence_curl hg, smul_zero, zero_add, divergence_cross hw hf.toC1] at hd
  exact sub_eq_zero.mp hd.symm

theorem rotation_constraints {c : ℝ} {W E B : Field} (h : RotSystem c W E B) :
    dot E (curl W) = dot W (curl E) ∧ dot B (curl W) = dot W (curl B) :=
  ⟨divergence_source h.elec h.magn h.rot h.divE h.ampere,
   divergence_source h.magn h.elec h.rot h.divB h.faraday⟩

theorem time_norm {F : Field} (hf : C1 F) :
    P 0 (dot F F) = 2 * dot F (pd 0 F) := by
  have hd (i) := (hf i).mul (hf i)
  unfold dot pd
  rw [P_add 0 ((hd _).add (hd _)) (hd _), P_add 0 (hd _) (hd _),
      P_mul 0 (hf _) (hf _), P_mul 0 (hf _) (hf _), P_mul 0 (hf _) (hf _)]
  ring

/-- Twice the field energy density and minus twice the divergence of its flux. -/
theorem energy_flux {c : ℝ} {W E B : Field} (h : RotSystem c W E B) :
    P 0 (dot E E + dot B B) = (-2*c) • divergence (cross E B) := by
  have hd {F : Field} (hf : C1 F) : Differentiable ℝ (dot F F) :=
    (((hf 0).mul (hf 0)).add ((hf 1).mul (hf 1))).add ((hf 2).mul (hf 2))
  have he := h.elec.toC1
  have hb := h.magn.toC1
  rw [P_add 0 (hd he) (hd hb), time_norm he, time_norm hb, h.ampere, h.faraday,
      divergence_cross he hb]
  funext x
  simp [dot,cross]
  ring

def uniform (w : Fin 3 → ℝ) : Field := fun i _ => w i
def advect (w : Fin 3 → ℝ) (F : Field) : Field :=
  w 0 • pd 1 F + w 1 • pd 2 F + w 2 • pd 3 F

theorem curl_uniform_cross {F : Field} (hf : C1 F) (w : Fin 3 → ℝ) :
    curl (cross (uniform w) F) =
      (fun i => w i • divergence F) - advect w F := by
  have hm (i j) : Differentiable ℝ (uniform w i * F j) :=
    (differentiable_const _).mul (hf j)
  have he (i j k) : P i (uniform w j * F k) = w j • P i (F k) := P_smul i _ (hf _)
  funext j
  fin_cases j <;> simp [curl,cross] <;>
    rw [P_sub _ (hm _ _) (hm _ _), P_sub _ (hm _ _) (hm _ _)] <;>
    funext x <;> simp [he,advect,divergence,pd] <;> ring

theorem constant_wave {c : ℝ} {w : Fin 3 → ℝ} {E B : Field}
    (h : RotSystem c (uniform w) E B) :
    pd 0 (pd 0 E) - (c^2) • lap E =
    cross (uniform w) (pd 0 E) - c • advect w B := by
  have h0 : pd 0 (uniform w) = 0 := funext fun _ => P_const _ _
  have hx : cross 0 E = 0 := by
    funext j
    fin_cases j <;> simp [cross]
  rw [wave h, h0, hx, curl_uniform_cross h.magn.toC1, h.divB]
  have hz : (fun i => w i • (0:Scalar)) = (0:Field) := funext fun _ => smul_zero _
  rw [hz, zero_sub, smul_neg, add_zero, sub_eq_neg_add]

end SSZ.D064
#print axioms SSZ.D064.P_zero
#print axioms SSZ.D064.P_neg
#print axioms SSZ.D064.P_const
#print axioms SSZ.D064.P_add
#print axioms SSZ.D064.P_sub
#print axioms SSZ.D064.P_mul
#print axioms SSZ.D064.P_smul
#print axioms SSZ.D064.P_diff
#print axioms SSZ.D064.P_second
#print axioms SSZ.D064.P_comm
#print axioms SSZ.D064.C2.toC1
#print axioms SSZ.D064.curl_C1
#print axioms SSZ.D064.cross_C1
#print axioms SSZ.D064.pd_add
#print axioms SSZ.D064.pd_smul
#print axioms SSZ.D064.pd_curl
#print axioms SSZ.D064.pd_cross
#print axioms SSZ.D064.curl_add
#print axioms SSZ.D064.curl_smul
#print axioms SSZ.D064.curl_curl
#print axioms SSZ.D064.divergence_curl
#print axioms SSZ.D064.divergence_cross
#print axioms SSZ.D064.curl_curl_zero
#print axioms SSZ.D064.C1.smul
#print axioms SSZ.D064.wave
#print axioms SSZ.D064.magnetic_wave
#print axioms SSZ.D064.divergence_pd
#print axioms SSZ.D064.divergence_source
#print axioms SSZ.D064.rotation_constraints
#print axioms SSZ.D064.time_norm
#print axioms SSZ.D064.energy_flux
#print axioms SSZ.D064.curl_uniform_cross
#print axioms SSZ.D064.constant_wave
