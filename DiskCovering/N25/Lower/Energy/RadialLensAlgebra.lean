module

public import DiskCovering.Energy.SupportCapacity.SupportCapacity



@[expose] public section

/-!
The radial obstruction of a unit disk whose center lies at radius R>1.
The argument is in radians in this public file.  All identities are on the
entire lens domain; no numerical sampling or source-role data occur here.
-/

namespace DiskCovering.N25.Lower.Energy.RadialLens

open DiskCovering.Energy.SupportCapacity
noncomputable section

def root (R γ : ℝ) : ℝ := Real.sqrt (1-R^2*(Real.sin γ)^2)
def value (R γ : ℝ) : ℝ := R*Real.cos γ-root R γ
def radial (R γ : ℝ) : ℝ :=
  Real.cos γ+R*(Real.sin γ)^2/root R γ
def angular (R γ : ℝ) : ℝ :=
  -R*Real.sin γ+R^2*Real.sin γ*Real.cos γ/root R γ
def radialRadial (R γ : ℝ) : ℝ := (Real.sin γ)^2/(root R γ)^3
def radialAngular (R γ : ℝ) : ℝ :=
  -Real.sin γ+2*R*Real.sin γ*Real.cos γ/root R γ+
    R^3*(Real.sin γ)^3*Real.cos γ/(root R γ)^3
def angularAngular (R γ : ℝ) : ℝ :=
  -R*Real.cos γ+R^2*((Real.cos γ)^2-(Real.sin γ)^2)/root R γ+
    R^4*(Real.sin γ)^2*(Real.cos γ)^2/(root R γ)^3

def Domain (R γ : ℝ) : Prop := 1<R ∧ |γ|≤Real.arcsin (1/R)
def Interior (R γ : ℝ) : Prop := 1<R ∧ |γ|<Real.arcsin (1/R)

theorem reciprocal_mem {R : ℝ} (hR : 1<R) : 0<1/R ∧ 1/R<1 :=
  ⟨one_div_pos.mpr (by linarith),(div_lt_one (by linarith)).mpr hR⟩

theorem angle_lt_half_pi {R γ : ℝ} (h : Domain R γ) : |γ|<Real.pi/2 :=
  h.2.trans_lt (Real.arcsin_lt_pi_div_two.mpr (reciprocal_mem h.1).2)

theorem cos_pos {R γ : ℝ} (h : Domain R γ) : 0<Real.cos γ := by
  have ha:=abs_lt.mp (angle_lt_half_pi h)
  exact Real.cos_pos_of_mem_Ioo ha

private theorem sin_abs_eq {γ : ℝ} (hγ : |γ|<Real.pi/2) :
    Real.sin |γ|=|Real.sin γ| := by
  have ha:=abs_lt.mp hγ
  by_cases hz : 0≤γ
  · have hs:=Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_pos])
    simp only [abs_of_nonneg hz,abs_of_nonneg hs]
  · have hz' : γ<0 := lt_of_not_ge hz
    have hs : Real.sin γ≤0 := by
      have hh:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤-γ by linarith)
        (show -γ≤Real.pi by linarith [Real.pi_pos])
      simpa only [Real.sin_neg,neg_nonneg] using hh
    simp only [abs_of_neg hz',Real.sin_neg,abs_of_nonpos hs]

theorem sine_bound {R γ : ℝ} (h : Domain R γ) : |Real.sin γ|≤1/R := by
  have hq:=reciprocal_mem h.1
  have hs:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤|γ| by linarith [abs_nonneg γ,Real.pi_pos])
    (Real.arcsin_le_pi_div_two (1/R)) h.2
  rw [sin_abs_eq (angle_lt_half_pi h),Real.sin_arcsin (by linarith) hq.2.le] at hs
  exact hs

theorem sine_strict {R γ : ℝ} (h : Interior R γ) : |Real.sin γ|<1/R := by
  have hq:=reciprocal_mem h.1
  have hs:=Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi/2)≤|γ| by linarith [abs_nonneg γ,Real.pi_pos])
    (Real.arcsin_le_pi_div_two (1/R)) h.2
  rw [sin_abs_eq (angle_lt_half_pi ⟨h.1,h.2.le⟩),
    Real.sin_arcsin (by linarith) hq.2.le] at hs
  exact hs

theorem radicand_nonneg {R γ : ℝ} (h : Domain R γ) :
    0≤1-R^2*(Real.sin γ)^2 := by
  have hh: R*|Real.sin γ|≤1 :=
    by simpa only [mul_comm] using (le_div_iff₀ (by linarith [h.1] : 0<R)).mp (sine_bound h)
  have hp : 0≤R*|Real.sin γ| := mul_nonneg (by linarith [h.1]) (abs_nonneg _)
  have hs:=mul_le_mul hh hh hp (by norm_num : (0:ℝ)≤1)
  nlinarith [sq_abs (Real.sin γ)]

theorem radicand_pos {R γ : ℝ} (h : Interior R γ) :
    0<1-R^2*(Real.sin γ)^2 := by
  have hh: R*|Real.sin γ|<1 :=
    by simpa only [mul_comm] using (lt_div_iff₀ (by linarith [h.1] : 0<R)).mp (sine_strict h)
  have hp : 0≤R*|Real.sin γ| := mul_nonneg (by linarith [h.1]) (abs_nonneg _)
  have hs:=mul_pos (sub_pos.mpr hh) (show 0<1+R*|Real.sin γ| by linarith)
  nlinarith [sq_abs (Real.sin γ)]

theorem root_sq {R γ : ℝ} (h : Domain R γ) :
    (root R γ)^2=1-R^2*(Real.sin γ)^2 := Real.sq_sqrt (radicand_nonneg h)

theorem root_nonneg (R γ : ℝ) : 0≤root R γ := Real.sqrt_nonneg _

theorem root_pos {R γ : ℝ} (h : Interior R γ) : 0<root R γ :=
  Real.sqrt_pos.mpr (radicand_pos h)

theorem root_le_one {R γ : ℝ} (h : Domain R γ) : root R γ≤1 := by
  have hs:=root_sq h
  have hp:=mul_nonneg (sq_nonneg R) (sq_nonneg (Real.sin γ))
  nlinarith [root_nonneg R γ]

theorem value_pos {R γ : ℝ} (h : Domain R γ) : 0<value R γ := by
  have hv:=root_nonneg R γ
  have hc:=cos_pos h
  have he:=root_sq h
  have hid:=congrArg (fun x:ℝ=>R^2*x) (Real.sin_sq_add_cos_sq γ)
  have hp : 0<R*Real.cos γ := mul_pos (by linarith [h.1]) hc
  have hs : 0<R^2-1 := by nlinarith [h.1]
  unfold value
  nlinarith

theorem radial_identity {R γ : ℝ} (h : Domain R γ) :
    R^2=(value R γ)^2+2*value R γ*root R γ+1 := by
  have hv:=root_sq h
  have hc:=congrArg (fun x:ℝ=>R^2*x) (Real.sin_sq_add_cos_sq γ)
  unfold value
  nlinarith

theorem radial_reduced {R γ : ℝ} (h : Interior R γ) :
    radial R γ=(1+value R γ*root R γ)/(R*root R γ) := by
  have hR : R≠0 := by linarith [h.1]
  have hv: root R γ≠0 := (root_pos h).ne'
  have hs:=root_sq ⟨h.1,h.2.le⟩
  unfold radial value
  field_simp [hR,hv]
  nlinarith

theorem angular_reduced {R γ : ℝ} (h : Interior R γ) :
    angular R γ=R*value R γ*Real.sin γ/root R γ := by
  unfold angular value
  field_simp [(root_pos h).ne']
  ring

theorem radialAngular_reduced {R γ : ℝ} (h : Interior R γ) :
    radialAngular R γ=Real.sin γ*
      (value R γ*(1+(root R γ)^2)+root R γ)/(root R γ)^3 := by
  have hv:=root_sq ⟨h.1,h.2.le⟩
  unfold radialAngular value
  field_simp [(root_pos h).ne']
  linear_combination R*Real.sin γ*Real.cos γ*hv

theorem angularAngular_reduced {R γ : ℝ} (h : Interior R γ) :
    angularAngular R γ=value R γ*
      (value R γ+2*root R γ-(root R γ)^3)/(root R γ)^3 := by
  have hv:=root_sq ⟨h.1,h.2.le⟩
  unfold angularAngular value
  field_simp [(root_pos h).ne']
  linear_combination (R^2*(Real.cos γ)^2-(root R γ)^2)*hv

theorem radial_pos {R γ : ℝ} (h : Interior R γ) : 0<radial R γ := by
  rw [radial_reduced h]
  have hr:=value_pos ⟨h.1,h.2.le⟩
  have hv:=root_pos h
  have hR : 0<R := by linarith [h.1]
  positivity

theorem angularAngular_pos {R γ : ℝ} (h : Interior R γ) :
    0<angularAngular R γ := by
  rw [angularAngular_reduced h]
  have hr:=value_pos ⟨h.1,h.2.le⟩
  have hv:=root_pos h
  have hv1:=root_le_one ⟨h.1,h.2.le⟩
  have hv2 : (root R γ)^2≤1 := by nlinarith
  have hv3 : (root R γ)^3≤root R γ := by
    have hh:=mul_le_mul_of_nonneg_left hv2 hv.le
    nlinarith
  have hsum : 0<value R γ+2*root R γ-(root R γ)^3 := by linarith
  positivity

private theorem determinant_algebra {R r v s : ℝ}
    (hR : 0<R) (hr : 0<r) (hv : 0<v)
    (hR2 : R^2=r^2+2*r*v+1) (hs : R^2*s^2=1-v^2) :
    (s^2/v^3+(1+r*v)/(R*v)*comparisonB R)*
        (r*(r+2*v-v^3)/v^3)-(s*(r*(1+v^2)+v)/v^3)^2=
      (2*r^2-r*v^3+5*r*v+v^2)/(v^3*(r+2*v)) := by
  have hRp : R^2-1≠0 := by nlinarith
  have hrp : r+2*v≠0 := by positivity
  have hs' : s^2=(1-v^2)/R^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hR.ne')).mpr
    nlinarith
  simp only [div_pow,mul_pow]
  simp only [hs']
  unfold comparisonB
  field_simp [hR.ne',hv.ne',hRp,hrp]
  ring_nf
  have h4 : R^4=(r^2+2*r*v+1)^2 := by rw [show R^4=(R^2)^2 by ring,hR2]
  simp only [h4,hR2]
  ring

/-- Exact Schur determinant.  Its positive numerator is the polynomial
factorization in the original radial-lens argument, with all cancellations
performed inside the proof. -/
theorem determinant_identity {R γ : ℝ} (h : Interior R γ) :
    (radialRadial R γ+radial R γ*comparisonB R)*angularAngular R γ-
      (radialAngular R γ)^2=
    (2*(value R γ)^2-value R γ*(root R γ)^3+
      5*value R γ*root R γ+(root R γ)^2)/
      ((root R γ)^3*(value R γ+2*root R γ)) := by
  rw [radial_reduced h,radialAngular_reduced h,angularAngular_reduced h]
  exact determinant_algebra (by linarith [h.1])
    (value_pos ⟨h.1,h.2.le⟩) (root_pos h)
    (radial_identity ⟨h.1,h.2.le⟩)
    (by have hh:=root_sq ⟨h.1,h.2.le⟩; linarith)

theorem determinant_pos {R γ : ℝ} (h : Interior R γ) :
    0<(radialRadial R γ+radial R γ*comparisonB R)*angularAngular R γ-
      (radialAngular R γ)^2 := by
  rw [determinant_identity h]
  have hr:=value_pos ⟨h.1,h.2.le⟩
  have hv:=root_pos h
  have hv1:=root_le_one ⟨h.1,h.2.le⟩
  have hv2 : (root R γ)^2≤1 := by nlinarith
  have hv3 : (root R γ)^3≤root R γ := by
    have hh:=mul_le_mul_of_nonneg_left hv2 hv.le
    nlinarith
  have hm:=mul_le_mul_of_nonneg_left hv3 hr.le
  have hn : 0<2*(value R γ)^2-value R γ*(root R γ)^3+
      5*value R γ*root R γ+(root R γ)^2 := by
    nlinarith [sq_pos_of_pos hr,mul_pos hr hv,sq_nonneg (root R γ)]
  exact div_pos hn (by positivity)

theorem curvature_nonneg {R γ p q z : ℝ} (h : Interior R γ)
    (hz : comparisonB R*p^2≤z) :
    0≤radialRadial R γ*p^2+2*radialAngular R γ*p*q+
      angularAngular R γ*q^2+radial R γ*z := by
  let A:=radialRadial R γ+radial R γ*comparisonB R
  let B:=radialAngular R γ
  let C:=angularAngular R γ
  have hC : 0<C := angularAngular_pos h
  have hdet : 0<A*C-B^2 := determinant_pos h
  have hbase : 0≤A*p^2+2*B*p*q+C*q^2 := by
    have hid : C*(A*p^2+2*B*p*q+C*q^2)=
      (C*q+B*p)^2+(A*C-B^2)*p^2 := by ring
    have hn : 0≤C*(A*p^2+2*B*p*q+C*q^2) := by
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet.le (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hn hC
  have hlast:=mul_le_mul_of_nonneg_left hz (radial_pos h).le
  dsimp [A,B,C] at hbase
  nlinarith

/-- A genuine point of the same unit disk has at least the near-ray
radius.  The witness radius M may exceed the lower radius R. -/
theorem lower_of_distance {R M r γ : ℝ} (hR : 1<R) (hRM : R≤M)
    (hr : 0≤r) (_hc : 0≤Real.cos γ)
    (hd : r^2+M^2-2*r*M*Real.cos γ≤1) :
    value R γ≤r := by
  have hcos:=Real.cos_le_one γ
  have htrig:=Real.sin_sq_add_cos_sq γ
  have hM : 0<M := by linarith
  have hsR : R^2*(Real.sin γ)^2≤M^2*(Real.sin γ)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have hr2 : 0≤1-R^2*(Real.sin γ)^2 := by
    have hid : r^2+M^2-2*r*M*Real.cos γ=
      (r-M*Real.cos γ)^2+M^2*(Real.sin γ)^2 := by
      nlinarith [congrArg (fun x:ℝ=>M^2*x) htrig]
    rw [hid] at hd
    nlinarith [sq_nonneg (r-M*Real.cos γ)]
  have hv:=Real.sqrt_nonneg (1-R^2*(Real.sin γ)^2)
  have hv2:=Real.sq_sqrt hr2
  by_cases hrc : R*Real.cos γ≤r
  · unfold value root
    linarith
  · have hrc' : r<R*Real.cos γ := lt_of_not_ge hrc
    have hcr : r*Real.cos γ≤R := by
      have hh:=mul_le_mul_of_nonneg_left hcos hr
      have hh':=mul_le_mul_of_nonneg_left hcos (by linarith : 0≤R)
      nlinarith
    have hm:=mul_nonneg (sub_nonneg.mpr hRM) (show 0≤M+R-2*r*Real.cos γ by linarith)
    have hdist : r^2+R^2-2*r*R*Real.cos γ≤1 := by nlinarith
    have hsq : (R*Real.cos γ-r)^2≤1-R^2*(Real.sin γ)^2 := by
      nlinarith [congrArg (fun x:ℝ=>R^2*x) htrig]
    have hbound : R*Real.cos γ-r≤Real.sqrt (1-R^2*(Real.sin γ)^2) := by
      nlinarith
    unfold value root
    linarith


end
end DiskCovering.N25.Lower.Energy.RadialLens
