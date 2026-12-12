module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeakAlgebra
public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMaximum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! Actual derivatives of the two fixed five-root peak functions.
The only polynomial implication used below is the necessary direction
proved in FiveRootPeakAlgebra. Endpoint square-root singularities are
handled by continuity in the closed-interval maximum argument. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeakCalculus

open DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSound
open DiskCovering.N23.Lower.Residual.R1.FiveRootPeakAlgebra DiskCovering.N23.Lower.Exact.PositiveBasisRootCover
noncomputable section

theorem comparisonScale_bounds : (4 : ℝ) < comparisonScale ∧
    (comparisonScale : ℝ) < 4001/1000 := by
  norm_num [comparisonScale]

def triangleCosine (a b c : ℝ) : ℝ := (a^2+b^2-c^2)/(2*a*b)
def triangleDiscriminant (a b c : ℝ) : ℝ :=
  ((a+b)^2-c^2)*(c^2-(a-b)^2)
def triangleAngle (a b c : ℝ) : ℝ := Real.arccos (triangleCosine a b c)

theorem triangle_discriminant_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : c < a+b) (hdiff : (a-b)^2 < c^2) :
    0 < triangleDiscriminant a b c := by
  have hsumSq : 0 < (a+b)^2-c^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hsum)
      (show 0 < a+b+c by linarith only [ha,hb,hc])]
  exact mul_pos hsumSq (sub_pos.mpr hdiff)

theorem triangle_cosine_mem {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : c < a+b) (hdiff : (a-b)^2 < c^2) :
    triangleCosine a b c ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hden : 0 < 2*a*b := by positivity
  have hsumSq : c^2 < (a+b)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hsum)
      (show 0 < a+b+c by linarith only [ha,hb,hc])]
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith only [hsumSq]
  · apply (div_lt_one hden).mpr
    nlinarith only [hdiff]

theorem triangle_argument_root {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : c < a+b) (hdiff : (a-b)^2 < c^2) :
    Real.sqrt (1-(triangleCosine a b c)^2) =
      Real.sqrt (triangleDiscriminant a b c)/(2*a*b) := by
  have hdelta := triangle_discriminant_pos ha hb hc hsum hdiff
  have hsq := Real.sq_sqrt hdelta.le
  have he : (Real.sqrt (triangleDiscriminant a b c)/(2*a*b))^2 =
      1-(triangleCosine a b c)^2 := by
    unfold triangleCosine
    field_simp [ha.ne',hb.ne']
    rw [hsq]
    unfold triangleDiscriminant
    ring
  rw [← he,Real.sqrt_sq (by positivity)]

theorem hasDerivAt_triangleAngle_right {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : c < a+b) (hdiff : (a-b)^2 < c^2) :
    HasDerivAt (fun x => triangleAngle a x c)
      (-(b^2-a^2+c^2)/(b*Real.sqrt (triangleDiscriminant a b c))) b := by
  have hcos := triangle_cosine_mem ha hb hc hsum hdiff
  have hroot : 0 < Real.sqrt (triangleDiscriminant a b c) :=
    Real.sqrt_pos.mpr (triangle_discriminant_pos ha hb hc hsum hdiff)
  have harg := ((((hasDerivAt_id b).pow 2).const_add (a^2)).sub_const (c^2)).div
    ((hasDerivAt_id b).const_mul (2*a)) (by positivity : 2*a*b ≠ 0)
  have h := (Real.hasDerivAt_arccos (ne_of_gt hcos.1) (ne_of_lt hcos.2)).comp b harg
  convert h using 1
  · rfl
  · rw [triangle_argument_root ha hb hc hsum hdiff]
    simp only [id_eq, Pi.pow_apply]
    field_simp [ha.ne',hb.ne',hroot.ne']; ring

def radialDiscriminantReal (t : ℝ) : ℝ :=
  (((comparisonScale : ℝ)+1)^2-t^2)*(t^2-((comparisonScale : ℝ)-1)^2)
def radialRootReal (t : ℝ) : ℝ := Real.sqrt (radialDiscriminantReal t)
def radialNumeratorReal (t : ℝ) : ℝ := (comparisonScale : ℝ)^2-1-t^2

theorem radial_discriminant_eq (t : ℝ) :
    triangleDiscriminant (comparisonScale : ℝ) t 1 = radialDiscriminantReal t := by
  unfold triangleDiscriminant radialDiscriminantReal
  ring

theorem alpha_domain {t : ℝ}
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < (comparisonScale : ℝ)+1) :
    0 < t ∧ (1 : ℝ) < (comparisonScale : ℝ)+t ∧
      ((comparisonScale : ℝ)-t)^2 < 1 := by
  have hd := comparisonScale_bounds.1
  have hm : 0 < 1-((comparisonScale : ℝ)-t) := by linarith only [hlo]
  have hp : 0 < 1+((comparisonScale : ℝ)-t) := by linarith only [hhi]
  exact ⟨by linarith only [hd,hlo],by linarith only [hd,hlo],
    by nlinarith only [mul_pos hm hp]⟩

theorem radialRootReal_pos {t : ℝ}
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < (comparisonScale : ℝ)+1) :
    0 < radialRootReal t := by
  obtain ⟨ht,hsum,hdiff⟩ := alpha_domain hlo hhi
  apply Real.sqrt_pos.mpr
  rw [← radial_discriminant_eq]
  exact triangle_discriminant_pos (by linarith only [comparisonScale_bounds.1])
    ht (by norm_num) hsum (by simpa only [one_pow] using hdiff)

theorem radialRootReal_sq {t : ℝ}
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < (comparisonScale : ℝ)+1) :
    (radialRootReal t)^2 = radialDiscriminantReal t := by
  exact Real.sq_sqrt (Real.sqrt_pos.mp (radialRootReal_pos hlo hhi)).le

theorem hasDerivAt_alpha {t : ℝ}
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < (comparisonScale : ℝ)+1) :
    HasDerivAt alpha (radialNumeratorReal t/(t*radialRootReal t)) t := by
  obtain ⟨ht,hsum,hdiff⟩ := alpha_domain hlo hhi
  have h := hasDerivAt_triangleAngle_right
    (by linarith only [comparisonScale_bounds.1] : (0 : ℝ) < comparisonScale)
    ht (by norm_num : (0 : ℝ) < 1) hsum (by simpa only [one_pow] using hdiff)
  rw [radial_discriminant_eq] at h
  convert h using 1
  · funext x
    simp only [alpha,triangleAngle,triangleCosine,one_pow]
  · unfold radialNumeratorReal radialRootReal
    norm_num only [one_pow]
    ring

theorem continuousAt_alpha {t : ℝ} (ht : 0 < t) : ContinuousAt alpha t := by
  have hnum : ContinuousAt
      (fun x : ℝ => (comparisonScale : ℝ)^2+x^2-1) t := by fun_prop
  have hden : ContinuousAt (fun x : ℝ => 2*(comparisonScale : ℝ)*x) t := by fun_prop
  have hd : (0 : ℝ) < comparisonScale := by linarith only [comparisonScale_bounds.1]
  exact Real.continuous_arccos.continuousAt.comp
    (hnum.div hden (by positivity : 2*(comparisonScale : ℝ)*t ≠ 0))

def nearU (s t : ℝ) : ℝ := (t-s)/2
def nearM (s t : ℝ) : ℝ := s+nearU s t
def nearH (s t : ℝ) : ℝ := Real.sqrt (1-(nearU s t)^2)
def nearW (s t : ℝ) : ℝ := Real.sqrt ((nearM s t)^2-(1+nearH s t)^2)
def nearLens (s t : ℝ) : ℝ := Real.arcsin ((1+nearH s t)/nearM s t)
def nearLensFirst (s t : ℝ) : ℝ :=
  -(1+nearU s t*s+nearH s t)/(2*nearH s t*nearM s t*nearW s t)

theorem near_domain {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < s+2) :
    0 < nearU s t ∧ nearU s t < 1 ∧ 2 < nearM s t ∧
      0 < nearH s t ∧ nearH s t < 1 ∧ 0 < nearW s t := by
  have ht : 3 < t := by linarith only [comparisonScale_bounds.1,hlo]
  have hu0 : 0 < nearU s t := by dsimp only [nearU]; linarith only [ht,hs.2]
  have hu1 : nearU s t < 1 := by dsimp only [nearU]; linarith only [hhi]
  have hm : 2 < nearM s t := by dsimp only [nearM,nearU]; linarith only [ht,hs.1]
  have hr : 0 < 1-(nearU s t)^2 := by
    nlinarith only [mul_pos (show 0 < 1-nearU s t by linarith only [hu1])
      (show 0 < 1+nearU s t by linarith only [hu0])]
  have hh : 0 < nearH s t := Real.sqrt_pos.mpr hr
  have hhsq : (nearH s t)^2 = 1-(nearU s t)^2 := Real.sq_sqrt hr.le
  have hh1 : nearH s t < 1 := by
    nlinarith only [hhsq,sq_pos_of_pos hu0,hh]
  have hw : 0 < nearW s t := by
    apply Real.sqrt_pos.mpr
    nlinarith only [mul_pos (show 0 < nearM s t-(1+nearH s t) by linarith only [hm,hh1])
      (show 0 < nearM s t+(1+nearH s t) by linarith only [hm,hh])]
  exact ⟨hu0,hu1,hm,hh,hh1,hw⟩

theorem nearH_sq {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < s+2) :
    (nearH s t)^2 = 1-(nearU s t)^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (near_domain hs hlo hhi).2.2.2.1).le

theorem nearW_sq {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < s+2) :
    (nearW s t)^2 = (nearM s t)^2-(1+nearH s t)^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (near_domain hs hlo hhi).2.2.2.2.2).le

theorem near_argument_root {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < s+2) :
    Real.sqrt (1-((1+nearH s t)/nearM s t)^2) = nearW s t/nearM s t := by
  have hdomain := near_domain hs hlo hhi
  have hm : 0 < nearM s t := by linarith only [hdomain.2.2.1]
  have hsquare : (nearW s t/nearM s t)^2 =
      1-((1+nearH s t)/nearM s t)^2 := by
    field_simp [hm.ne']
    rw [nearW_sq hs hlo hhi]
  rw [← hsquare,Real.sqrt_sq (div_nonneg hdomain.2.2.2.2.2.le hm.le)]

theorem hasDerivAt_nearLens {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < s+2) :
    HasDerivAt (nearLens s) (nearLensFirst s t) t := by
  obtain ⟨hu0,hu1,hm2,hh0,hh1,hw0⟩ := near_domain hs hlo hhi
  have hm0 : 0 < nearM s t := by linarith only [hm2]
  have hu : HasDerivAt (nearU s) (1/2) t :=
    ((hasDerivAt_id t).sub_const s).div_const 2
  have hm : HasDerivAt (nearM s) (1/2) t := hu.const_add s
  have hhraw := ((hu.pow 2).const_sub 1).sqrt
    (Real.sqrt_pos.mp hh0).ne'
  have hh : HasDerivAt (nearH s) (-(nearU s t)/(2*nearH s t)) t := by
    convert hhraw using 1
    · rfl
    · dsimp only [nearH, Pi.pow_apply]
      field_simp [hh0.ne']; ring
  have harg : (1+nearH s t)/nearM s t ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor
    · have hp : 0 < (1+nearH s t)/nearM s t := by positivity
      linarith only [hp]
    · exact (div_lt_one hm0).mpr (by linarith only [hm2,hh1])
  have h := (Real.hasDerivAt_arcsin (ne_of_gt harg.1) (ne_of_lt harg.2)).comp t
    ((hh.const_add 1).div hm hm0.ne')
  convert h using 1
  · rfl
  · rw [near_argument_root hs hlo hhi]
    unfold nearLensFirst
    have hh2 := nearH_sq hs hlo hhi
    have hnum : 1+nearU s t*s+nearH s t =
        nearU s t*nearM s t+nearH s t*(1+nearH s t) := by
      dsimp only [nearM]
      nlinarith only [hh2]
    rw [hnum]
    field_simp [hm0.ne',hh0.ne',hw0.ne']; ring

def nearFirst (s t : ℝ) : ℝ :=
  (2*(price : ℝ)*(radialNumeratorReal t/(t*radialRootReal t))+
    nearLensFirst s t)/(2*Real.pi)

theorem hasDerivAt_near {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < s+2) :
    HasDerivAt (near s) (nearFirst s t) t := by
  have hupper : t < (comparisonScale : ℝ)+1 := by
    linarith only [hhi,hs.2,comparisonScale_bounds.1]
  exact (((hasDerivAt_alpha hlo hupper).const_mul (2*(price : ℝ))).add
    (hasDerivAt_nearLens hs hlo hhi)).div_const (2*Real.pi)

theorem continuousAt_near {s t : ℝ} (ht : 0 < t) (hm : 0 < nearM s t) :
    ContinuousAt (near s) t := by
  have hu : ContinuousAt (nearU s) t := by
    exact ((continuousAt_id.sub continuousAt_const).div_const 2)
  have hm' : ContinuousAt (nearM s) t := hu.const_add s
  have hh : ContinuousAt (nearH s) t :=
    (continuousAt_const.sub (hu.pow 2)).sqrt
  have hlens : ContinuousAt (nearLens s) t :=
    Real.continuous_arcsin.continuousAt.comp ((hh.const_add 1).div hm' hm.ne')
  exact (((continuousAt_alpha ht).const_mul (2*(price : ℝ))).add hlens).div_const (2*Real.pi)

theorem continuousOn_near {s hi : ℝ} (hs : 1 ≤ s) :
    ContinuousOn (near s) (Set.Icc (lowerEndpoint : ℝ) hi) := by
  intro t ht
  have hd : (4 : ℝ) < comparisonScale := comparisonScale_bounds.1
  have hlo : (comparisonScale : ℝ)-1 ≤ t := by
    simpa only [lowerEndpoint,Rat.cast_sub,Rat.cast_one] using ht.1
  have ht0 : 0 < t := by linarith only [hd,hlo]
  have hm : 0 < nearM s t := by
    dsimp only [nearM,nearU]
    linarith only [hs,ht0]
  exact (continuousAt_near ht0 hm).continuousWithinAt

theorem near_local_max_root {s : ℚ} {t : ℝ}
    (hs : (s : ℝ) ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < (s : ℝ)+2)
    (hmax : IsLocalMax (near (s : ℝ)) t) :
    eval (nearPolynomial s) t = 0 := by
  have hupper : t < (comparisonScale : ℝ)+1 := by
    linarith only [hhi,hs.2,comparisonScale_bounds.1]
  have ht := (alpha_domain hlo hupper).1
  have hV := radialRootReal_pos hlo hupper
  obtain ⟨_,_,hm2,hH,_,hW⟩ := near_domain hs hlo hhi
  have hM : 0 < nearM (s : ℝ) t := by linarith only [hm2]
  have hz := hmax.hasDerivAt_eq_zero (hasDerivAt_near hs hlo hhi)
  have hclear : nearFirst (s : ℝ) t*
      (2*Real.pi*t*radialRootReal t*(2*nearH (s : ℝ) t*nearM (s : ℝ) t*nearW (s : ℝ) t)) =
      4*(price : ℝ)*radialNumeratorReal t*nearH (s : ℝ) t*nearM (s : ℝ) t*nearW (s : ℝ) t-
        t*radialRootReal t*(1+nearU (s : ℝ) t*(s : ℝ)+nearH (s : ℝ) t) := by
    unfold nearFirst nearLensFirst
    field_simp [Real.pi_ne_zero,ht.ne',hV.ne',hH.ne',hM.ne',hW.ne']; ring
  rw [hz,zero_mul] at hclear
  have hstation : 4*(price : ℝ)*radialNumeratorReal t*nearH (s : ℝ) t*
      nearM (s : ℝ) t*nearW (s : ℝ) t =
      t*radialRootReal t*(1+nearU (s : ℝ) t*(s : ℝ)+nearH (s : ℝ) t) := by
    linarith only [hclear]
  exact near_stationary_zero s t (nearH (s : ℝ) t) (radialRootReal t) (nearW (s : ℝ) t)
    (nearH_sq hs hlo hhi) (radialRootReal_sq hlo hupper) (nearW_sq hs hlo hhi) hstation

def farRoot (s t : ℝ) : ℝ := Real.sqrt (triangleDiscriminant s (t-1) 3)
def farUnitRoot (t : ℝ) : ℝ := Real.sqrt ((t-1)^2-1)
def farAngle (s t : ℝ) : ℝ := triangleAngle s (t-1) 3
def farUnitAngle (t : ℝ) : ℝ := Real.arcsin (1/(t-1))
def farFirst (s t : ℝ) : ℝ :=
  (4*(price : ℝ)*(radialNumeratorReal t/(t*radialRootReal t))-
    ((t-1)^2-s^2+9)/((t-1)*farRoot s t)-1/((t-1)*farUnitRoot t))/(2*Real.pi)

theorem far_domain {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < 31/8) :
    0 < s ∧ 2 < t-1 ∧ (3 : ℝ) < s+(t-1) ∧
      (s-(t-1))^2 < 9 ∧ 0 < farRoot s t ∧ 0 < farUnitRoot t := by
  have ht : 3 < t := by linarith only [comparisonScale_bounds.1,hlo]
  have hs0 : 0 < s := by linarith only [hs.1]
  have hl : 2 < t-1 := by linarith only [ht]
  have hsum : (3 : ℝ) < s+(t-1) := by linarith only [hs.1,hl]
  have hdiff : (s-(t-1))^2 < 9 := by
    have hminus : 0 < 3-(s-(t-1)) := by linarith only [hs.2,hl]
    have hplus : 0 < 3+(s-(t-1)) := by linarith only [hs.1,hhi]
    nlinarith only [mul_pos hminus hplus]
  have hroot : 0 < farRoot s t := Real.sqrt_pos.mpr
    (triangle_discriminant_pos hs0 (by linarith only [hl])
      (by norm_num) hsum (by simpa only [show (3 : ℝ)^2 = 9 by norm_num] using hdiff))
  have hunit : 0 < farUnitRoot t := Real.sqrt_pos.mpr (by nlinarith only [hl])
  exact ⟨hs0,hl,hsum,hdiff,hroot,hunit⟩

theorem farRoot_sq {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < 31/8) :
    (farRoot s t)^2 = (((t-1)+s)^2-9)*(9-((t-1)-s)^2) := by
  have h := Real.sq_sqrt (Real.sqrt_pos.mp (far_domain hs hlo hhi).2.2.2.2.1).le
  change (farRoot s t)^2 = triangleDiscriminant s (t-1) 3 at h
  rw [h]
  unfold triangleDiscriminant
  ring

theorem farUnitRoot_sq {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < 31/8) :
    (farUnitRoot t)^2 = (t-1)^2-1 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (far_domain hs hlo hhi).2.2.2.2.2).le

theorem hasDerivAt_farAngle {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < 31/8) :
    HasDerivAt (farAngle s) (-((t-1)^2-s^2+9)/((t-1)*farRoot s t)) t := by
  obtain ⟨hs0,hl,hsum,hdiff,_,_⟩ := far_domain hs hlo hhi
  have h := (hasDerivAt_triangleAngle_right hs0 (by linarith only [hl])
    (by norm_num : (0 : ℝ) < 3) hsum (by simpa only [show (3 : ℝ)^2 = 9 by norm_num] using hdiff)).comp t
      ((hasDerivAt_id t).sub_const 1)
  simpa only [farAngle,farRoot,Function.comp_apply,id_eq,mul_one,
    show (3 : ℝ)^2 = 9 by norm_num] using! h

theorem hasDerivAt_farUnitAngle {t : ℝ} (ht : 2 < t-1) :
    HasDerivAt farUnitAngle (-1/((t-1)*farUnitRoot t)) t := by
  have hl : 0 < t-1 := by linarith only [ht]
  have hr : 0 < farUnitRoot t := Real.sqrt_pos.mpr (by nlinarith only [ht])
  have hrsq : (farUnitRoot t)^2 = (t-1)^2-1 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hr).le
  have harg : 1/(t-1) ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor
    · have hpos : 0 < 1/(t-1) := by positivity
      linarith only [hpos]
    · exact (div_lt_one hl).mpr (by linarith only [ht])
  have hroot : Real.sqrt (1-(1/(t-1))^2) = farUnitRoot t/(t-1) := by
    have he : (farUnitRoot t/(t-1))^2 = 1-(1/(t-1))^2 := by
      field_simp [hl.ne']
      rw [hrsq]
    rw [← he,Real.sqrt_sq (div_nonneg hr.le hl.le)]
  have h := (Real.hasDerivAt_arcsin (ne_of_gt harg.1) (ne_of_lt harg.2)).comp t
    ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).sub_const 1) hl.ne')
  convert h using 1
  · rfl
  · rw [hroot]
    simp only [id_eq]
    field_simp [hl.ne',hr.ne']; ring

theorem hasDerivAt_far {s t : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < 31/8) :
    HasDerivAt (far s) (farFirst s t) t := by
  have hupper : t < (comparisonScale : ℝ)+1 := by
    linarith only [hhi,comparisonScale_bounds.1]
  have h := ((((hasDerivAt_alpha hlo hupper).const_mul (4*(price : ℝ))).add
    (hasDerivAt_farAngle hs hlo hhi)).add
      (hasDerivAt_farUnitAngle (far_domain hs hlo hhi).2.1)).div_const (2*Real.pi)
  convert h using 1
  · funext x
    have hnum : (x-1)^2+(s^2-9) = s^2+(x-1)^2-(3 : ℝ)^2 := by ring
    simp only [far,farAngle,farUnitAngle,triangleAngle,triangleCosine,Pi.add_apply]
    rw [hnum]
  · unfold farFirst
    ring

theorem continuousAt_far {s t : ℝ} (hs : 0 < s) (ht : 2 < t-1) :
    ContinuousAt (far s) t := by
  have ht0 : 0 < t := by linarith only [ht]
  have hl : 0 < t-1 := by linarith only [ht]
  have hnum : ContinuousAt (fun x : ℝ => (x-1)^2+(s^2-9)) t := by fun_prop
  have hden : ContinuousAt (fun x : ℝ => 2*s*(x-1)) t := by fun_prop
  have hangle := Real.continuous_arccos.continuousAt.comp
    (hnum.div hden (by positivity : 2*s*(t-1) ≠ 0))
  have hunit : ContinuousAt farUnitAngle t := Real.continuous_arcsin.continuousAt.comp
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hl.ne')
  exact ((((continuousAt_alpha ht0).const_mul (4*(price : ℝ))).add hangle).add hunit).div_const
    (2*Real.pi)

theorem continuousOn_far {s hi : ℝ} (hs : 1 ≤ s) :
    ContinuousOn (far s) (Set.Icc (lowerEndpoint : ℝ) hi) := by
  intro t ht
  have hlo : (comparisonScale : ℝ)-1 ≤ t := by
    simpa only [lowerEndpoint,Rat.cast_sub,Rat.cast_one] using ht.1
  have hl : 2 < t-1 := by linarith only [comparisonScale_bounds.1,hlo]
  exact (continuousAt_far (by linarith only [hs]) hl).continuousWithinAt

theorem far_local_max_root {s : ℚ} {t : ℝ}
    (hs : (s : ℝ) ∈ Set.Icc (1 : ℝ) (3/2))
    (hlo : (comparisonScale : ℝ)-1 < t) (hhi : t < 31/8)
    (hmax : IsLocalMax (far (s : ℝ)) t) :
    eval (farPolynomial s) t = 0 := by
  have hupper : t < (comparisonScale : ℝ)+1 := by
    linarith only [hhi,comparisonScale_bounds.1]
  have ht := (alpha_domain hlo hupper).1
  have hV := radialRootReal_pos hlo hupper
  obtain ⟨_,hl2,_,_,hW,hH⟩ := far_domain hs hlo hhi
  have hl : 0 < t-1 := by linarith only [hl2]
  have hz := hmax.hasDerivAt_eq_zero (hasDerivAt_far hs hlo hhi)
  have hclear : farFirst (s : ℝ) t*
      (2*Real.pi*t*radialRootReal t*(t-1)*farRoot (s : ℝ) t*farUnitRoot t) =
      4*(price : ℝ)*radialNumeratorReal t*(t-1)*farRoot (s : ℝ) t*farUnitRoot t-
        t*radialRootReal t*((t-1)^2-(s : ℝ)^2+9)*farUnitRoot t-
        t*radialRootReal t*farRoot (s : ℝ) t := by
    unfold farFirst
    field_simp [Real.pi_ne_zero,ht.ne',hV.ne',hl.ne',hW.ne',hH.ne']
  rw [hz,zero_mul] at hclear
  have hstation : 4*(price : ℝ)*radialNumeratorReal t*(t-1)*
      farRoot (s : ℝ) t*farUnitRoot t =
      t*radialRootReal t*((t-1)^2-(s : ℝ)^2+9)*farUnitRoot t+
        t*radialRootReal t*farRoot (s : ℝ) t := by
    linarith only [hclear]
  exact far_stationary_zero s t (radialRootReal t) (farRoot (s : ℝ) t) (farUnitRoot t)
    (radialRootReal_sq hlo hupper) (farRoot_sq hs hlo hhi) (farUnitRoot_sq hs hlo hhi) hstation

theorem near_global_upper {s upper : ℚ} {segments : List Segment}
    {cs : List Certificate}
    (hs : (1 : ℚ) ≤ s ∧ s ≤ 3/2)
    (hcover : checkFrom (nearPolynomial s) (s+2) lowerEndpoint segments = true)
    (hne : segments ≠ [])
    (hvalues : checkList (nearExpression s) upper
      (rootInputs lowerEndpoint (s+2) segments) cs = true)
    {t : ℝ} (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) ((s+2 : ℚ) : ℝ)) :
    near (s : ℝ) t ≤ (upper : ℝ) := by
  have hsR : (s : ℝ) ∈ Set.Icc (1 : ℝ) (3/2) := by
    refine ⟨?_, ?_⟩
    · simpa only [Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hs.1
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hs.2
  have hf : evaluate (nearExpression s) = near (s : ℝ) := funext (evaluate_near s)
  have hc : ContinuousOn (evaluate (nearExpression s))
      (Set.Icc (lowerEndpoint : ℝ) ((s+2 : ℚ) : ℝ)) := by
    rw [hf]
    exact continuousOn_near hsR.1
  have hstationary (x : ℝ) (hx : x ∈ Set.Ioo (lowerEndpoint : ℝ) ((s+2 : ℚ) : ℝ))
      (hmax : IsLocalMax (evaluate (nearExpression s)) x) : eval (nearPolynomial s) x = 0 := by
    rw [hf] at hmax
    have hlo : (comparisonScale : ℝ)-1 < x := by
      simpa only [lowerEndpoint,Rat.cast_sub,Rat.cast_one] using hx.1
    have hhi : x < (s : ℝ)+2 := by exact_mod_cast hx.2
    exact near_local_max_root hsR hlo hhi hmax
  have h := DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMaximum.expression_global_upper hcover hne hvalues hc hstationary ht
  rwa [hf] at h

theorem far_global_upper {s finish upper : ℚ} {segments : List Segment}
    {cs : List Certificate}
    (hs : (1 : ℚ) ≤ s ∧ s ≤ 3/2) (hfinish : finish ≤ 31/8)
    (hcover : checkFrom (farPolynomial s) finish lowerEndpoint segments = true)
    (hne : segments ≠ [])
    (hvalues : checkList (farExpression s) upper
      (rootInputs lowerEndpoint finish segments) cs = true)
    {t : ℝ} (ht : t ∈ Set.Icc (lowerEndpoint : ℝ) (finish : ℝ)) :
    far (s : ℝ) t ≤ (upper : ℝ) := by
  have hsR : (s : ℝ) ∈ Set.Icc (1 : ℝ) (3/2) := by
    refine ⟨?_, ?_⟩
    · simpa only [Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hs.1
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hs.2
  have hf : evaluate (farExpression s) = far (s : ℝ) := funext (evaluate_far s)
  have hc : ContinuousOn (evaluate (farExpression s))
      (Set.Icc (lowerEndpoint : ℝ) (finish : ℝ)) := by
    rw [hf]
    exact continuousOn_far hsR.1
  have hfinishR : (finish : ℝ) ≤ 31/8 := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hfinish
    norm_num only [Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hstationary (x : ℝ) (hx : x ∈ Set.Ioo (lowerEndpoint : ℝ) (finish : ℝ))
      (hmax : IsLocalMax (evaluate (farExpression s)) x) : eval (farPolynomial s) x = 0 := by
    rw [hf] at hmax
    have hlo : (comparisonScale : ℝ)-1 < x := by
      simpa only [lowerEndpoint,Rat.cast_sub,Rat.cast_one] using hx.1
    exact far_local_max_root hsR hlo (hx.2.trans_le hfinishR) hmax
  have h := DiskCovering.N23.Lower.Residual.R1.FiveRootPeakMaximum.expression_global_upper hcover hne hvalues hc hstationary ht
  rwa [hf] at h

theorem far_endpoint_upper {finish : ℚ}
    (hfinish : 0 ≤ finish ∧ comparisonScale^2-1 ≤ finish^2) :
    Real.sqrt ((comparisonScale : ℝ)^2-1) ≤ (finish : ℝ) := by
  have hf0 : (0 : ℝ) ≤ finish := by exact_mod_cast hfinish.1
  have hfsq : (comparisonScale : ℝ)^2-1 ≤ (finish : ℝ)^2 := by
    exact_mod_cast hfinish.2
  have hd0 : 0 ≤ (comparisonScale : ℝ)^2-1 := by
    nlinarith only [comparisonScale_bounds.1]
  have hs := Real.sq_sqrt hd0
  have hn := Real.sqrt_nonneg ((comparisonScale : ℝ)^2-1)
  nlinarith only [hs,hn,hf0,hfsq]

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootPeakCalculus
