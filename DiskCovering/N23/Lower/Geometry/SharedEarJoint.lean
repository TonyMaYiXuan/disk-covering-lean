module

public import DiskCovering.N23.Lower.Geometry.RadialRatioPoleLower
public import DiskCovering.N23.Lower.Geometry.EarJointEnvelope

@[expose] public section

/-! The common two-arc term in the shared normal/patch and shared
patch/patch bounds.  A shift at most 3/2 is allowed, so the same proof
also handles the stronger denominator obtained from the 7/4 separation.
The supporting plane keeps the two original arcs as separate variables. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarJoint
open Root (U U_pos)

open Energy.SupportCapacity
noncomputable section

def inverseRatio (x : ℝ) : ℝ := x*(x^2-(3/2)^2)/(2*x^2-(3/2)^2)
def radial (shift a : ℝ) : ℝ := radialT U a-shift
def mean (shift a b : ℝ) : ℝ := (radial shift a+radial shift b)/2
def value (shift a b : ℝ) : ℝ := profile 0 (3/2) (mean shift a b)
def first (shift a b v w : ℝ) : ℝ :=
  profileFirst 0 (3/2) (mean shift a b)*
    (radialFirst U a*v+radialFirst U b*w)/2
def second (shift a b v w : ℝ) : ℝ :=
  profileFirst 0 (3/2) (mean shift a b)*
    ((radialSecond U a*v^2+radialSecond U b*w^2)/2-
      profileRatio 0 (3/2) (mean shift a b)*
        ((radialFirst U a*v+radialFirst U b*w)/2)^2)
def firstLeft (shift a b : ℝ) : ℝ :=
  profileFirst 0 (3/2) (mean shift a b)*radialFirst U a/2
def firstRight (shift a b : ℝ) : ℝ :=
  profileFirst 0 (3/2) (mean shift a b)*radialFirst U b/2

theorem radial_gt {shift a : ℝ} (hshift : shift ≤ 3/2)
    (ha : a ∈ physicalDomain U) : 3/2 < radial shift a := by
  have h := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  dsimp only [radial]
  linarith only [h,hshift]

theorem mean_gt {shift a b : ℝ} (hshift : shift ≤ 3/2)
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    3/2 < mean shift a b := by
  have hx := radial_gt hshift ha
  have hy := radial_gt hshift hb
  dsimp only [mean]
  linarith only [hx,hy]

theorem inverseRatio_pos {x : ℝ} (hx : 3/2 < x) : 0 < inverseRatio x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hsq : 0 < x^2-(3/2)^2 := by
    nlinarith only [mul_pos (show 0 < x-3/2 by linarith only [hx])
      (show 0 < x+3/2 by linarith only [hx])]
  unfold inverseRatio
  exact div_pos (mul_pos hx0 hsq) (by nlinarith only [hsq])

theorem inverseRatio_identity {x : ℝ} (hx : 3/2 < x) :
    inverseRatio x*profileRatio 0 (3/2) x = 1 := by
  have hx0 : x ≠ 0 := by linarith only [hx]
  have hm : x-3/2 ≠ 0 := by linarith only [hx]
  have hp : x+3/2 ≠ 0 := by linarith only [hx]
  have hd : 2*x^2-(3/2)^2 ≠ 0 := by nlinarith only [sq_nonneg (x-3/2),hx]
  have hr : profileRatio 0 (3/2) x =
      (2*x^2-(3/2)^2)/(x*(x-3/2)*(x+3/2)) := by
    unfold profileRatio
    simp only [sub_zero]
    generalize hL : x-3/2 = L at hm ⊢
    generalize hH : x+3/2 = H at hp ⊢
    field_simp [hx0, hm, hp]
    subst L H
    ring
  rw [hr]
  unfold inverseRatio
  rw [show x*(x^2-(3/2)^2) = x*(x-3/2)*(x+3/2) by ring]
  rw [div_mul_div_comm, mul_comm (x*(x-3/2)*(x+3/2))]
  exact div_self (mul_ne_zero hd (mul_ne_zero (mul_ne_zero hx0 hm) hp))

theorem inverseRatio_midpoint {x y : ℝ} (hx : 3/2 < x) (hy : 3/2 < y) :
    inverseRatio x+inverseRatio y ≤ 2*inverseRatio ((x+y)/2) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hy0 : 0 < y := by linarith only [hy]
  have hdx : 0 < 2*x^2-(3/2)^2 := by nlinarith only [sq_nonneg (x-3/2),hx]
  have hdy : 0 < 2*y^2-(3/2)^2 := by nlinarith only [sq_nonneg (y-3/2),hy]
  have hdm : 0 < (x+y)^2-2*(3/2)^2 := by
    nlinarith only [sq_nonneg (x+y-3),hx,hy]
  have hdm' : 2*((x+y)/2)^2-(3/2)^2 ≠ 0 := by nlinarith only [hdm]
  have hid : 2*inverseRatio ((x+y)/2)-inverseRatio x-inverseRatio y =
      (3/2)^2*(x+y)*(2*x*y+3*(3/2)^2)*(x-y)^2 /
        (2*(2*x^2-(3/2)^2)*(2*y^2-(3/2)^2)*((x+y)^2-2*(3/2)^2)) := by
    unfold inverseRatio
    rw [show (x+y)^2-2*(3/2)^2 = 2*(2*((x+y)/2)^2-(3/2)^2) by ring]
    generalize hX : 2*x^2-(3/2)^2 = X at hdx ⊢
    generalize hY : 2*y^2-(3/2)^2 = Y at hdy ⊢
    generalize hM : 2*((x+y)/2)^2-(3/2)^2 = M at hdm' ⊢
    field_simp [hdx.ne', hdy.ne', hdm']
    subst X Y M
    ring
  have hn : 0 ≤ (3/2 : ℝ)^2*(x+y)*(2*x*y+3*(3/2)^2)*(x-y)^2 := by
    positivity
  have hden : 0 < 2*(2*x^2-(3/2)^2)*(2*y^2-(3/2)^2)*
      ((x+y)^2-2*(3/2)^2) := by positivity
  have hnonneg := div_nonneg hn hden.le
  linarith only [hid,hnonneg]

theorem shifted_ratio_lt {shift a : ℝ} (hshift : shift ≤ 3/2)
    (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    profileRatio 0 (3/2) (radial shift a) <
      radialRatio (radialT U a) (radialK U a) := by
  let T := radialT U a
  have hT : 3 < T := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have h₀ : 1/(T-shift) ≤ 1/(T-3/2) := by
    apply one_div_le_one_div_of_le (by linarith only [hT])
    linarith only [hshift]
  have h₁ : 1/(2*(T-shift-3/2)) ≤ 1/(2*(T-3)) := by
    apply one_div_le_one_div_of_le (by linarith only [hT])
    linarith only [hshift]
  have h₂ : 1/(2*(T-shift+3/2)) ≤ 1/(2*(T-3/2)) := by
    apply one_div_le_one_div_of_le (by linarith only [hT])
    linarith only [hshift]
  have hp := DiskCovering.N23.Lower.Geometry.RadialRatioPoleLower.actual_three_halves_normalization ha
  have he : 1/(T-3/2)+1/(2*(T-3/2)) = 3/(2*(T-3/2)) := by
    field_simp [show T-3/2 ≠ 0 by linarith only [hT]]
    ring
  unfold profileRatio radial
  simp only [sub_zero]
  linarith only [h₀,h₁,h₂,hp,he]

theorem radial_curvature {shift a : ℝ} (hshift : shift ≤ 3/2)
    (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    0 < radialSecond U a ∧
      (radialFirst U a)^2 ≤ inverseRatio (radial shift a)*radialSecond U a := by
  have hx := radial_gt hshift ⟨ha.1.le,ha.2.le⟩
  have hh := inverseRatio_pos hx
  have hid := inverseRatio_identity hx
  have hc := mul_lt_mul_of_pos_left (shifted_ratio_lt hshift ha) hh
  have hr : 1 < inverseRatio (radial shift a)*
      radialRatio (radialT U a) (radialK U a) := by
    linarith only [hc,hid]
  have hfirst := (DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2
  have hsq := sq_pos_of_pos hfirst
  have hm := mul_lt_mul_of_pos_right hr hsq
  have he := DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha
  have hlarge : (radialFirst U a)^2 <
      inverseRatio (radial shift a)*radialSecond U a := by
    rw [he]
    nlinarith only [hm]
  have hpos : 0 < radialSecond U a := by
    by_contra hn
    have hm' := mul_nonpos_of_nonneg_of_nonpos hh.le (le_of_not_gt hn)
    linarith only [hlarge,hsq,hm']
  exact ⟨hpos,hlarge.le⟩

theorem hasDerivAt_mean_comp {a b : ℝ → ℝ} {shift s v w : ℝ}
    (ha : HasDerivAt a v s) (hb : HasDerivAt b w s)
    (haD : a s ∈ Set.Ico 0 (maxArc U)) (hbD : b s ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt (fun t => mean shift (a t) (b t))
      ((radialFirst U (a s)*v+radialFirst U (b s)*w)/2) s := by
  have hleft := ((hasDerivAt_radialT U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos haD)).comp s ha).sub_const shift
  have hright := ((hasDerivAt_radialT U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos hbD)).comp s hb).sub_const shift
  exact (hleft.add hright).div_const 2

theorem hasDerivAt_value_comp {a b : ℝ → ℝ} {shift s v w : ℝ}
    (ha : HasDerivAt a v s) (hb : HasDerivAt b w s)
    (hshift : shift ≤ 3/2)
    (haD : a s ∈ Set.Ico 0 (maxArc U)) (hbD : b s ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt (fun t => value shift (a t) (b t))
      (first shift (a s) (b s) v w) s := by
  have hm := mean_gt hshift ⟨haD.1,haD.2.le⟩ ⟨hbD.1,hbD.2.le⟩
  have h := (hasDerivAt_profile (by norm_num : (0 : ℝ) < 3/2)
    (by rwa [sub_zero])).comp s
      (hasDerivAt_mean_comp ha hb haD hbD)
  convert h using 1 <;> first | rfl | (dsimp only [first]; ring)

theorem hasDerivAt_first_comp {a b : ℝ → ℝ} {shift s v w : ℝ}
    (ha : HasDerivAt a v s) (hb : HasDerivAt b w s)
    (hshift : shift ≤ 3/2)
    (haD : a s ∈ Set.Ico 0 (maxArc U)) (hbD : b s ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt (fun t => first shift (a t) (b t) v w)
      (second shift (a s) (b s) v w) s := by
  have hm := mean_gt hshift ⟨haD.1,haD.2.le⟩ ⟨hbD.1,hbD.2.le⟩
  have hp := (hasDerivAt_profileFirst (by norm_num : (0 : ℝ) < 3/2)
    (by rwa [sub_zero])).comp s
      (hasDerivAt_mean_comp ha hb haD hbD)
  have hleft := ((hasDerivAt_radialFirst U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos haD)).comp s ha).mul_const v
  have hright := ((hasDerivAt_radialFirst U_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos hbD)).comp s hb).mul_const w
  have h := (hp.mul (hleft.add hright)).div_const 2
  convert h using 1 <;> first | rfl | (simp only [second,profileSecond,Function.comp_apply,Pi.add_apply]; ring)

private theorem weighted_two {A B x y v w : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (x*v+y*w)^2 ≤ (x^2/A+y^2/B)*(A*v^2+B*w^2) := by
  have hid : ((x^2/A+y^2/B)*(A*v^2+B*w^2)-(x*v+y*w)^2)*(A*B) =
      (B*x*w-A*y*v)^2 := by
    field_simp [hA.ne',hB.ne']
    ring
  have hp : 0 ≤ ((x^2/A+y^2/B)*(A*v^2+B*w^2)-(x*v+y*w)^2)*(A*B) := by
    rw [hid]
    exact sq_nonneg _
  by_contra hn
  have hd : (x^2/A+y^2/B)*(A*v^2+B*w^2)-(x*v+y*w)^2 < 0 := by linarith
  have hneg := mul_neg_of_neg_of_pos hd (mul_pos hA hB)
  linarith only [hp,hneg]

theorem second_nonpos {shift a b v w : ℝ} (hshift : shift ≤ 3/2)
    (ha : a ∈ Set.Ioo 0 (maxArc U)) (hb : b ∈ Set.Ioo 0 (maxArc U)) :
    second shift a b v w ≤ 0 := by
  obtain ⟨hA,hx⟩ := radial_curvature hshift ha
  obtain ⟨hB,hy⟩ := radial_curvature hshift hb
  have hm := mean_gt hshift ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩
  have hh := inverseRatio_pos hm
  have hid := inverseRatio_identity hm
  have hmean := inverseRatio_midpoint
    (radial_gt hshift ⟨ha.1.le,ha.2.le⟩)
    (radial_gt hshift ⟨hb.1.le,hb.2.le⟩)
  change inverseRatio (radial shift a) + inverseRatio (radial shift b) ≤
    2*inverseRatio (mean shift a b) at hmean
  have hrat : (radialFirst U a)^2/radialSecond U a+
      (radialFirst U b)^2/radialSecond U b ≤ 2*inverseRatio (mean shift a b) := by
    have hx' := (div_le_iff₀ hA).mpr hx
    have hy' := (div_le_iff₀ hB).mpr hy
    linarith only [hx',hy',hmean]
  have hcs := weighted_two (x := radialFirst U a) (y := radialFirst U b)
    (v := v) (w := w) hA hB
  have hsum : 0 ≤ radialSecond U a*v^2+radialSecond U b*w^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrat hsum
  have hsq : ((radialFirst U a*v+radialFirst U b*w)/2)^2 ≤
      inverseRatio (mean shift a b)*((radialSecond U a*v^2+radialSecond U b*w^2)/2) := by
    nlinarith only [hcs,hmul]
  have he : profileRatio 0 (3/2) (mean shift a b) =
      1/inverseRatio (mean shift a b) := by
    apply (eq_div_iff hh.ne').mpr
    nlinarith only [hid]
  have hquot : profileRatio 0 (3/2) (mean shift a b)*
      ((radialFirst U a*v+radialFirst U b*w)/2)^2 ≤
      (radialSecond U a*v^2+radialSecond U b*w^2)/2 := by
    rw [he]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hh).mpr (by nlinarith only [hsq])
  have hp := profileFirst_neg (by norm_num : (0 : ℝ) < 3/2)
    (by rwa [sub_zero])
  exact mul_nonpos_of_nonpos_of_nonneg hp.le (sub_nonneg.mpr hquot)

theorem continuous_comp {a b : ℝ → ℝ} {shift s : ℝ}
    (hshift : shift ≤ 3/2) (ha : ContinuousAt a s) (hb : ContinuousAt b s)
    (haD : a s ∈ physicalDomain U) (hbD : b s ∈ physicalDomain U) :
    ContinuousAt (fun t => value shift (a t) (b t)) s := by
  have hleft := ((continuous_radialT U).continuousAt.comp ha).sub_const shift
  have hright := ((continuous_radialT U).continuousAt.comp hb).sub_const shift
  have hm := mean_gt hshift haD hbD
  have hmean := (hleft.add hright).div_const 2
  have hquot : ContinuousAt (fun t => (3/2 : ℝ)/mean shift (a t) (b t)) s :=
    continuousAt_const.div hmean (by
      have hp : 0 < mean shift (a s) (b s) := by linarith only [hm]
      exact hp.ne')
  simpa only [value,profile,sub_zero,Function.comp_apply] using!
    (Real.continuous_arcsin.continuousAt.comp hquot).div_const Real.pi

theorem le_tangent {shift a₀ b₀ a b : ℝ}
    (hshift : shift ≤ 3/2)
    (ha₀ : a₀ ∈ Set.Ioo 0 (maxArc U)) (hb₀ : b₀ ∈ Set.Ioo 0 (maxArc U))
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    value shift a b ≤ value shift a₀ b₀+
      firstLeft shift a₀ b₀*(a-a₀)+firstRight shift a₀ b₀*(b-b₀) := by
  let f := fun t : ℝ => value shift
    (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment a₀ a t) (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment b₀ b t)
  let f₁ := fun t : ℝ => first shift
    (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment a₀ a t) (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment b₀ b t) (a-a₀) (b-b₀)
  let f₂ := fun t : ℝ => second shift
    (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment a₀ a t) (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment b₀ b t) (a-a₀) (b-b₀)
  have hD (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :=
    And.intro (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment_interior ha₀ ha ht)
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment_interior hb₀ hb ht)
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (continuous_comp hshift
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.hasDerivAt_segment a₀ a t).continuousAt
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.hasDerivAt_segment b₀ b t).continuousAt
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment_closed ⟨ha₀.1.le,ha₀.2.le⟩ ha ht)
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment_closed ⟨hb₀.1.le,hb₀.2.le⟩ hb ht)).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : HasDerivAt f (f₁ t) t := by
    exact hasDerivAt_value_comp
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.hasDerivAt_segment a₀ a t)
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.hasDerivAt_segment b₀ b t) hshift
      ⟨(hD t ht).1.1.le,(hD t ht).1.2⟩ ⟨(hD t ht).2.1.le,(hD t ht).2.2⟩
  have hd₂ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt f₁ (f₂ t) t := by
    exact hasDerivAt_first_comp
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.hasDerivAt_segment a₀ a t)
      (DiskCovering.N23.Lower.Geometry.EarJointEnvelope.hasDerivAt_segment b₀ b t) hshift
      ⟨(hD t ⟨ht.1.le,ht.2⟩).1.1.le,(hD t ⟨ht.1.le,ht.2⟩).1.2⟩
      ⟨(hD t ⟨ht.1.le,ht.2⟩).2.1.le,(hD t ⟨ht.1.le,ht.2⟩).2.2⟩
  have hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hcont
      (fun t ht => (hd t (by
        have hi : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
        exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
      (fun t ht => (hd₂ t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
    intro t ht
    have hi : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
    exact second_nonpos hshift (hD t ⟨hi.1.le,hi.2⟩).1 (hD t ⟨hi.1.le,hi.2⟩).2
  have hslope := hc.slope_le_of_hasDerivAt
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (by norm_num : (0 : ℝ) < 1) (hd 0 (by norm_num))
  have hf₀ : f 0 = value shift a₀ b₀ := by
    simp only [f,DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment,zero_mul,add_zero]
  have hf₁ : f 1 = value shift a b := by
    dsimp only [f,DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment]
    congr 1 <;> ring
  have hfirst : f₁ 0 = firstLeft shift a₀ b₀*(a-a₀)+
      firstRight shift a₀ b₀*(b-b₀) := by
    dsimp only [f₁,DiskCovering.N23.Lower.Geometry.EarJointEnvelope.segment]
    simp only [zero_mul,add_zero]
    unfold first firstLeft firstRight
    ring
  rw [slope_def_field,hf₀,hf₁,hfirst] at hslope
  norm_num only [sub_zero,div_one] at hslope
  linarith only [hslope]

end
end DiskCovering.N23.Lower.Geometry.SharedEarJoint
