module

public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Rod.Triangulation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
An angular edge weight with a continuous formula away from the edge itself.
Using the half-angle denominator avoids choosing a global polar branch.
The weight is evaluated on the reduced III boundary, whose edges have
already been proved to avoid the origin.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep
open Geometry.Rod (orient)
open Geometry.Basic (InTriangle blend cross dot length length_nonneg length_sq sqNorm sqNorm_pos vadd vsmul vsub)

open Geometry.Basic.VectorAngle
noncomputable section

def denominator (u v : Point) : ℝ := length u*length v+dot u v

def step (u v : Point) : ℝ :=
  2*Real.arctan (cross u v/denominator u v)

def triangleWeight (u v w : Point) : ℝ := step u v+step v w+step w u

theorem denominator_nonneg (u v : Point) : 0 ≤ denominator u v := by
  have hab : 0 ≤ length u*length v := mul_nonneg (length_nonneg u) (length_nonneg v)
  have hid : (dot u v)^2+(cross u v)^2 = (length u*length v)^2 := by
    rw [mul_pow,length_sq,length_sq]
    dsimp [dot,cross,sqNorm]
    ring
  unfold denominator
  nlinarith [sq_nonneg (cross u v)]

theorem denominator_pos_of_cross {u v : Point} (hc : cross u v ≠ 0) :
    0 < denominator u v := by
  have hn := denominator_nonneg u v
  have hid : (dot u v)^2+(cross u v)^2 = (length u*length v)^2 := by
    rw [mul_pow,length_sq,length_sq]
    dsimp [dot,cross,sqNorm]
    ring
  have hs := sq_pos_of_ne_zero hc
  by_contra hnot
  have hz : denominator u v = 0 := le_antisymm (le_of_not_gt hnot) hn
  have hd : dot u v = -(length u*length v) := by unfold denominator at hz; linarith
  rw [hd] at hid
  nlinarith

/-- The denominator vanishes only when the closed segment passes through
zero.  Thus collinear endpoints on the same ray cause no discontinuity. -/
theorem denominator_pos_of_segment
    {u v : Point} (havoid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → blend t u v ≠ (0,0)) :
    0 < denominator u v := by
  have hu : u ≠ (0,0) := by simpa [blend] using havoid 1 (by norm_num) (by norm_num)
  have hv : v ≠ (0,0) := by simpa [blend] using havoid 0 (by norm_num) (by norm_num)
  have ha : 0 < length u := Real.sqrt_pos.mpr (sqNorm_pos u hu)
  have hb : 0 < length v := Real.sqrt_pos.mpr (sqNorm_pos v hv)
  have hn := denominator_nonneg u v
  by_contra hnot
  have hzero : denominator u v = 0 := le_antisymm (le_of_not_gt hnot) hn
  have hdot : dot u v = -(length u*length v) := by
    unfold denominator at hzero
    linarith
  let z := vadd (vsmul (length v) u) (vsmul (length u) v)
  have hzNorm : sqNorm z = 0 := by
    have hid : sqNorm z = (length v)^2*sqNorm u+(length u)^2*sqNorm v+
        2*length u*length v*dot u v := by
      dsimp [z,vadd,vsmul,sqNorm,dot]
      ring
    rw [hid,← length_sq u,← length_sq v,hdot]
    ring
  have hz : z = (0,0) := by
    have hx := sq_nonneg z.1
    have hy := sq_nonneg z.2
    dsimp [sqNorm] at hzNorm
    apply Prod.ext <;> dsimp <;> nlinarith
  let t := length v/(length u+length v)
  have hab : 0 < length u+length v := add_pos ha hb
  have ht0 : 0 ≤ t := div_nonneg hb.le hab.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hab).2 (by linarith)
  apply havoid t ht0 ht1
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  dsimp [z,vadd,vsmul] at hx hy
  apply Prod.ext
  · dsimp [blend,t]
    field_simp [hab.ne']
    nlinarith only [hx]
  · dsimp [blend,t]
    field_simp [hab.ne']
    nlinarith only [hy]

theorem step_swap (u v : Point) : step v u = -step u v := by
  have hc : cross v u = -cross u v := by dsimp [cross]; ring
  have hd : denominator v u = denominator u v := by dsimp [denominator,dot]; ring
  unfold step
  rw [hc,hd,neg_div,Real.arctan_neg]
  ring

/-- The smooth formula has the expected principal positive angle on a
positive cone.  Only elementary half-angle identities are used. -/
theorem step_eq_angle {u v : Point} (hc : 0 < cross u v) :
    step u v = angle u v := by
  let θ := angle u v
  have hθ := angle_pos_lt_pi_of_cross_pos hc
  have hu := (lengths_pos_of_cross_pos hc).1
  have hv := (lengths_pos_of_cross_pos hc).2
  have hp : 0 < length u*length v := mul_pos hu hv
  have hhalf0 : -(Real.pi/2) < θ/2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hhalf1 : θ/2 < Real.pi/2 := by dsimp [θ]; linarith
  have hcos : 0 < Real.cos (θ/2) := Real.cos_pos_of_mem_Ioo ⟨hhalf0,hhalf1⟩
  have hsinD : Real.sin θ = 2*Real.sin (θ/2)*Real.cos (θ/2) := by
    simpa only [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hcosD : 1+Real.cos θ = 2*Real.cos (θ/2)^2 := by
    have h := Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2)=θ by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hnum : cross u v = length u*length v*(2*Real.sin (θ/2)*Real.cos (θ/2)) := by
    rw [cross_eq_of_nonneg hc.le, hsinD]
  have hden : denominator u v = length u*length v*(2*Real.cos (θ/2)^2) := by
    calc
      denominator u v = length u*length v*(1+Real.cos θ) := by
        unfold denominator
        rw [gram]
        change length u*length v+length u*length v*Real.cos θ = _
        ring
      _ = _ := by rw [hcosD]
  have hquot : cross u v/denominator u v = Real.tan (θ/2) := by
    rw [hnum,hden,Real.tan_eq_sin_div_cos]
    field_simp [hu.ne',hv.ne',hcos.ne']
  unfold step
  rw [hquot,Real.arctan_tan hhalf0 hhalf1]
  dsimp [θ]
  ring

theorem step_eq_neg_angle {u v : Point} (hc : cross u v < 0) :
    step u v = -angle u v := by
  have hc' : 0 < cross v u := by dsimp [cross] at *; linarith
  have h := step_eq_angle hc'
  rw [step_swap,angle_symm] at h
  linarith

theorem triangleWeight_cyclic (u v w : Point) :
    triangleWeight u v w = triangleWeight v w u := by unfold triangleWeight; ring

theorem triangleWeight_all_positive {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) (hwu : 0 < cross w u) :
    triangleWeight u v w = 2*Real.pi := by
  rw [triangleWeight,step_eq_angle huv,step_eq_angle hvw,step_eq_angle hwu]
  exact three_angles_eq_two_pi huv hvw hwu

theorem triangleWeight_two_positive {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) (hwu : cross w u < 0) :
    triangleWeight u v w = 0 := by
  have huw : 0 < cross u w := by dsimp [cross] at *; linarith
  have h := angle_add_of_cross_pos huv hvw huw
  rw [triangleWeight,step_eq_angle huv,step_eq_angle hvw,step_eq_neg_angle hwu]
  rw [angle_symm w u]
  linarith

theorem triangleWeight_one_positive {u v w : Point}
    (huv : 0 < cross u v) (hvw : cross v w < 0) (hwu : cross w u < 0) :
    triangleWeight u v w = 0 := by
  have huw : 0 < cross u w := by dsimp [cross] at *; linarith
  have hwv : 0 < cross w v := by dsimp [cross] at *; linarith
  have h := angle_add_of_cross_pos huw hwv huv
  rw [triangleWeight,step_eq_angle huv,step_eq_neg_angle hvw,step_eq_neg_angle hwu]
  rw [angle_symm v w,angle_symm w u]
  linarith

/-- A positively oriented triangle has nonnegative angular weight at any
point off its three supporting lines.  No disjointness of faces is needed
for this assertion. -/
theorem triangleWeight_nonneg {u v w : Point}
    (harea : 0 < orient u v w)
    (huv : cross u v ≠ 0) (hvw : cross v w ≠ 0) (hwu : cross w u ≠ 0) :
    0 ≤ triangleWeight u v w := by
  have hsum : 0 < cross u v+cross v w+cross w u := by
    have hid : orient u v w = cross u v+cross v w+cross w u := by
      dsimp [orient,cross,vsub]
      ring
    rwa [hid] at harea
  by_cases hab : 0 < cross u v
  · by_cases hbc : 0 < cross v w
    · by_cases hca : 0 < cross w u
      · rw [triangleWeight_all_positive hab hbc hca]
        positivity
      · rw [triangleWeight_two_positive hab hbc (lt_of_le_of_ne (le_of_not_gt hca) hwu)]
    · have hbc' : cross v w < 0 := lt_of_le_of_ne (le_of_not_gt hbc) hvw
      by_cases hca : 0 < cross w u
      · rw [triangleWeight_cyclic u v w,triangleWeight_cyclic v w u,
          triangleWeight_two_positive hca hab hbc']
      · rw [triangleWeight_one_positive hab hbc'
          (lt_of_le_of_ne (le_of_not_gt hca) hwu)]
  · have hab' : cross u v < 0 := lt_of_le_of_ne (le_of_not_gt hab) huv
    by_cases hbc : 0 < cross v w
    · by_cases hca : 0 < cross w u
      · rw [triangleWeight_cyclic u v w,triangleWeight_two_positive hbc hca hab']
      · rw [triangleWeight_cyclic u v w,triangleWeight_one_positive hbc
          (lt_of_le_of_ne (le_of_not_gt hca) hwu) hab']
    · have hbc' : cross v w < 0 := lt_of_le_of_ne (le_of_not_gt hbc) hvw
      have hca : 0 < cross w u := by linarith
      rw [triangleWeight_cyclic u v w,triangleWeight_cyclic v w u,
        triangleWeight_one_positive hca hab' hbc']

theorem triangleWeight_of_contains_origin {u v w : Point}
    (harea : 0 < orient u v w) (htri : InTriangle u v w (0,0))
    (huv : cross u v ≠ 0) (hvw : cross v w ≠ 0) (hwu : cross w u ≠ 0) :
    triangleWeight u v w = 2*Real.pi := by
  obtain ⟨hab,hbc,hca⟩ := (Geometry.Rod.InTriangle.halfplanes (hp := htri)) harea
  have hid (a b : Point) : orient a b (0,0) = cross a b := by
    dsimp [orient,cross,vsub]
    ring
  rw [hid] at hab hbc hca
  exact triangleWeight_all_positive
    (lt_of_le_of_ne hab (Ne.symm huv))
    (lt_of_le_of_ne hbc (Ne.symm hvw))
    (lt_of_le_of_ne hca (Ne.symm hwu))

def atPoint (p q x : Point) : ℝ := step (vsub p x) (vsub q x)

theorem atPoint_swap (p q x : Point) : atPoint q p x = -atPoint p q x :=
  step_swap _ _

theorem atPoint_continuousAt_zero {p q : Point}
    (havoid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → blend t p q ≠ (0,0)) :
    ContinuousAt (atPoint p q) (0,0) := by
  have hc : Continuous (fun x : Point => cross (vsub p x) (vsub q x)) := by
    fun_prop [cross,vsub]
  have hd : Continuous (fun x : Point => denominator (vsub p x) (vsub q x)) := by
    fun_prop [denominator,length,sqNorm,dot,vsub]
  have hn : denominator (vsub p (0,0)) (vsub q (0,0)) ≠ 0 := by
    simpa [vsub] using (denominator_pos_of_segment havoid).ne'
  exact (Real.continuous_arctan.continuousAt.comp
    (hc.continuousAt.div hd.continuousAt hn)).const_mul 2

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep
