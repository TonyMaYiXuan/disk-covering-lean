module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhase

@[expose] public section

/-! The sharper quadratic phase charge used by the supplied two-long-fan
comparison. The maximizer is reduced to [0,1/6] by a genuine derivative
sign on [1/6,1/2], and the small-interval cosine bound follows from the
sine chord at pi/12. -/
namespace DiskCovering.N23.Lower.Geometry.SharedEarPhase

noncomputable section

theorem cosine_quadratic_small {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (1/6)) :
    (24/5)*w^2 ≤ 1-Real.cos (Real.pi*w) := by
  have hbase : Real.pi/12 ∈ Set.Icc (0 : ℝ) (Real.pi/2) := by
    constructor <;> linarith only [Real.pi_pos]
  have hs := sine_concave.2
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi/2) by
      constructor <;> linarith only [Real.pi_pos]) hbase
    (show 0 ≤ 1-6*w by linarith only [hw.2])
    (show 0 ≤ 6*w by linarith only [hw.1]) (show 1-6*w+6*w=1 by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hs
  rw [show 6*w*(Real.pi/12)=Real.pi*w/2 by ring] at hs
  have hsin0 : 0 ≤ Real.sin (Real.pi/12) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by have := hw.1; positivity)
      (by linarith only [Real.pi_pos])
  have hsin1 : 0 ≤ Real.sin (Real.pi*w/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by have := hw.1; positivity)
      (by nlinarith only [hw.2, Real.pi_pos])
  have hsquare := (sq_le_sq₀ (mul_nonneg (by linarith only [hw.1]) hsin0) hsin1).mpr hs
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt0 := Real.sqrt_nonneg (3 : ℝ)
  have hsqrtbound : Real.sqrt (3 : ℝ) ≤ 26/15 := by
    apply (sq_le_sq₀ hsqrt0 (by norm_num : (0 : ℝ) ≤ 26/15)).mp
    nlinarith only [hsqrt]
  have hbasecos := Real.cos_two_mul (Real.pi/12)
  rw [show 2*(Real.pi/12)=Real.pi/6 by ring, Real.cos_pi_div_six] at hbasecos
  have hbasecircle := Real.sin_sq_add_cos_sq (Real.pi/12)
  have hcoefficient : (24/5 : ℝ) ≤ 72*(Real.sin (Real.pi/12))^2 := by
    nlinarith only [hbasecos, hbasecircle, hsqrtbound]
  have hweight := mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg w)
  have hcos := Real.cos_two_mul (Real.pi*w/2)
  rw [show 2*(Real.pi*w/2)=Real.pi*w by ring] at hcos
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi*w/2)
  nlinarith only [hsquare, hweight, hcos, hcircle]

theorem small_quadratic_price {η k w : ℝ} (hk : 0 < k)
    (hw : w ∈ Set.Icc (0 : ℝ) (1/6)) :
    η*w-k*(1-Real.cos (Real.pi*w)) ≤ 5*η^2/(96*k) := by
  have hcos := mul_le_mul_of_nonneg_left (cosine_quadratic_small hw) hk.le
  have hs := sq_nonneg ((48/5)*k*w-η)
  apply (le_div_iff₀ (show 0 < 96*k by positivity)).mpr
  have hpay := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 96*k by positivity)
  nlinarith only [hpay, hs]

theorem sharp_quadratic_price {η k w : ℝ} (hk : 0 < k)
    (hprice : η ≤ Real.pi*k/2) (hw : w ∈ Set.Icc (0 : ℝ) (1/2)) :
    η*w-k*(1-Real.cos (Real.pi*w)) ≤ 5*η^2/(96*k) := by
  by_cases hsmall : w ≤ 1/6
  · exact small_quadratic_price hk ⟨hw.1, hsmall⟩
  let f : ℝ → ℝ := fun x => η*x-k*(1-Real.cos (Real.pi*x))
  have hd (x : ℝ) : HasDerivAt f (η-k*Real.pi*Real.sin (Real.pi*x)) x := by
    have h := ((hasDerivAt_id x).const_mul η).sub
      (((Real.hasDerivAt_cos (Real.pi*x)).comp x
        ((hasDerivAt_id x).const_mul Real.pi)).const_sub 1 |>.const_mul k)
    convert h using 1 <;> first | rfl | ring
  have hm : AntitoneOn f (Set.Icc (1/6 : ℝ) (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (f' := fun x => η-k*Real.pi*Real.sin (Real.pi*x))
    · intro x _
      exact (hd x).hasDerivWithinAt
    · intro x hx
      have hi : x ∈ Set.Icc (1/6 : ℝ) (1/2) := interior_subset hx
      have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2) ≤ Real.pi/6 by linarith only [Real.pi_pos])
        (show Real.pi*x ≤ Real.pi/2 by nlinarith only [hi.2, Real.pi_pos])
        (show Real.pi/6 ≤ Real.pi*x by nlinarith only [hi.1, Real.pi_pos])
      rw [Real.sin_pi_div_six] at hsin
      have hpay := mul_le_mul_of_nonneg_left hsin (mul_nonneg hk.le Real.pi_pos.le)
      nlinarith only [hprice, hpay]
  have h := hm (by constructor <;> norm_num)
    (show w ∈ Set.Icc (1/6 : ℝ) (1/2) from ⟨(lt_of_not_ge hsmall).le, hw.2⟩)
    (lt_of_not_ge hsmall).le
  exact h.trans (small_quadratic_price hk (w := 1/6) (by constructor <;> norm_num))

end
end DiskCovering.N23.Lower.Geometry.SharedEarPhase
