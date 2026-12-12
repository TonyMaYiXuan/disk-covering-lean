module

public import DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SharedEdge
open Set
noncomputable section

private def s (u x : ℝ) := Real.sin (u*x)
private def c (u x : ℝ) := Real.cos (u*x)
private def w (u x : ℝ) := u*c u x*Real.sin x - s u x*Real.cos x
private def ratio (u x : ℝ) := s u x/Real.sin x
private def ratioD (u x : ℝ) := w u x/(Real.sin x)^2
private def wD (u x : ℝ) := (1-u^2)*s u x*Real.sin x
private def ratioDD (u x : ℝ) :=
  (wD u x*Real.sin x-2*Real.cos x*w u x)/(Real.sin x)^3

private theorem sd (u x : ℝ) : HasDerivAt (s u) (u*c u x) x := by
  convert (Real.hasDerivAt_sin (u*x)).comp x ((hasDerivAt_id' x).const_mul u) using 1
  · rfl
  · change u * Real.cos (u*x) = Real.cos (u*x) * (u * 1)
    ring
private theorem cd (u x : ℝ) : HasDerivAt (c u) (-(u*s u x)) x := by
  convert (Real.hasDerivAt_cos (u*x)).comp x ((hasDerivAt_id' x).const_mul u) using 1 <;>
    first | rfl | dsimp [s,c,Function.comp_def]; ring
private theorem wd (u x : ℝ) : HasDerivAt (w u) (wD u x) x := by
  have h := (((cd u x).const_mul u).mul (Real.hasDerivAt_sin x)).sub
    ((sd u x).mul (Real.hasDerivAt_cos x))
  convert h using 1 <;> first | rfl | dsimp [w,wD,s,c]; ring

private theorem sine_comp {u x : ℝ} (hu : u∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) Real.pi) :
    u*Real.sin x≤s u x := by
  let f := fun t => s u t-u*Real.sin t
  have der (t : ℝ) : HasDerivAt f (u*(c u t-Real.cos t)) t := by
    convert (sd u t).sub ((Real.hasDerivAt_sin t).const_mul u) using 1; ring
  have mono : MonotoneOn f (Icc 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).hasDerivWithinAt)
    intro t ht
    have h : t∈Icc (0:ℝ) Real.pi := interior_subset ht
    apply mul_nonneg hu.1
    exact sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hu.1 h.1) h.2
      (mul_le_of_le_one_left h.1 hu.2))
  have H := mono (show 0∈Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) hx hx.1
  simpa [f,s,sub_nonneg] using H

private theorem w_nonneg {u x : ℝ} (hu : u∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) Real.pi) : 0 ≤ w u x := by
  have mono : MonotoneOn (w u) (Icc 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (wd u t).continuousAt.continuousWithinAt)
      (fun t _ => (wd u t).hasDerivWithinAt)
    intro t ht
    have h : t∈Icc (0:ℝ) Real.pi := interior_subset ht
    have ss := Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2
    have prod := mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 1 + u by linarith only [hu.1])
    have fac : 0 ≤ 1 - u^2 := by nlinarith only [prod]
    exact mul_nonneg (mul_nonneg fac ((mul_nonneg hu.1 ss).trans (sine_comp hu h))) ss
  simpa [w,s,c] using mono ⟨le_rfl,Real.pi_pos.le⟩ hx hx.1

private theorem rd {x : ℝ} (u : ℝ) (hz : Real.sin x≠0) :
    HasDerivAt (ratio u) (ratioD u x) x := by
  exact (sd u x).div (Real.hasDerivAt_sin x) hz

private theorem rdd {x : ℝ} (u : ℝ) (hz : Real.sin x≠0) :
    HasDerivAt (ratioD u) (ratioDD u x) x := by
  convert (wd u x).div ((Real.hasDerivAt_sin x).pow 2) (pow_ne_zero _ hz) using 1 <;>
    first | rfl | dsimp [ratioDD]; field_simp [hz]

private theorem ratioDD_nonneg {u x : ℝ} (hu : u∈Ioc (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) Real.pi) :
    0≤ratioDD u x := by
  have px := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have ps : 0<s u x := Real.sin_pos_of_pos_of_lt_pi (mul_pos hu.1 hx.1)
    ((mul_le_of_le_one_left hx.1.le hu.2).trans_lt hx.2)
  have key : (wD u x*Real.sin x-2*Real.cos x*w u x)*s u x =
      (w u x)^2+(s u x)^2-(u*Real.sin x)^2 := by
    dsimp [wD,w,s,c]
    linear_combination -(u*Real.sin x)^2*(Real.sin_sq_add_cos_sq (u*x)) +
      (Real.sin (u*x))^2*(Real.sin_sq_add_cos_sq x)
  have inc := sine_comp ⟨hu.1.le,hu.2⟩ ⟨hx.1.le,hx.2.le⟩
  have sqs := pow_le_pow_left₀ (mul_nonneg hu.1.le px.le) inc 2
  have h := (mul_nonneg_iff_of_pos_right ps).mp (show 0≤(wD u x*Real.sin x-2*Real.cos x*w u x)*s u x by
    nlinarith only [key,sqs,sq_nonneg (w u x)])
  exact div_nonneg h (pow_nonneg px.le _)

private def density (u x : ℝ) := x*ratio u x
private theorem density_convex {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : ConvexOn ℝ (Ioo 0 Real.pi) (density u) := by
  rcases eq_or_lt_of_le hu.1 with z|up
  · subst u
    have hz : density 0 = fun _ => (0 : ℝ) := by
      funext x
      simp [density,ratio,s]
    rw [hz]
    exact convexOn_const (𝕜 := ℝ) (c := (0 : ℝ)) (convex_Ioo (0 : ℝ) Real.pi)
  have first (x : ℝ) (hx : x∈Ioo (0:ℝ) Real.pi) : HasDerivAt (density u)
      (ratio u x+x*ratioD u x) x := by
    convert (hasDerivAt_id' x).mul (rd u (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne') using 1
    · rfl
    · rw [one_mul]
  have second (x : ℝ) (hx : x∈Ioo (0:ℝ) Real.pi) :
      HasDerivAt (fun t => ratio u t+t*ratioD u t) (2*ratioD u x+x*ratioDD u x) x := by
    have n := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    convert (rd u n).add ((hasDerivAt_id' x).mul (rdd u n)) using 1; ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo _ _)
    (fun x hx => (first x hx).continuousAt.continuousWithinAt)
    (fun x hx => (first x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (second x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have h : x∈Ioo (0:ℝ) Real.pi := interior_subset hx
  have q : 0≤ratioD u x := div_nonneg (w_nonneg hu ⟨h.1.le,h.2.le⟩) (sq_nonneg _)
  nlinarith only [q,mul_nonneg h.1.le (ratioDD_nonneg ⟨up,hu.2⟩ h)]

/-- The two endpoint angles of a triangle sum to x; their absolute difference
is k*x. The chord is held fixed along the full interpolation in x. -/
def fixedHeight (k x : ℝ) := (Real.cos (k*x)-Real.cos x)/Real.sin x

private theorem kder (k x : ℝ) : HasDerivAt (fun t => fixedHeight t x) (-density k x) k := by
  have hd := (((Real.hasDerivAt_cos (k*x)).comp k ((hasDerivAt_id' k).mul_const x)).sub_const
    (Real.cos x)).div_const (Real.sin x)
  convert hd using 1 <;> first | rfl | dsimp [density,ratio,s]; ring

/-- Convexity of the exact priced-area kernel at a fixed endpoint fraction.
For each Jensen pair, differentiate its gap with respect to the endpoint
imbalance k. The derivative has a fixed sign and the gap vanishes at k=1. -/
theorem fixedHeight_convex {k : ℝ} (hk : k∈Icc (0:ℝ) 1) :
    ConvexOn ℝ (Ioo 0 Real.pi) (fixedHeight k) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have hz : z∈Ioo (0:ℝ) Real.pi := (convex_Ioo _ _) hx hy ha hb hab
  let gap := fun t => a*fixedHeight t x+b*fixedHeight t y-fixedHeight t z
  have deriv (t : ℝ) : HasDerivAt gap (density t z-(a*density t x+b*density t y)) t := by
    convert (((kder t x).const_mul a).add ((kder t y).const_mul b)).sub (kder t z) using 1; ring
  have anti : AntitoneOn gap (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (deriv t).hasDerivWithinAt)
    intro t ht
    exact sub_nonpos.mpr ((density_convex (interior_subset ht)).2 hx hy ha hb hab)
  have H := anti hk (show 1∈Icc (0:ℝ) 1 by norm_num) hk.2
  simpa [gap,z,fixedHeight,sub_nonneg] using H

end
end DiskCovering.N24.Lower.B14.SharedEdge
