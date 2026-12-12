module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerConvexity

open Energy.SupportCapacity
noncomputable section

/-- Argument in turns of an owner-to-owner edge, equivalently the footprint
half-angle divided by π in the radial profile. -/
def areaTerm (r x : ℝ) := radialT r x ^ 2 * Real.sin (2 * Real.pi * x)
private def p (r x : ℝ) := Real.pi * Real.sin (Real.pi*x) / radialRoot r x
private def dp (r x : ℝ) := Real.pi^2 * Real.cos (Real.pi*x) * r^2 / radialRoot r x ^ 3
private def areaFirst (r x : ℝ) := radialT r x ^ 2 *
  (2*p r x*Real.sin (2*Real.pi*x) + 2*Real.pi*Real.cos (2*Real.pi*x))
private def areaSecond (r x : ℝ) := radialT r x ^ 2 *
  ((4*(p r x)^2 + 2*dp r x - 4*Real.pi^2)*Real.sin (2*Real.pi*x) +
    8*Real.pi*p r x*Real.cos (2*Real.pi*x))

private theorem interior_mem {r x : ℝ} (hx : x ∈ interior (physicalDomain r)) :
    x ∈ Set.Ioo 0 (maxArc r) := by simpa only [physicalDomain, interior_Icc] using hx

private theorem first {r x : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1)
    (hx : x ∈ Set.Ioo 0 (maxArc r)) :
    HasDerivAt (radialT r) (radialT r x*p r x) x := by
  have h := hasDerivAt_radialT hr.ne' (radicand_pos hr h17 hx.1.le hx.2)
  apply h.congr_deriv
  dsimp [p,radialFirst]
  ring

private theorem p_deriv {r x : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1)
    (hx : x ∈ Set.Ioo 0 (maxArc r)) : HasDerivAt (p r) (dp r x) x := by
  have hp := radicand_pos hr h17 hx.1.le hx.2
  have hq : radialRoot r x ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hq2 := (root_bounds hr h17 ⟨hx.1.le,hx.2.le⟩).2.2
  have ha : HasDerivAt (fun t : ℝ => Real.pi*t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h := ((ha.sin.const_mul Real.pi).div (hasDerivAt_radialRoot hp) hq)
  apply h.congr_deriv
  dsimp [dp]
  field_simp [hq]
  linear_combination Real.cos (Real.pi*x) * hq2

private theorem trig_signs {r x : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1)
    (hsmall : r ≤ 1/4) (hx : x ∈ physicalDomain r) :
    1/2 ≤ Real.cos (Real.pi*x) ∧ 0 ≤ Real.sin (2*Real.pi*x) ∧
    0 ≤ Real.cos (2*Real.pi*x) := by
  obtain ⟨ha0,ha,_⟩ := angle_bounds hr h17 hx
  have hu : Real.arcsin r ≤ Real.pi/6 := by
    calc
      _ ≤ Real.arcsin (Real.sin (Real.pi/6)) := Real.arcsin_le_arcsin (by
        rw [Real.sin_pi_div_six]; linarith)
      _ = _ := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hd : 2*Real.pi*x = 2*(Real.pi*x) := by ring
  rw [hd]
  refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

private theorem dp_lower {r x : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1)
    (hsmall : r ≤ 1/4) (hx : x ∈ Set.Ioo 0 (maxArc r)) : 2*Real.pi^2 ≤ dp r x := by
  have hq : 0 < radialRoot r x := Real.sqrt_pos.mpr (radicand_pos hr h17 hx.1.le hx.2)
  have hqr := (root_bounds hr h17 ⟨hx.1.le,hx.2.le⟩).2.1
  have hcos := (trig_signs hr h17 hsmall ⟨hx.1.le,hx.2.le⟩).1
  have hsize : 2 * radialRoot r x ^ 3 ≤ Real.cos (Real.pi*x)*r^2 := by
    nlinarith only [pow_le_pow_left₀ hq.le hqr 3,
      mul_le_mul_of_nonneg_right (show 2*r ≤ 1/2 by linarith) (sq_nonneg r),
      mul_le_mul_of_nonneg_right hcos (sq_nonneg r)]
  apply (le_div_iff₀ (pow_pos hq 3)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hsize (sq_nonneg Real.pi)]

theorem radial_monotone {r : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1) :
    MonotoneOn (radialT r) (physicalDomain r) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (maxArc r))
    (continuous_radialT r).continuousOn
    (fun _ hx => (hasDerivAt_radialT hr.ne' (radicand_pos hr h17
      (interior_mem hx).1.le (interior_mem hx).2)).hasDerivWithinAt)
    (fun _ hx => (radial_interior hr h17 (interior_mem hx)).2.2.le)

theorem log_convex {r : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1) (hsmall : r ≤ 1/4) :
    ConvexOn ℝ (physicalDomain r) (fun x => Real.log (radialT r x)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (maxArc r))
    ((continuous_radialT r).continuousOn.log (fun _ hx => (radial_bounds hr h17 hx).1.ne'))
    (f' := p r) (f'' := dp r)
  · intro x hx
    have hi := interior_mem hx
    have ht := (radial_bounds hr h17 ⟨hi.1.le,hi.2.le⟩).1
    have h := (first hr h17 hi).log ht.ne'
    simpa only [mul_div_cancel_left₀ _ ht.ne'] using h.hasDerivWithinAt
  · exact fun _ hx => (p_deriv hr h17 (interior_mem hx)).hasDerivWithinAt
  · intro x hx
    exact (by positivity : 0 ≤ 2*Real.pi^2).trans (dp_lower hr h17 hsmall (interior_mem hx))

theorem midpoint_product {r x y : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1) (hsmall : r ≤ 1/4)
    (hx : x ∈ physicalDomain r) (hy : y ∈ physicalDomain r) :
    radialT r ((x+y)/2)^2 ≤ radialT r x * radialT r y := by
  have hm : (x+y)/2 ∈ physicalDomain r :=
    ⟨by linarith [hx.1,hy.1], by linarith [hx.2,hy.2]⟩
  have hp := (radial_bounds hr h17 hm).1
  have hpx := (radial_bounds hr h17 hx).1
  have hpy := (radial_bounds hr h17 hy).1
  apply (Real.log_le_log_iff (sq_pos_of_pos hp) (mul_pos hpx hpy)).mp
  rw [Real.log_pow, Real.log_mul hpx.ne' hpy.ne']
  have h := (log_convex hr h17 hsmall).2 hx hy
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) + 1/2 = 1)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*x+1/2*y = (x+y)/2 by ring] at h
  norm_num
  linarith

private theorem derivatives {r x : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1)
    (hi : x ∈ Set.Ioo 0 (maxArc r)) :
    HasDerivAt (areaTerm r) (areaFirst r x) x ∧
    HasDerivAt (areaFirst r) (areaSecond r x) x := by
  have ht := first hr h17 hi
  have hd := p_deriv hr h17 hi
  have hangle : HasDerivAt (fun a : ℝ => (2*Real.pi)*a) (2*Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2*Real.pi)
  constructor
  · exact ((ht.pow 2).mul hangle.sin).congr_deriv (by dsimp [areaFirst]; ring)
  · have hg := (((hd.const_mul 2).mul hangle.sin).add (hangle.cos.const_mul (2*Real.pi)))
    exact ((ht.pow 2).mul hg).congr_deriv (by dsimp [areaSecond]; ring)

theorem area_convex {r : ℝ} (hr : 0 < r) (h17 : 17*r^2 ≤ 1) (hsmall : r ≤ 1/4) :
    ConvexOn ℝ (physicalDomain r) (areaTerm r) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (maxArc r))
    (by fun_prop [areaTerm,radialT,outerRadius,radialRoot])
    (fun _ hx => (derivatives hr h17 (interior_mem hx)).1.hasDerivWithinAt)
    (fun _ hx => (derivatives hr h17 (interior_mem hx)).2.hasDerivWithinAt)
  intro x hx
  have hi := interior_mem hx
  have hdom : x ∈ physicalDomain r := ⟨hi.1.le,hi.2.le⟩
  obtain ⟨_,hs,hc⟩ := trig_signs hr h17 hsmall hdom
  have hp : 0 ≤ p r x := div_nonneg
    (mul_nonneg Real.pi_pos.le (trig_bounds hr h17 hdom).1) (root_bounds hr h17 hdom).1
  have hcoeff : 0 ≤ 4*(p r x)^2+2*dp r x-4*Real.pi^2 := by
    linarith [dp_lower hr h17 hsmall hi, sq_nonneg (p r x)]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hcoeff hs)
    (mul_nonneg (mul_nonneg (by positivity) hp) hc))

end
end DiskCovering.N28.Lower.Classification.OwnerConvexity
