module

public import DiskCovering.Energy.Analytic.TriangleCapacity
public import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths

@[expose] public section

/-!
Triangle capacities composed with the maintained actual owner radius T.
Both the interval and the triangle-branch range are explicit.  The finite
staircase consumer may enlarge a later *linear error* interval, but may not
enlarge these physical function domains by a zero extension.
-/

namespace DiskCovering.Energy.Analytic.TriangleCapacity.Radial

open SupportCapacity.RadialCalculus
noncomputable section

def argument (r shift scale a : ℝ) : ℝ :=
  (DiskCovering.Energy.SupportCapacity.radialT r a - shift) / scale

def body (r shift scale d a : ℝ) : ℝ := e (argument r shift scale a) d

def bodyFirst (r shift scale d a : ℝ) : ℝ :=
  eFirst (argument r shift scale a) d * (DiskCovering.Energy.SupportCapacity.radialFirst r a / scale)

theorem radial_convexOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ConvexOn ℝ (DiskCovering.Energy.SupportCapacity.physicalDomain r) (DiskCovering.Energy.SupportCapacity.radialT r) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (continuous_radial r).continuousOn
    (f' := DiskCovering.Energy.SupportCapacity.radialFirst r) (f'' := DiskCovering.Energy.SupportCapacity.radialSecond r)
  · intro a ha
    have hrad := (interior_bounds hr hr' ha).2.2
    exact (hasDerivAt_radial hr.ne' hrad).hasDerivWithinAt
  · intro a ha
    have hrad := (interior_bounds hr hr' ha).2.2
    exact (hasDerivAt_radialFirst hr.ne' hrad).hasDerivWithinAt
  · intro a ha
    have hcurv := radialSecond_gt_twice_square hr hr' ha
    nlinarith [sq_nonneg (DiskCovering.Energy.SupportCapacity.radialFirst r a)]

theorem radial_monotoneOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    MonotoneOn (DiskCovering.Energy.SupportCapacity.radialT r) (DiskCovering.Energy.SupportCapacity.physicalDomain r) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuous_radial r).continuousOn (f' := DiskCovering.Energy.SupportCapacity.radialFirst r)
  · intro a ha
    exact (hasDerivAt_radial hr.ne' (interior_bounds hr hr' ha).2.2).hasDerivWithinAt
  · intro a ha
    obtain ⟨hs, hc, hrad⟩ := interior_bounds hr hr' ha
    have ht := radial_lower hr hr' hc.le hrad.le
    have ht0 : 0 ≤ DiskCovering.Energy.SupportCapacity.radialT r a := by linarith
    unfold DiskCovering.Energy.SupportCapacity.radialFirst
    exact div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hs.le) ht0)
      (Real.sqrt_nonneg _)

theorem argument_convexOn {r shift scale : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) :
    ConvexOn ℝ (DiskCovering.Energy.SupportCapacity.physicalDomain r) (argument r shift scale) := by
  have hT := radial_convexOn hr hr'
  refine ⟨hT.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have ht := hT.2 hx hy ha hb hab
  have hshift : a * shift + b * shift = shift := by rw [← add_mul, hab, one_mul]
  have hsub : DiskCovering.Energy.SupportCapacity.radialT r (a • x + b • y) - shift ≤
      a * (DiskCovering.Energy.SupportCapacity.radialT r x - shift) +
        b * (DiskCovering.Energy.SupportCapacity.radialT r y - shift) := by
    simp only [smul_eq_mul] at ht ⊢
    nlinarith [hshift]
  simpa only [argument, smul_eq_mul, add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right hsub hscale.le

theorem argument_monotoneOn {r shift scale : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) :
    MonotoneOn (argument r shift scale) (DiskCovering.Energy.SupportCapacity.physicalDomain r) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (radial_monotoneOn hr hr' hx hy hxy) shift) hscale.le

theorem continuous_argument (r shift scale : ℝ) : Continuous (argument r shift scale) :=
  ((continuous_radial r).sub continuous_const).div_const scale

theorem hasDerivAt_argument {r shift scale a : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain r)) :
    HasDerivAt (argument r shift scale) (DiskCovering.Energy.SupportCapacity.radialFirst r a / scale) a :=
  ((hasDerivAt_radial hr.ne' (interior_bounds hr hr' ha).2.2).sub_const shift).div_const scale

theorem hasDerivAt_body {r shift scale d a : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain r))
    (hp : Physical (argument r shift scale a) d)
    (hstrict : argument r shift scale a < d + 1) :
    HasDerivAt (body r shift scale d) (bodyFirst r shift scale d a) a :=
  (hasDerivAt_e hp hstrict).comp a (hasDerivAt_argument hr hr' ha)

theorem body_concaveOn {r shift scale d : ℝ} {S : Set ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) (hd : 0 < d)
    (hS : Convex ℝ S) (hsub : S ⊆ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hp : ∀ a ∈ S, Physical (argument r shift scale a) d) :
    ConcaveOn ℝ S (body r shift scale d) :=
  comp_convex hd ((argument_convexOn hr hr' hscale).subset hsub hS) hp

/-- Endpoint comparisons propagate the true branch conditions through the
entire real responsibility interval, using the actual T monotonicity. -/
theorem physical_on_interval {r shift scale d lo hi : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) (hd : 0 < d)
    (hlo : lo ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hhi : hi ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hleft : Real.sqrt (d ^ 2 + 1) ≤ argument r shift scale lo)
    (hright : argument r shift scale hi ≤ d + 1) :
    ∀ a ∈ Set.Icc lo hi, Physical (argument r shift scale a) d := by
  intro a ha
  have har : a ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r :=
    ⟨hlo.1.trans ha.1, ha.2.trans hhi.2⟩
  apply (mem_physicalDomain_iff hd).mp
  exact ⟨hleft.trans (argument_monotoneOn hr hr' hscale hlo har ha.1),
    (argument_monotoneOn hr hr' hscale har hhi ha.2).trans hright⟩

theorem body_concaveOn_interval {r shift scale d lo hi : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) (hd : 0 < d)
    (hlo : lo ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hhi : hi ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hleft : Real.sqrt (d ^ 2 + 1) ≤ argument r shift scale lo)
    (hright : argument r shift scale hi ≤ d + 1) :
    ConcaveOn ℝ (Set.Icc lo hi) (body r shift scale d) := by
  apply body_concaveOn hr hr' hscale hd (convex_Icc _ _)
    (fun a ha => ⟨hlo.1.trans ha.1, ha.2.trans hhi.2⟩)
  exact physical_on_interval hr hr' hscale hd hlo hhi hleft hright

theorem body_le_tangent {r shift scale d lo hi a₀ a : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) (hd : 0 < d)
    (hlo : lo ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hhi : hi ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hleft : Real.sqrt (d ^ 2 + 1) ≤ argument r shift scale lo)
    (hright : argument r shift scale hi ≤ d + 1)
    (ha₀ : a₀ ∈ Set.Icc lo hi) (ha : a ∈ Set.Icc lo hi)
    (ha₀int : a₀ ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain r))
    (hstrict : argument r shift scale a₀ < d + 1) :
    body r shift scale d a ≤
      body r shift scale d a₀ + bodyFirst r shift scale d a₀ * (a - a₀) := by
  exact DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent
    (body_concaveOn_interval hr hr' hscale hd hlo hhi hleft hright) ha₀ ha
    (hasDerivAt_body hr hr' ha₀int
      (physical_on_interval hr hr' hscale hd hlo hhi hleft hright a₀ ha₀) hstrict)


end
end DiskCovering.Energy.Analytic.TriangleCapacity.Radial
