module

public import DiskCovering.Energy.Analytic.TriangleCapacitySeam

@[expose] public section

/-!
Support lines across the actual endpoint-cap saturation seam.
The true radial function supplies a monotone, convex responsibility map.
For a body anchor the line controls both its physical triangle branch and
the saturated cap branch.  The latter conclusion is proved through an
actual intermediate-value seam with matching value and derivative.
-/

namespace DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial
open DiskCovering.Energy.Analytic.TriangleCapacity (Physical b cap eFirst_eq_profileFirst_at_contact e_eq_cap_at_contact e_le_cap hasDerivAt_cap lower_gt_one lower_le_upper lower_lt_upper mem_physicalDomain_iff physicalDomain transfer_tangent_left)
open DiskCovering.Energy.Analytic.TriangleCapacity.Radial (argument argument_monotoneOn body bodyFirst body_concaveOn continuous_argument hasDerivAt_argument hasDerivAt_body)

noncomputable section

def branchDomain (r shift scale d : ℝ) : Set ℝ :=
  {a ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r |
    argument r shift scale a ∈ DiskCovering.Energy.Analytic.TriangleCapacity.physicalDomain d}

def capArgument (r shift scale a : ℝ) : ℝ := cap (argument r shift scale a)

def saturated (r shift scale d a : ℝ) : ℝ :=
  if argument r shift scale a ≤ Real.sqrt (d ^ 2 + 1)
  then capArgument r shift scale a else body r shift scale d a

theorem branchDomain_convex {r shift scale d : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) :
    Convex ℝ (branchDomain r shift scale d) := by
  have hm := argument_monotoneOn (shift := shift) hr hr' hscale
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r :=
    (convex_Icc _ _) hx.1 hy.1 ha hb hab
  refine ⟨hz, ?_⟩
  rcases le_total x y with hxy | hyx
  · have hbetween : a • x + b • y ∈ Set.Icc x y :=
      (convex_Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ ha hb hab
    exact ⟨hx.2.1.trans (hm hx.1 hz hbetween.1),
      (hm hz hy.1 hbetween.2).trans hy.2.2⟩
  · have hbetween : a • x + b • y ∈ Set.Icc y x :=
      (convex_Icc y x) ⟨hyx, le_rfl⟩ ⟨le_rfl, hyx⟩ ha hb hab
    exact ⟨hy.2.1.trans (hm hy.1 hz hbetween.1),
      (hm hz hx.1 hbetween.2).trans hx.2.2⟩

theorem body_concaveOn_branch {r shift scale d : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) (hd : 0 < d) :
    ConcaveOn ℝ (branchDomain r shift scale d) (body r shift scale d) := by
  exact body_concaveOn hr hr' hscale hd (branchDomain_convex hr hr' hscale)
    (fun _ ha => ha.1) (fun _ ha => (mem_physicalDomain_iff hd).mp ha.2)

theorem body_le_tangent_of_physical {r shift scale d a₀ a : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) (hd : 0 < d)
    (ha₀ : a₀ ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain r))
    (ha : a ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hp₀ : Physical (argument r shift scale a₀) d)
    (hp : Physical (argument r shift scale a) d)
    (hstrict : argument r shift scale a₀ < d + 1) :
    body r shift scale d a ≤
      body r shift scale d a₀ + bodyFirst r shift scale d a₀ * (a - a₀) := by
  exact DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent (body_concaveOn_branch hr hr' hscale hd)
    ⟨interior_subset ha₀, (mem_physicalDomain_iff hd).mpr hp₀⟩
    ⟨ha, (mem_physicalDomain_iff hd).mpr hp⟩ (hasDerivAt_body hr hr' ha₀ hp₀ hstrict)

theorem saturated_eq_body {r shift scale d a : ℝ} (hd : 0 < d)
    (hlo : Real.sqrt (d ^ 2 + 1) ≤ argument r shift scale a) :
    saturated r shift scale d a = body r shift scale d a := by
  unfold saturated
  split_ifs with h
  · have he := le_antisymm h hlo
    have hu : 1 < argument r shift scale a := by rw [he]; exact lower_gt_one hd
    have hsq : argument r shift scale a ^ 2 = d ^ 2 + 1 := by
      rw [he, Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + 1)]
    exact (e_eq_cap_at_contact hu hd hsq).symm
  · rfl

theorem hasDerivAt_capArgument_at_contact {r shift scale d a : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hd : 0 < d)
    (ha : a ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain r))
    (hcontact : argument r shift scale a = Real.sqrt (d ^ 2 + 1)) :
    HasDerivAt (capArgument r shift scale) (bodyFirst r shift scale d a) a := by
  have hu : 1 < argument r shift scale a := by rw [hcontact]; exact lower_gt_one hd
  have hsq : argument r shift scale a ^ 2 = d ^ 2 + 1 := by
    rw [hcontact, Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + 1)]
  have hc := (hasDerivAt_cap hu).comp a (hasDerivAt_argument hr hr' ha)
  change HasDerivAt (capArgument r shift scale) _ a at hc
  apply hc.congr_deriv
  unfold bodyFirst
  rw [eFirst_eq_profileFirst_at_contact hu hd hsq]

/-- The body anchor supports the entire *feasible* saturated capacity,
including targets on the opposite side of its saturation seam. -/
theorem saturated_le_body_tangent {r shift scale d a₀ a : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 / 7) (hscale : 0 < scale) (hd : 0 < d)
    (hcap : ConcaveOn ℝ (DiskCovering.Energy.SupportCapacity.physicalDomain r) (capArgument r shift scale))
    (ha₀ : a₀ ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain r))
    (ha : a ∈ DiskCovering.Energy.SupportCapacity.physicalDomain r)
    (hp₀ : Physical (argument r shift scale a₀) d)
    (hstrict : argument r shift scale a₀ < d + 1)
    (hfeasible : argument r shift scale a ≤ d + 1) :
    saturated r shift scale d a ≤
      body r shift scale d a₀ + bodyFirst r shift scale d a₀ * (a - a₀) := by
  have ha₀closed := interior_subset ha₀
  have h₀mem := (mem_physicalDomain_iff hd).mpr hp₀
  have hm := argument_monotoneOn (shift := shift) hr hr' hscale
  by_cases hbody : Real.sqrt (d ^ 2 + 1) ≤ argument r shift scale a
  · rw [saturated_eq_body hd hbody]
    exact body_le_tangent_of_physical hr hr' hscale hd ha₀ ha hp₀
      ((mem_physicalDomain_iff hd).mp ⟨hbody, hfeasible⟩) hstrict
  · have hleft : argument r shift scale a < Real.sqrt (d ^ 2 + 1) :=
      lt_of_not_ge hbody
    rw [saturated, ite_eq_left hleft.le]
    by_cases hcontact : argument r shift scale a₀ = Real.sqrt (d ^ 2 + 1)
    · have hd₀ := hasDerivAt_capArgument_at_contact hr hr' hd ha₀ hcontact
      have hline := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent hcap ha₀closed ha hd₀
      have hvalue : capArgument r shift scale a₀ = body r shift scale d a₀ := by
        apply (e_eq_cap_at_contact hp₀.1 hd ?_).symm
        rw [hcontact, Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + 1)]
      rwa [hvalue] at hline
    · have hright : Real.sqrt (d ^ 2 + 1) < argument r shift scale a₀ :=
        lt_of_le_of_ne h₀mem.1 (Ne.symm hcontact)
      have haa₀ : a < a₀ := by
        by_contra hn
        have horder := hm ha₀closed ha (le_of_not_gt hn)
        linarith
      obtain ⟨seam, hs, hseam⟩ :=
        intermediate_value_Ioo haa₀.le (continuous_argument r shift scale).continuousOn
          (show Real.sqrt (d ^ 2 + 1) ∈
            Set.Ioo (argument r shift scale a) (argument r shift scale a₀) from
              ⟨hleft, hright⟩)
      have ha₀' : 0 < a₀ ∧ a₀ < DiskCovering.Energy.SupportCapacity.maxArc r := by
        simpa only [DiskCovering.Energy.SupportCapacity.physicalDomain, interior_Icc, Set.mem_Ioo] using ha₀
      have hsint : seam ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain r) := by
        rw [DiskCovering.Energy.SupportCapacity.physicalDomain, interior_Icc]
        exact ⟨ha.1.trans_lt hs.1, hs.2.trans ha₀'.2⟩
      have hpseam : Physical (argument r shift scale seam) d := by
        apply (mem_physicalDomain_iff hd).mp
        rw [hseam]
        exact ⟨le_rfl, lower_le_upper hd⟩
      have hsstrict : argument r shift scale seam < d + 1 := by
        rw [hseam]
        exact lower_lt_upper hd
      have hvalue : capArgument r shift scale seam = body r shift scale d seam := by
        apply (e_eq_cap_at_contact hpseam.1 hd ?_).symm
        rw [hseam, Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + 1)]
      exact transfer_tangent_left hcap (body_concaveOn_branch hr hr' hscale hd)
        ha (interior_subset hsint)
        ⟨interior_subset hsint, (mem_physicalDomain_iff hd).mpr hpseam⟩
        ⟨ha₀closed, h₀mem⟩ hs.1.le hs.2 hvalue
        (hasDerivAt_capArgument_at_contact hr hr' hd hsint hseam)
        (hasDerivAt_body hr hr' hsint hpseam hsstrict)
        (hasDerivAt_body hr hr' ha₀ hp₀ hstrict)

theorem saturated_le_capArgument {r shift scale d a : ℝ} (hd : 0 < d)
    (hfeasible : argument r shift scale a ≤ d + 1) :
    saturated r shift scale d a ≤ capArgument r shift scale a := by
  unfold saturated
  split_ifs with h
  · exact le_rfl
  · exact e_le_cap ((mem_physicalDomain_iff hd).mp ⟨(lt_of_not_ge h).le, hfeasible⟩)

end
end DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial
