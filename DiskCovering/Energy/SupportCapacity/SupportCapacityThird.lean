module

public import DiskCovering.Energy.SupportCapacity.SupportCapacity
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdRadial
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate

@[expose] public section

/-!
# F, G and D on the whole physical arc domain, for 0 < r < 1/3

The functions, derivatives, and physical domain are the existing common
ones.  In particular the right endpoint is arcsin(r)/pi, not a rounded
rational endpoint.  Its inclusion is justified by continuity, not by a
finite derivative at the square-root singularity.
-/
namespace DiskCovering.Energy.SupportCapacity.ThirdRadius

open scoped BigOperators
noncomputable section

theorem basic_profile_domain {kind : BasicKind} (hkind : Admissible kind)
    {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3) (ha : a ∈ physicalDomain r) :
    (0:ℝ) < kind.span ∧ (kind.span:ℝ) < radialT r a-(kind.shift:ℝ) := by
  obtain ⟨hc,_,hplus,_⟩ := parameters hkind
  have hT := (radial_bounds hr hr3 ha).2.2.2.2
  exact ⟨hc,by linarith⟩

theorem hasDerivAt_capacity {kind : BasicKind} (hkind : Admissible kind)
    {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3) (ha : a ∈ Set.Ico 0 (maxArc r)) :
    HasDerivAt (basicCapacity kind r) (basicFirst kind r a) a := by
  obtain ⟨hc,hT⟩ := basic_profile_domain hkind hr hr3 ⟨ha.1,ha.2.le⟩
  exact (hasDerivAt_profile hc hT).comp a
    (hasDerivAt_radialT hr.ne' (radicand_pos hr hr3 ha.1 ha.2))

theorem hasDerivAt_first {kind : BasicKind} (hkind : Admissible kind)
    {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3) (ha : a ∈ Set.Ico 0 (maxArc r)) :
    HasDerivAt (basicFirst kind r) (basicSecond kind r a) a := by
  obtain ⟨hc,hT⟩ := basic_profile_domain hkind hr hr3 ⟨ha.1,ha.2.le⟩
  have hrad := radicand_pos hr hr3 ha.1 ha.2
  have h₁ := (hasDerivAt_profileFirst hc hT).comp a (hasDerivAt_radialT hr.ne' hrad)
  have h₂ := hasDerivAt_radialFirst hr.ne' hrad
  convert h₁.mul h₂ using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; unfold basicSecond; ring)

theorem second_neg {kind : BasicKind} (hkind : Admissible kind)
    {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3) (ha : a ∈ Set.Ioo 0 (maxArc r)) :
    basicSecond kind r a < 0 := by
  obtain ⟨hc,hT⟩ := basic_profile_domain hkind hr hr3 ⟨ha.1.le,ha.2.le⟩
  obtain ⟨hk0,hk1,hfirst⟩ := radial_interior hr hr3 ha
  have hrad := (radial_bounds hr hr3 ⟨ha.1.le,ha.2.le⟩).2.2.2.1
  have hratio := basic_ratio_lt_radial hkind hk0 hk1 hrad
  have hp := profileFirst_neg hc hT
  have hid : basicSecond kind r a =
      profileFirst kind.shift kind.span (radialT r a)*
        (radialRatio (radialT r a) (radialK r a)-
          profileRatio kind.shift kind.span (radialT r a))*(radialFirst r a)^2 := by
    unfold basicSecond profileSecond
    rw [radialSecond_eq_ratio hr hr3 ha]
    ring
  rw [hid]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr hratio))
    (sq_pos_of_pos hfirst)

theorem continuousOn_capacity {kind : BasicKind} (hkind : Admissible kind)
    {r : ℝ} (hr : 0 < r) (hr3 : r < 1/3) :
    ContinuousOn (basicCapacity kind r) (physicalDomain r) := by
  have hden : ∀ a ∈ physicalDomain r, radialT r a-(kind.shift:ℝ) ≠ 0 := by
    intro a ha
    obtain ⟨hc,hT⟩ := basic_profile_domain hkind hr hr3 ha
    exact (hc.trans hT).ne'
  have hinner : ContinuousOn (fun a =>
      (kind.span:ℝ)/(radialT r a-(kind.shift:ℝ))) (physicalDomain r) :=
    continuousOn_const.div ((continuous_radialT r).continuousOn.sub continuousOn_const) hden
  exact (Real.continuous_arcsin.comp_continuousOn hinner).div_const Real.pi

theorem concaveOn_capacity {kind : BasicKind} (hkind : Admissible kind)
    {r : ℝ} (hr : 0 < r) (hr3 : r < 1/3) :
    ConcaveOn ℝ (physicalDomain r) (basicCapacity kind r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuousOn_capacity hkind hr hr3)
    (fun a ha => (hasDerivAt_capacity hkind hr hr3 (by
      have hi : a ∈ Set.Ioo 0 (maxArc r) := by
        simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
    (fun a ha => (hasDerivAt_first hkind hr hr3 (by
      have hi : a ∈ Set.Ioo 0 (maxArc r) := by
        simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
  intro a ha
  apply (second_neg hkind hr hr3 ?_).le
  simpa only [physicalDomain,interior_Icc] using ha

theorem first_neg {kind : BasicKind} (hkind : Admissible kind)
    {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3) (ha : a ∈ Set.Ioo 0 (maxArc r)) :
    basicFirst kind r a < 0 := by
  obtain ⟨hc,hT⟩ := basic_profile_domain hkind hr hr3 ⟨ha.1.le,ha.2.le⟩
  exact mul_neg_of_neg_of_pos (profileFirst_neg hc hT) (radial_interior hr hr3 ha).2.2

theorem strictAntiOn_capacity {kind : BasicKind} (hkind : Admissible kind)
    {r : ℝ} (hr : 0 < r) (hr3 : r < 1/3) :
    StrictAntiOn (basicCapacity kind r) (physicalDomain r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_capacity hkind hr hr3)
  intro a ha
  have hi : a ∈ Set.Ioo 0 (maxArc r) := by
    simpa only [physicalDomain,interior_Icc] using ha
  rw [(hasDerivAt_capacity hkind hr hr3 ⟨hi.1.le,hi.2⟩).deriv]
  exact first_neg hkind hr hr3 hi

/-- The support inequality includes the singular right endpoint and a
possible anchor at zero.  It is not a sampled concavity assertion. -/
theorem le_tangent {kind : BasicKind} (hkind : Admissible kind)
    {r a₀ a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r)) (ha : a ∈ physicalDomain r) :
    basicCapacity kind r a ≤ basicCapacity kind r a₀+basicFirst kind r a₀*(a-a₀) :=
  Analytic.ConcaveSupportCertificate.le_tangent (concaveOn_capacity hkind hr hr3)
    ⟨ha₀.1,ha₀.2.le⟩ ha (hasDerivAt_capacity hkind hr hr3 ha₀)

theorem first_nonpos {kind : BasicKind} (hkind : Admissible kind)
    {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3) (ha : a ∈ Set.Ico 0 (maxArc r)) :
    basicFirst kind r a ≤ 0 := by
  obtain ⟨hc,hT⟩ := basic_profile_domain hkind hr hr3 ⟨ha.1,ha.2.le⟩
  have hT0 := (radial_bounds hr hr3 ⟨ha.1,ha.2.le⟩).1
  have hs := (trig_bounds hr hr3 ⟨ha.1,ha.2.le⟩).1
  have hq0 : 0 ≤ radialRoot r a := Real.sqrt_nonneg _
  have hfirst : 0 ≤ radialFirst r a := by unfold radialFirst; positivity
  exact mul_nonpos_of_nonpos_of_nonneg (profileFirst_neg hc hT).le hfirst

theorem resource_bound {n : ℕ} {kind : BasicKind} (hkind : Admissible kind)
    {r a₀ : ℝ} (hr : 0 < r) (hr3 : r < 1/3) (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r))
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ physicalDomain r)
    (hresource : (n:ℝ)*a₀ ≤ ∑ i, a i) :
    (∑ i, basicCapacity kind r (a i)) ≤ (n:ℝ)*basicCapacity kind r a₀ := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    le_tangent hkind hr hr3 ha₀ (ha i))
  have he : (∑ i : Fin n, (basicCapacity kind r a₀+basicFirst kind r a₀*(a i-a₀))) =
      (n:ℝ)*basicCapacity kind r a₀+
        basicFirst kind r a₀*((∑ i, a i)-(n:ℝ)*a₀) := by
    simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
    ring
  rw [he] at hsum
  have hp := mul_nonpos_of_nonpos_of_nonneg
    (first_nonpos hkind hr hr3 ha₀) (sub_nonneg.mpr hresource)
  linarith


end
end DiskCovering.Energy.SupportCapacity.ThirdRadius
