module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
public import DiskCovering.Energy.SupportCapacity.SupportCapacityProfile

@[expose] public section

/-! Parameter-uniform concavity and global tangent support for F,C,G,D,H.
All five functions use the same actual radial coordinate. The physical
right endpoint is included through proved continuity; finite tangent anchors
range over the differentiable half-open interval, including a=0. -/
namespace DiskCovering.Energy.SupportCapacity

open scoped BigOperators
noncomputable section

def basicCapacity (kind : BasicKind) (r a : ℝ) : ℝ :=
  profile kind.shift kind.span (radialT r a)

def basicFirst (kind : BasicKind) (r a : ℝ) : ℝ :=
  profileFirst kind.shift kind.span (radialT r a)*radialFirst r a

def basicSecond (kind : BasicKind) (r a : ℝ) : ℝ :=
  profileSecond kind.shift kind.span (radialT r a)*(radialFirst r a)^2+
    profileFirst kind.shift kind.span (radialT r a)*radialSecond r a

abbrev F := basicCapacity BasicKind.F
abbrev C := basicCapacity BasicKind.C
abbrev G := basicCapacity BasicKind.G
abbrev D := basicCapacity BasicKind.D
abbrev H := basicCapacity BasicKind.H

theorem basic_profile_domain (kind : BasicKind) {r a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ physicalDomain r) :
    (0 : ℝ) < kind.span ∧ (kind.span : ℝ) < radialT r a-(kind.shift : ℝ) := by
  obtain ⟨hc,_,hplus,_⟩ := kind.parameters
  have hT := (radial_bounds hr hbound ha).2.2.2.2
  exact ⟨hc,by linarith⟩

theorem hasDerivAt_basicCapacity (kind : BasicKind) {r a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ico 0 (maxArc r)) :
    HasDerivAt (basicCapacity kind r) (basicFirst kind r a) a := by
  obtain ⟨hc,hT⟩ := basic_profile_domain kind hr hbound ⟨ha.1,ha.2.le⟩
  exact (hasDerivAt_profile hc hT).comp a
    (hasDerivAt_radialT hr.ne' (radicand_pos hr hbound ha.1 ha.2))

theorem hasDerivAt_basicFirst (kind : BasicKind) {r a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ico 0 (maxArc r)) :
    HasDerivAt (basicFirst kind r) (basicSecond kind r a) a := by
  obtain ⟨hc,hT⟩ := basic_profile_domain kind hr hbound ⟨ha.1,ha.2.le⟩
  have hrad := radicand_pos hr hbound ha.1 ha.2
  have h₁ := (hasDerivAt_profileFirst hc hT).comp a (hasDerivAt_radialT hr.ne' hrad)
  have h₂ := hasDerivAt_radialFirst hr.ne' hrad
  convert h₁.mul h₂ using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; unfold basicSecond; ring)

theorem basicSecond_neg (kind : BasicKind) {r a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ioo 0 (maxArc r)) :
    basicSecond kind r a < 0 := by
  obtain ⟨hc,hT⟩ := basic_profile_domain kind hr hbound ⟨ha.1.le,ha.2.le⟩
  obtain ⟨hk0,hk1,hfirst⟩ := radial_interior hr hbound ha
  have hrad := (radial_bounds hr hbound ⟨ha.1.le,ha.2.le⟩).2.2.2.1
  have hratio := basic_ratio_lt_radial kind hk0 hk1 hrad
  have hp := profileFirst_neg hc hT
  have hid : basicSecond kind r a =
      profileFirst kind.shift kind.span (radialT r a)*
        (radialRatio (radialT r a) (radialK r a)-
          profileRatio kind.shift kind.span (radialT r a))*(radialFirst r a)^2 := by
    unfold basicSecond profileSecond
    rw [radialSecond_eq_ratio hr hbound ha]
    ring
  rw [hid]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr hratio))
    (sq_pos_of_pos hfirst)

theorem basicCapacity_continuousOn (kind : BasicKind) {r : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) :
    ContinuousOn (basicCapacity kind r) (physicalDomain r) := by
  have hden : ∀ a ∈ physicalDomain r, radialT r a-(kind.shift : ℝ) ≠ 0 := by
    intro a ha
    obtain ⟨hc,hT⟩ := basic_profile_domain kind hr hbound ha
    exact (hc.trans hT).ne'
  have hinner : ContinuousOn (fun a =>
      (kind.span : ℝ)/(radialT r a-(kind.shift : ℝ))) (physicalDomain r) :=
    continuousOn_const.div ((continuous_radialT r).continuousOn.sub continuousOn_const) hden
  exact (Real.continuous_arcsin.comp_continuousOn hinner).div_const Real.pi

theorem basicCapacity_concaveOn_of_sq (kind : BasicKind) {r : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) :
    ConcaveOn ℝ (physicalDomain r) (basicCapacity kind r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (basicCapacity_continuousOn kind hr hbound)
    (fun a ha => (hasDerivAt_basicCapacity kind hr hbound (by
      have hi : a ∈ Set.Ioo 0 (maxArc r) := by
        simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
    (fun a ha => (hasDerivAt_basicFirst kind hr hbound (by
      have hi : a ∈ Set.Ioo 0 (maxArc r) := by
        simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
  intro a ha
  apply (basicSecond_neg kind hr hbound ?_).le
  simpa only [physicalDomain,interior_Icc] using ha

/-- The common theorem in the original radius normalization. -/
theorem basicCapacity_concaveOn (kind : BasicKind) {r : ℝ}
    (hr : 0 < r) (hbound : r ≤ 1/Real.sqrt 17) :
    ConcaveOn ℝ (Set.Icc 0 (Real.arcsin r/Real.pi)) (basicCapacity kind r) :=
  basicCapacity_concaveOn_of_sq kind hr (radius_bound_of_sqrt hr hbound)

theorem basicFirst_nonpos (kind : BasicKind) {r a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ico 0 (maxArc r)) :
    basicFirst kind r a ≤ 0 := by
  obtain ⟨hc,hT⟩ := basic_profile_domain kind hr hbound ⟨ha.1,ha.2.le⟩
  have hT0 := (radial_bounds hr hbound ⟨ha.1,ha.2.le⟩).1
  have hs := (trig_bounds hr hbound ⟨ha.1,ha.2.le⟩).1
  have hq0 : 0 ≤ radialRoot r a := Real.sqrt_nonneg _
  have hfirst : 0 ≤ radialFirst r a := by unfold radialFirst; positivity
  exact mul_nonpos_of_nonpos_of_nonneg (profileFirst_neg hc hT).le hfirst

/-- A finite derivative at any interior anchor, or at a=0, supports the
entire physical closed interval, including the square-root endpoint. -/
theorem basicCapacity_le_tangent_of_sq (kind : BasicKind) {r a₀ a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r)) (ha : a ∈ physicalDomain r) :
    basicCapacity kind r a ≤ basicCapacity kind r a₀+basicFirst kind r a₀*(a-a₀) := by
  have hconc := basicCapacity_concaveOn_of_sq kind hr hbound
  have hd := hasDerivAt_basicCapacity kind hr hbound ha₀
  have ha₀' : a₀ ∈ physicalDomain r := ⟨ha₀.1,ha₀.2.le⟩
  by_cases hright : a₀ < a
  · have hs := hconc.slope_le_of_hasDerivAt ha₀' ha hright hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hright)).mp hs
    linarith
  · by_cases hleft : a < a₀
    · have hs := hconc.le_slope_of_hasDerivAt ha ha₀' hleft hd
      rw [slope_def_field] at hs
      have hm := (le_div_iff₀ (sub_pos.mpr hleft)).mp hs
      nlinarith
    · have heq : a=a₀ := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
      simp [heq]

theorem basicCapacity_le_tangent (kind : BasicKind) {r a₀ a : ℝ}
    (hr : 0 < r) (hbound : r ≤ 1/Real.sqrt 17)
    (ha₀ : a₀ ∈ Set.Ico 0 (Real.arcsin r/Real.pi))
    (ha : a ∈ Set.Icc 0 (Real.arcsin r/Real.pi)) :
    basicCapacity kind r a ≤ basicCapacity kind r a₀+basicFirst kind r a₀*(a-a₀) :=
  basicCapacity_le_tangent_of_sq kind hr (radius_bound_of_sqrt hr hbound) ha₀ ha

theorem basicCapacity_sum_le_tangent {n : ℕ} (kind : BasicKind) {r a₀ : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r))
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ physicalDomain r) :
    (∑ i, basicCapacity kind r (a i)) ≤
      (n : ℝ)*basicCapacity kind r a₀+
        basicFirst kind r a₀*((∑ i, a i)-(n : ℝ)*a₀) := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    basicCapacity_le_tangent_of_sq kind hr hbound ha₀ (ha i))
  calc
    _ ≤ ∑ i : Fin n, (basicCapacity kind r a₀+basicFirst kind r a₀*(a i-a₀)) := hsum
    _ = _ := by
      simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
      ring

theorem basicCapacity_resource_bound {n : ℕ} (kind : BasicKind) {r a₀ : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r))
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ physicalDomain r)
    (hresource : (n : ℝ)*a₀ ≤ ∑ i, a i) :
    (∑ i, basicCapacity kind r (a i)) ≤ (n : ℝ)*basicCapacity kind r a₀ := by
  have hsum := basicCapacity_sum_le_tangent kind hr hbound ha₀ a ha
  have hslope := basicFirst_nonpos kind hr hbound ha₀
  have hproduct := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hresource)
  linarith

theorem maxArc_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ maxArc r := by
  have h := Real.arcsin_le_arcsin hr.le
  simp only [Real.arcsin_zero] at h
  exact div_nonneg h Real.pi_pos.le

theorem radialT_right {r : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1) :
    radialT r (maxArc r) = Real.sqrt (1-r^2)/r := by
  have hangle : Real.pi*maxArc r=Real.arcsin r := by
    unfold maxArc
    field_simp [Real.pi_ne_zero]
  simp [radialT,outerRadius,radialRoot,hangle,
    Real.sin_arcsin (by linarith : -1 ≤ r) (radius_lt_one hr hbound).le,Real.cos_arcsin]

theorem basicCapacity_right (kind : BasicKind) {r : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) :
    basicCapacity kind r (maxArc r) =
      Real.arcsin ((kind.span : ℝ)/(Real.sqrt (1-r^2)/r-(kind.shift : ℝ)))/Real.pi := by
  rw [basicCapacity,radialT_right hr hbound]
  rfl

theorem basicCapacity_right_continuous (kind : BasicKind) {r : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) :
    ContinuousWithinAt (basicCapacity kind r) (physicalDomain r) (maxArc r) :=
  basicCapacity_continuousOn kind hr hbound _ ⟨maxArc_nonneg hr,le_rfl⟩


end
end DiskCovering.Energy.SupportCapacity
