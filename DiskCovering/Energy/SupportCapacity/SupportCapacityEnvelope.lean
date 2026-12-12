module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityEnvelopeDerivative

@[expose] public section

/-! The actual E/J priced maxima are concave on the whole physical arc
interval, uniformly for 0 < r ≤ 1/√17 and 0 ≤ η ≤ 1/(M-2). The square-root
endpoint is part of the theorem through continuity, even at the critical
price. The resource theorem below spends both arc and chord-angle budgets
and does not assume an envelope, its maximizer, or its concavity. -/
namespace DiskCovering.Energy.SupportCapacity

open scoped BigOperators
noncomputable section

def chordCapacity (kind : PricedKind) (r a u : ℝ) : ℝ :=
  angularCapacity kind (radialT r a) u

abbrev E := chordCapacity PricedKind.E
abbrev J := chordCapacity PricedKind.J

def pricedEnvelope (kind : PricedKind) (r η a : ℝ) : ℝ :=
  envelopeProfile kind η (radialT r a)

def envelopeFirst (kind : PricedKind) (r η a : ℝ) : ℝ :=
  pricedFirst kind.shift ((priceFactor kind η)^2) η (radialT r a)*radialFirst r a

def envelopeSecond (kind : PricedKind) (r η a : ℝ) : ℝ :=
  pricedSecond kind.shift ((priceFactor kind η)^2) η (radialT r a)*(radialFirst r a)^2+
    pricedFirst kind.shift ((priceFactor kind η)^2) η (radialT r a)*radialSecond r a

theorem radial_local_price {r a η : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ physicalDomain r) (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    η*(radialT r a-2) ≤ 1 := by
  have hm := radialM_facts hr hbound ha
  have hprice : η*(radialM r-2) ≤ 1 :=
    (le_div_iff₀ (show 0 < radialM r-2 by linarith [hm.1])).mp hη
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hm.2.2.1 2) hη0).trans hprice

theorem radial_local_price_strict {r a η : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ Set.Ico 0 (maxArc r)) (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    η*(radialT r a-2) < 1 := by
  have hm := radialM_facts hr hbound ⟨ha.1,ha.2.le⟩
  have hprice : η*(radialM r-2) ≤ 1 :=
    (le_div_iff₀ (show 0 < radialM r-2 by linarith [hm.1])).mp hη
  by_cases heq : η=0
  · simp [heq]
  · have hηpos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm heq)
    have hlt := radialT_lt_M hr hbound ha
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt 2) hηpos).trans_le hprice

theorem envelope_profile_domain (kind : PricedKind) {r a η : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ico 0 (maxArc r))
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    1 < radialT r a-(kind.shift : ℝ) ∧
      0 < (priceFactor kind η)^2-η^2*(radialT r a-(kind.shift : ℝ))^2 := by
  have hT := (radial_bounds hr hbound ⟨ha.1,ha.2.le⟩).2.2.2.2
  have hj : (kind.shift : ℝ) ≤ 2 := by cases kind <;> norm_num [PricedKind.shift]
  exact ⟨by linarith,local_price_radicand_pos kind hT hη0
    (radial_local_price_strict hr hbound ha hη0 hη)⟩

theorem hasDerivAt_pricedEnvelope (kind : PricedKind) {r η a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ico 0 (maxArc r))
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    HasDerivAt (pricedEnvelope kind r η) (envelopeFirst kind r η a) a := by
  have hT := (radial_bounds hr hbound ⟨ha.1,ha.2.le⟩).2.2.2.2
  exact (hasDerivAt_envelopeProfile kind hT hη0
    (radial_local_price_strict hr hbound ha hη0 hη)).comp a
      (hasDerivAt_radialT hr.ne' (radicand_pos hr hbound ha.1 ha.2))

theorem hasDerivAt_envelopeFirst (kind : PricedKind) {r η a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ico 0 (maxArc r))
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    HasDerivAt (envelopeFirst kind r η) (envelopeSecond kind r η a) a := by
  obtain ⟨hy,hQ⟩ := envelope_profile_domain kind hr hbound ha hη0 hη
  have hrad := radicand_pos hr hbound ha.1 ha.2
  have h₁ := (hasDerivAt_pricedFirst hy hQ).comp a (hasDerivAt_radialT hr.ne' hrad)
  have h₂ := hasDerivAt_radialFirst hr.ne' hrad
  convert h₁.mul h₂ using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; unfold envelopeSecond; ring)

theorem envelopeSecond_neg (kind : PricedKind) {r η a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ioo 0 (maxArc r))
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) : envelopeSecond kind r η a < 0 := by
  obtain ⟨hy,hQ⟩ := envelope_profile_domain kind hr hbound ⟨ha.1.le,ha.2⟩ hη0 hη
  have hfirst := (radial_interior hr hbound ha).2.2
  have hratio := price_comparison kind hr hbound ha hη0 hη
  have hp := pricedFirst_neg hy hQ
  have hid : envelopeSecond kind r η a =
      pricedFirst kind.shift ((priceFactor kind η)^2) η (radialT r a)*
        (radialRatio (radialT r a) (radialK r a)-
          pricedRatio kind.shift ((priceFactor kind η)^2) η (radialT r a))*(radialFirst r a)^2 := by
    unfold envelopeSecond pricedSecond
    rw [radialSecond_eq_ratio hr hbound ha]
    ring
  rw [hid]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr hratio))
    (sq_pos_of_pos hfirst)

theorem pricedEnvelope_continuousOn (kind : PricedKind) {r η : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (hη0 : 0 ≤ η) :
    ContinuousOn (pricedEnvelope kind r η) (physicalDomain r) := by
  intro a ha
  have hT := (radial_bounds hr hbound ha).2.2.2.2
  exact ((envelopeProfile_continuousAt kind hT hη0).comp
    (continuous_radialT r).continuousAt).continuousWithinAt

theorem pricedEnvelope_concaveOn_of_sq (kind : PricedKind) {r η : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    ConcaveOn ℝ (physicalDomain r) (pricedEnvelope kind r η) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (pricedEnvelope_continuousOn kind hr hbound hη0)
    (fun a ha => (hasDerivAt_pricedEnvelope kind hr hbound (by
      have hi : a ∈ Set.Ioo 0 (maxArc r) := by
        simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩) hη0 hη).hasDerivWithinAt)
    (fun a ha => (hasDerivAt_envelopeFirst kind hr hbound (by
      have hi : a ∈ Set.Ioo 0 (maxArc r) := by
        simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩) hη0 hη).hasDerivWithinAt)
  intro a ha
  apply (envelopeSecond_neg kind hr hbound ?_ hη0 hη).le
  simpa only [physicalDomain,interior_Icc] using ha

/-- The full parameter range in radius normalization, including critical η. -/
theorem pricedEnvelope_concaveOn (kind : PricedKind) {r η : ℝ}
    (hr : 0 < r) (hbound : r ≤ 1/Real.sqrt 17) (hη0 : 0 ≤ η)
    (hη : η ≤ 1/(Real.sqrt (1/r^2-1)-2)) :
    ConcaveOn ℝ (Set.Icc 0 (Real.arcsin r/Real.pi)) (pricedEnvelope kind r η) :=
  pricedEnvelope_concaveOn_of_sq kind hr (radius_bound_of_sqrt hr hbound) hη0 hη

theorem envelopeFirst_nonpos (kind : PricedKind) {r η a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ Set.Ico 0 (maxArc r))
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) : envelopeFirst kind r η a ≤ 0 := by
  obtain ⟨hy,hQ⟩ := envelope_profile_domain kind hr hbound ha hη0 hη
  have hT0 := (radial_bounds hr hbound ⟨ha.1,ha.2.le⟩).1
  have hs := (trig_bounds hr hbound ⟨ha.1,ha.2.le⟩).1
  have hq0 : 0 ≤ radialRoot r a := Real.sqrt_nonneg _
  have hfirst : 0 ≤ radialFirst r a := by unfold radialFirst; positivity
  exact mul_nonpos_of_nonpos_of_nonneg (pricedFirst_neg hy hQ).le hfirst

theorem pricedEnvelope_le_tangent_of_sq (kind : PricedKind) {r η a₀ a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r)
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r)) (ha : a ∈ physicalDomain r) :
    pricedEnvelope kind r η a ≤
      pricedEnvelope kind r η a₀+envelopeFirst kind r η a₀*(a-a₀) := by
  have hconc := pricedEnvelope_concaveOn_of_sq kind hr hbound hη0 hη
  have hd := hasDerivAt_pricedEnvelope kind hr hbound ha₀ hη0 hη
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

theorem pricedEnvelope_le_tangent (kind : PricedKind) {r η a₀ a : ℝ}
    (hr : 0 < r) (hbound : r ≤ 1/Real.sqrt 17) (hη0 : 0 ≤ η)
    (hη : η ≤ 1/(Real.sqrt (1/r^2-1)-2))
    (ha₀ : a₀ ∈ Set.Ico 0 (Real.arcsin r/Real.pi))
    (ha : a ∈ Set.Icc 0 (Real.arcsin r/Real.pi)) :
    pricedEnvelope kind r η a ≤
      pricedEnvelope kind r η a₀+envelopeFirst kind r η a₀*(a-a₀) :=
  pricedEnvelope_le_tangent_of_sq kind hr (radius_bound_of_sqrt hr hbound) hη0 hη ha₀ ha

/-- Pointwise support of the actual angular capacity by the actual maximum. -/
theorem pricedEnvelope_maximum (kind : PricedKind) {r η a u : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ physicalDomain r)
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity kind r a u-η*u ≤ pricedEnvelope kind r η a :=
  envelopeProfile_maximum kind (radial_bounds hr hbound ha).2.2.2.2 hη0
    (radial_local_price hr hbound ha hη0 hη) u hu

theorem pricedEnvelope_isGreatest (kind : PricedKind) {r η a : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ physicalDomain r)
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) :
    IsGreatest ((fun u => chordCapacity kind r a u-η*u) '' Set.Icc (0 : ℝ) (1/2))
      (pricedEnvelope kind r η a) :=
  envelopeProfile_isGreatest kind (radial_bounds hr hbound ha).2.2.2.2 hη0
    (radial_local_price hr hbound ha hη0 hη)

theorem pricedEnvelope_eq_of_stationary (kind : PricedKind) {r η a u : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (ha : a ∈ physicalDomain r)
    (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r) (hu : u ∈ Set.Icc (0 : ℝ) (1/2))
    (hs : angularFirst kind (radialT r a) u=η) :
    pricedEnvelope kind r η a=chordCapacity kind r a u-η*u :=
  envelopeProfile_eq_of_stationary kind (radial_bounds hr hbound ha).2.2.2.2 hη0
    (radial_local_price hr hbound ha hη0 hη) hu hs

theorem pricedEnvelope_sum_le_tangent {n : ℕ} (kind : PricedKind) {r η a₀ : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r)
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r))
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ physicalDomain r) :
    (∑ i, pricedEnvelope kind r η (a i)) ≤
      (n : ℝ)*pricedEnvelope kind r η a₀+
        envelopeFirst kind r η a₀*((∑ i, a i)-(n : ℝ)*a₀) := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    pricedEnvelope_le_tangent_of_sq kind hr hbound hη0 hη ha₀ (ha i))
  calc
    _ ≤ ∑ i : Fin n, (pricedEnvelope kind r η a₀+envelopeFirst kind r η a₀*(a i-a₀)) := hsum
    _ = _ := by
      simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
      ring

theorem pricedEnvelope_resource_bound {n : ℕ} (kind : PricedKind) {r η a₀ : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r)
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r))
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ physicalDomain r)
    (hresource : (n : ℝ)*a₀ ≤ ∑ i, a i) :
    (∑ i, pricedEnvelope kind r η (a i)) ≤ (n : ℝ)*pricedEnvelope kind r η a₀ := by
  have hsum := pricedEnvelope_sum_le_tangent kind hr hbound hη0 hη ha₀ a ha
  have hslope := envelopeFirst_nonpos kind hr hbound ha₀ hη0 hη
  have hproduct := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hresource)
  linarith

/-- Exact equalization of both wheel resources at any admissible stationary
anchor. The two budget inequalities are the explicit geometric input. -/
theorem chordCapacity_resource_bound {n : ℕ} (kind : PricedKind) {r η a₀ u₀ : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ criticalPrice r)
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc r)) (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) (1/2))
    (hstation : angularFirst kind (radialT r a₀) u₀=η)
    (a u : Fin n → ℝ) (ha : ∀ i, a i ∈ physicalDomain r)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (1/2))
    (harc : (n : ℝ)*a₀ ≤ ∑ i, a i) (hchord : (∑ i, u i) ≤ (n : ℝ)*u₀) :
    (∑ i, chordCapacity kind r (a i) (u i)) ≤ (n : ℝ)*chordCapacity kind r a₀ u₀ := by
  have hpoint := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    pricedEnvelope_maximum kind hr hbound (ha i) hη0 hη (hu i))
  have hpoint' : (∑ i, chordCapacity kind r (a i) (u i))-η*(∑ i, u i) ≤
      ∑ i, pricedEnvelope kind r η (a i) := by
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum] using hpoint
  have hsum := pricedEnvelope_resource_bound kind hr hbound hη0 hη ha₀ a ha harc
  have hanchor := pricedEnvelope_eq_of_stationary kind hr hbound ⟨ha₀.1,ha₀.2.le⟩
    hη0 hη hu₀ hstation
  rw [hanchor] at hsum
  have hprice := mul_le_mul_of_nonneg_left hchord hη0
  nlinarith

theorem pricedEnvelope_right_continuous (kind : PricedKind) {r η : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) (hη0 : 0 ≤ η) :
    ContinuousWithinAt (pricedEnvelope kind r η) (physicalDomain r) (maxArc r) :=
  pricedEnvelope_continuousOn kind hr hbound hη0 _ ⟨maxArc_nonneg hr,le_rfl⟩

theorem pricedEnvelope_right (kind : PricedKind) {r η : ℝ}
    (hr : 0 < r) (hbound : 17*r^2 ≤ 1) :
    pricedEnvelope kind r η (maxArc r)=
      envelopeProfile kind η (Real.sqrt (1-r^2)/r) := by
  rw [pricedEnvelope,radialT_right hr hbound]


end
end DiskCovering.Energy.SupportCapacity
