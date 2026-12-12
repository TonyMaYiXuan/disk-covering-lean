module

public import DiskCovering.N22.Lower.Residual.OwnerEndpoint
public import DiskCovering.N22.Lower.Residual.CapacityCalculus

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.EndpointCalculus

open Energy.Analytic.TriangleCapacity
noncomputable section

/-- The normalized lower radial coordinate of the actual witness. -/
def R (a : ℝ) : ℝ := ownerDistance a - 1

/-- The ball can meet an endpoint of normalized radius at most d only on
this closed domain. -/
def domain (d : ℝ) : Set ℝ :=
  {a | a ∈ Energy.SupportCapacity.physicalDomain U ∧ R a ≤ d + 1}

def first (a d : ℝ) : ℝ :=
  if R a ^ 2 ≤ d ^ 2 + 1 then DiskCovering.N22.Lower.Residual.CapacityCalculus.singleFirst U a
  else eFirst (R a) d * Energy.SupportCapacity.radialFirst U a

private theorem hu : 0 < U := by norm_num [U]
private theorem hu' : U ≤ 2 / 7 := by norm_num [U]

private theorem r_gt_one {a : ℝ} (ha : a ∈ Energy.SupportCapacity.physicalDomain U) :
    1 < R a := by
  have h : 5 / 2 ≤ ownerDistance a := DiskCovering.N22.Lower.Residual.CapacityCalculus.closed_radial_lower hu hu' ha
  unfold R
  linarith

private theorem r_convex : ConvexOn ℝ (Energy.SupportCapacity.physicalDomain U) R := by
  have he : Energy.Analytic.TriangleCapacity.Radial.argument U 1 1 = R := by
    funext a
    simp only [Energy.Analytic.TriangleCapacity.Radial.argument, div_one, R, ownerDistance,
      Energy.SupportCapacity.radialT, Energy.SupportCapacity.outerRadius, Energy.SupportCapacity.radialRoot]
  rw [← he]
  exact Energy.Analytic.TriangleCapacity.Radial.argument_convexOn (shift := 1) (scale := 1) hu hu' (by norm_num)

private theorem r_mono : MonotoneOn R (Energy.SupportCapacity.physicalDomain U) := by
  intro x hx y hy hxy
  exact sub_le_sub_right (Energy.Analytic.TriangleCapacity.Radial.radial_monotoneOn hu hu' hx hy hxy) 1

private theorem r_deriv {a : ℝ} (ha : a ∈ interior (Energy.SupportCapacity.physicalDomain U)) :
    HasDerivAt R (Energy.SupportCapacity.radialFirst U a) a :=
  (DiskCovering.N22.Lower.Residual.RadialCalculus.hasDerivAt_radial hu.ne' (DiskCovering.N22.Lower.Residual.RadialCalculus.interior_bounds hu hu' ha).2.2).sub_const 1

theorem convex_domain (d : ℝ) : Convex ℝ (domain d) := by
  intro x hx y hy p q hp hq hpq
  refine ⟨r_convex.1 hx.1 hy.1 hp hq hpq, ?_⟩
  have hr := r_convex.2 hx.1 hy.1 hp hq hpq
  have hp' := mul_le_mul_of_nonneg_left hx.2 hp
  have hq' := mul_le_mul_of_nonneg_left hy.2 hq
  simp only [smul_eq_mul] at hr ⊢
  calc
    _ ≤ _ := hr
    _ ≤ p * (d + 1) + q * (d + 1) := add_le_add hp' hq'
    _ = _ := by rw [← add_mul, hpq, one_mul]

private theorem body_deriv {a d : ℝ}
    (ha : a ∈ interior (Energy.SupportCapacity.physicalDomain U))
    (hp : Physical (R a) d) (hstrict : R a < d + 1) :
    HasDerivAt (fun t => e (R t) d)
      (eFirst (R a) d * Energy.SupportCapacity.radialFirst U a) a :=
  (hasDerivAt_e hp hstrict).comp a (r_deriv ha)

private theorem body_interval {x y d : ℝ} (hx : x ∈ domain d) (hy : y ∈ domain d)
    (hbody : d ^ 2 + 1 ≤ R x ^ 2) (hd : 0 < d) :
    ConcaveOn ℝ (Set.Icc x y) (fun t => e (R t) d) := by
  have hs : Set.Icc x y ⊆ Energy.SupportCapacity.physicalDomain U := by
    intro a ha
    exact ⟨hx.1.1.trans ha.1, ha.2.trans hy.1.2⟩
  apply comp_convex hd (r_convex.subset hs (convex_Icc _ _))
  intro a ha
  have hr := r_gt_one (hs ha)
  have hleft := r_mono hx.1 (hs ha) ha.1
  have hright := r_mono (hs ha) hy.1 ha.2
  exact ⟨hr, hd, by nlinarith [r_gt_one hx.1], hright.trans hy.2⟩

private theorem e_eq_body {a d : ℝ} (ha : a ∈ domain d) (hd : 0 < d)
    (hbody : d ^ 2 + 1 ≤ R a ^ 2) : endpointE a d = e (R a) d := by
  unfold endpointE Energy.Analytic.RadialEndpointCapacity.profile
  have hbody' : d ^ 2 + 1 ≤ (ownerDistance a - 1) ^ 2 := hbody
  by_cases h : (ownerDistance a - 1) ^ 2 ≤ d ^ 2 + 1
  · rw [ite_eq_left h]
    exact (e_eq_cap_at_contact (r_gt_one ha.1) hd (le_antisymm h hbody')).symm
  · rw [ite_eq_right h]
    rfl

private theorem e_eq_single {a d : ℝ} (h : R a ^ 2 ≤ d ^ 2 + 1) :
    endpointE a d = DiskCovering.N22.Lower.Residual.CapacityCalculus.single U a := by
  unfold endpointE Energy.Analytic.RadialEndpointCapacity.profile
  have h' : (ownerDistance a - 1) ^ 2 ≤ d ^ 2 + 1 := h
  rw [ite_eq_left h']
  rfl

/-- A support line on the whole feasible closed arc interval, even if the
line's anchor and the evaluated arc lie on opposite sides of tangency. -/
theorem le_tangent {a x d : ℝ} (hd : 0 < d)
    (ha : a ∈ interior (Energy.SupportCapacity.physicalDomain U)) (hstrict : R a < d + 1)
    (hx : x ∈ domain d) :
    endpointE x d ≤ endpointE a d + first a d * (x - a) := by
  have ha' : a ∈ domain d := ⟨interior_subset ha, hstrict.le⟩
  by_cases hcap : R a ^ 2 ≤ d ^ 2 + 1
  · rw [e_eq_single hcap, first, ite_eq_left hcap]
    have h := Energy.Analytic.RadialEndpointCapacity.profile_le_cap (r_gt_one hx.1) hd hx.2
    exact h.trans (Energy.Analytic.ConcaveSupportCertificate.le_tangent DiskCovering.N22.Lower.Residual.CapacityCalculus.single_U_concaveOn
      ha'.1 hx.1 (DiskCovering.N22.Lower.Residual.CapacityCalculus.hasDerivAt_single hu hu' ha))
  · have haBody : Physical (R a) d :=
      ⟨r_gt_one ha'.1, hd, by linarith, hstrict.le⟩
    rw [e_eq_body ha' hd (le_of_not_ge hcap), first, ite_eq_right hcap]
    have had := body_deriv ha haBody hstrict
    by_cases hxBody : d ^ 2 + 1 ≤ R x ^ 2
    · rw [e_eq_body hx hd hxBody]
      rcases le_total x a with hxa | hax
      · exact Energy.Analytic.ConcaveSupportCertificate.le_tangent
          (f := fun t => e (R t) d) (S := Set.Icc x a) (a := a) (x := x)
          (body_interval hx ha' hxBody hd) ⟨hxa, le_rfl⟩ ⟨le_rfl, hxa⟩ had
      · exact Energy.Analytic.ConcaveSupportCertificate.le_tangent
          (f := fun t => e (R t) d) (S := Set.Icc a x) (a := a) (x := x)
          (body_interval ha' hx (le_of_not_ge hcap) hd) ⟨le_rfl, hax⟩ ⟨hax, le_rfl⟩ had
    · have hxa : x < a := by
        by_contra hn
        have h := r_mono ha'.1 hx.1 (le_of_not_gt hn)
        nlinarith [r_gt_one ha'.1, r_gt_one hx.1]
      have hcont : Continuous (fun t => R t ^ 2) :=
        ((DiskCovering.N22.Lower.Residual.RadialCalculus.continuous_radial U).sub continuous_const).pow 2
      obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hxa.le hcont.continuousOn
        (show d ^ 2 + 1 ∈ Set.Icc (R x ^ 2) (R a ^ 2) from
          ⟨le_of_not_ge hxBody, le_of_not_ge hcap⟩)
      have hxs : x < s := lt_of_le_of_ne hs.1 (by intro h; subst s; exact hxBody heq.ge)
      have hsa : s < a := lt_of_le_of_ne hs.2 (by intro h; subst s; exact hcap heq.le)
      have hsi : s ∈ interior (Energy.SupportCapacity.physicalDomain U) := by
        change s ∈ interior (Set.Icc (0 : ℝ) (Energy.SupportCapacity.maxArc U))
        rw [interior_Icc]
        exact ⟨hx.1.1.trans_lt hxs, hsa.trans_le ha'.1.2⟩
      have hsR : R s ≤ R a := r_mono (interior_subset hsi) ha'.1 hsa.le
      have hsp : s ∈ domain d := ⟨interior_subset hsi, hsR.trans hstrict.le⟩
      have hsBody : Physical (R s) d := ⟨r_gt_one hsp.1, hd, by linarith, hsp.2⟩
      have hsd := body_deriv hsi hsBody (hsR.trans_lt hstrict)
      have heFirst := eFirst_eq_profileFirst_at_contact (r_gt_one hsp.1) hd heq
      have hmatch : eFirst (R s) d * Energy.SupportCapacity.radialFirst U s =
          DiskCovering.N22.Lower.Residual.CapacityCalculus.singleFirst U s := by
        have hrad : ownerDistance s = DiskCovering.N22.Lower.Residual.RadialCalculus.radial U s := rfl
        rw [heFirst]
        simp only [Energy.SupportCapacity.profileFirst, Energy.SupportCapacity.profileRoot, sub_zero, R, hrad,
          Energy.SupportCapacity.CapacityCalculus.singleFirst, Energy.SupportCapacity.CapacityCalculus.outerFirst]
      rw [hmatch] at hsd
      have hvalue : DiskCovering.N22.Lower.Residual.CapacityCalculus.single U s = e (R s) d :=
        (e_eq_cap_at_contact (r_gt_one hsp.1) hd heq).symm
      rw [e_eq_single (le_of_not_ge hxBody)]
      exact transfer_tangent_left DiskCovering.N22.Lower.Residual.CapacityCalculus.single_U_concaveOn
        (body_interval hsp ha' heq.ge hd) hx.1 hsp.1 ⟨le_rfl, hsa.le⟩
        ⟨hsa.le, le_rfl⟩ hxs.le hsa hvalue (DiskCovering.N22.Lower.Residual.CapacityCalculus.hasDerivAt_single hu hu' hsi)
        hsd had

/-- E is concave on its entire closed feasible arc domain, including the
zero arc, the saturation contact and the degenerate triangle endpoint. -/
theorem concaveOn (d : ℝ) (hd : 0 < d) :
    ConcaveOn ℝ (domain d) (fun a => endpointE a d) := by
  refine ⟨convex_domain d, ?_⟩
  intro x hx y hy p q hp hq hpq
  rcases eq_or_lt_of_le hp with hp0 | hp'
  · have hpz : p = 0 := hp0.symm
    have hq1 : q = 1 := by linarith
    simp [hpz, hq1]
  rcases eq_or_lt_of_le hq with hq0 | hq'
  · have hqz : q = 0 := hq0.symm
    have hp1 : p = 1 := by linarith
    simp [hqz, hp1]
  by_cases hxy : x = y
  · subst y
    simp only [smul_eq_mul, ← add_mul, hpq, one_mul, le_refl]
  let z := p * x + q * y
  have hz : z ∈ domain d := convex_domain d hx hy hp hq hpq
  have hconv : R z ≤ p * R x + q * R y := r_convex.2 hx.1 hy.1 hp hq hpq
  have hlow : 0 < z := by
    have hx0 := hx.1.1
    have hy0 := hy.1.1
    rcases lt_or_gt_of_ne hxy with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp hx0) (mul_pos hq' (hx0.trans_lt h))
    · exact add_pos_of_pos_of_nonneg (mul_pos hp' (hy0.trans_lt h)) (mul_nonneg hq hy0)
  have hhi : z < Energy.SupportCapacity.maxArc U := by
    have hx1 := hx.1.2
    have hy1 := hy.1.2
    have hzEq : Energy.SupportCapacity.maxArc U - z =
        p * (Energy.SupportCapacity.maxArc U - x) + q * (Energy.SupportCapacity.maxArc U - y) := by
      dsimp [z]
      nlinarith [congrArg (fun t : ℝ => t * Energy.SupportCapacity.maxArc U) hpq]
    apply sub_pos.mp
    rw [hzEq]
    rcases lt_or_gt_of_ne hxy with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hp' (sub_pos.mpr (h.trans_le hy1)))
        (mul_nonneg hq (sub_nonneg.mpr hy1))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp (sub_nonneg.mpr hx1))
        (mul_pos hq' (sub_pos.mpr (h.trans_le hx1)))
  have hzInt : z ∈ interior (Energy.SupportCapacity.physicalDomain U) := by
    change z ∈ interior (Set.Icc (0 : ℝ) (Energy.SupportCapacity.maxArc U))
    rw [interior_Icc]
    exact ⟨hlow, hhi⟩
  change p * endpointE x d + q * endpointE y d ≤ endpointE z d
  rcases lt_or_eq_of_le hz.2 with hstrict | hflat
  · have hxline := mul_le_mul_of_nonneg_left (le_tangent hd hzInt hstrict hx) hp
    have hyline := mul_le_mul_of_nonneg_left (le_tangent hd hzInt hstrict hy) hq
    have hc : p * (endpointE z d + first z d * (x - z)) +
        q * (endpointE z d + first z d * (y - z)) = endpointE z d := by
      calc
        _ = (p + q) * endpointE z d +
            first z d * ((p * x + q * y) - (p + q) * z) := by ring
        _ = _ := by rw [hpq]; change 1 * endpointE z d + first z d * (z - 1 * z) = _; ring
    linarith
  · have hzEq : (p * R x + q * R y) +
        (p * (d + 1 - R x) + q * (d + 1 - R y)) = d + 1 := by
      calc
        _ = (p + q) * (d + 1) := by ring
        _ = _ := by rw [hpq, one_mul]
    have hpx := mul_nonneg hp (sub_nonneg.mpr hx.2)
    have hqy := mul_nonneg hq (sub_nonneg.mpr hy.2)
    have hxp : R x = d + 1 := by
      by_contra hn
      have h := mul_pos hp' (sub_pos.mpr (lt_of_le_of_ne hx.2 hn))
      linarith
    have hyp : R y = d + 1 := by
      by_contra hn
      have h := mul_pos hq' (sub_pos.mpr (lt_of_le_of_ne hy.2 hn))
      linarith
    change p * Energy.Analytic.RadialEndpointCapacity.profile (R x) d +
      q * Energy.Analytic.RadialEndpointCapacity.profile (R y) d ≤ Energy.Analytic.RadialEndpointCapacity.profile (R z) d
    rw [hxp, hyp, hflat, ← add_mul, hpq, one_mul]

end

end DiskCovering.N22.Lower.Residual.EndpointCalculus
