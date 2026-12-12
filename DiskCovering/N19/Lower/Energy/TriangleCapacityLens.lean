module

public import DiskCovering.Energy.Analytic.TriangleCapacitySeam

@[expose] public section

/-!
Exact contact identities for the two-rod lens capacities.
All trigonometric equalities are derived from the actual principal angles
and their [0,π] ranges.  No equality is inferred from a numerical enclosure.
-/

namespace DiskCovering.N19.Lower.Energy.TriangleCapacity
open DiskCovering.Energy.Analytic.TriangleCapacity (Physical b cap cosine cosine_mem delta delta_nonneg delta_pos e eFirst e_eq_cap_at_contact root_normalize)

noncomputable section

/-- At the common optimal witness radius the two unit-rod angles are
exactly the angle of the radius-two endpoint triangle. -/
theorem joined_value {u D d : ℝ}
    (hβ : Physical u D) (hγ : Physical D d)
    (hjoin : u ^ 2 + d ^ 2 = 2 * D ^ 2 + 2) :
    e u D + e D d = e (u / 2) (d / 2) := by
  have hu : 0 < u := by linarith [hβ.1]
  have hD := hβ.2.1
  have hd := hγ.2.1
  have hβc := cosine_mem hβ
  have hγc := cosine_mem hγ
  let q := Real.sqrt (delta u D)
  have hq2 : q ^ 2 = delta u D := Real.sq_sqrt (delta_nonneg hβ)
  have hΔ : delta D d = delta u D := by
    unfold delta b
    have he : D ^ 2 - d ^ 2 - 1 = u ^ 2 - D ^ 2 - 3 := by linarith
    rw [he]
    nlinarith [hjoin]
  have hcosβ : Real.cos (Real.arccos (cosine u D)) = cosine u D :=
    Real.cos_arccos (by linarith [hβc.1]) hβc.2
  have hcosγ : Real.cos (Real.arccos (cosine D d)) = cosine D d :=
    Real.cos_arccos (by linarith [hγc.1]) hγc.2
  have hsinβ : Real.sin (Real.arccos (cosine u D)) = q / (2 * D * u) := by
    rw [Real.sin_arccos, root_normalize hβ]
  have hsinγ : Real.sin (Real.arccos (cosine D d)) = q / (2 * d * D) := by
    rw [Real.sin_arccos, root_normalize hγ, hΔ]
  have hnumβ : u ^ 2 + D ^ 2 - 1 = b u D + 2 * D ^ 2 := by unfold b; ring
  have hnumγ : D ^ 2 + d ^ 2 - 1 = 2 * D ^ 2 - b u D := by unfold b; linarith
  have hcosSum : Real.cos (Real.arccos (cosine u D) + Real.arccos (cosine D d)) =
      (D ^ 2 - 1) / (u * d) := by
    rw [Real.cos_add, hcosβ, hcosγ, hsinβ, hsinγ]
    calc
      cosine u D * cosine D d - q / (2 * D * u) * (q / (2 * d * D)) =
          ((u ^ 2 + D ^ 2 - 1) * (D ^ 2 + d ^ 2 - 1) - q ^ 2) /
            (4 * D ^ 2 * u * d) := by
        unfold cosine
        field_simp [hu.ne', hD.ne', hd.ne']; ring
      _ = (D ^ 2 - 1) / (u * d) := by
        rw [hq2, hnumβ, hnumγ]
        unfold delta
        field_simp [hu.ne', hD.ne', hd.ne']; ring
  have hsmallCos : cosine (u / 2) (d / 2) = (D ^ 2 - 1) / (u * d) := by
    unfold cosine
    field_simp [hu.ne', hd.ne']
    nlinarith [hjoin]
  have hsum0 : 0 ≤ Real.arccos (cosine u D) + Real.arccos (cosine D d) :=
    add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  have hsumπ : Real.arccos (cosine u D) + Real.arccos (cosine D d) ≤ Real.pi := by
    have hβπ := Real.arccos_le_pi_div_two.mpr hβc.1
    have hγπ := Real.arccos_le_pi_div_two.mpr hγc.1
    linarith
  have hang : Real.arccos (cosine (u / 2) (d / 2)) =
      Real.arccos (cosine u D) + Real.arccos (cosine D d) :=
    Real.arccos_eq_of_eq_cos hsum0 hsumπ (hsmallCos.trans hcosSum.symm)
  unfold e
  rw [← add_div, hang]

theorem joined_first {u D d : ℝ}
    (hβ : Physical u D) (_hγ : Physical D d)
    (hjoin : u ^ 2 + d ^ 2 = 2 * D ^ 2 + 2) (hstrict : u < D + 1) :
    eFirst u D = eFirst (u / 2) (d / 2) / 2 := by
  have hu : 0 < u := by linarith [hβ.1]
  let q := Real.sqrt (delta u D)
  have hq : 0 < q := Real.sqrt_pos.mpr (delta_pos hβ hstrict)
  have hq2 : q ^ 2 = delta u D := Real.sq_sqrt (delta_nonneg hβ)
  have hb : b (u / 2) (d / 2) = (b u D - 2) / 2 := by
    unfold b
    nlinarith [hjoin]
  have hΔ : delta (u / 2) (d / 2) = delta u D / 4 := by
    unfold delta
    rw [hb]
    have hd2 : d ^ 2 = D ^ 2 - b u D + 1 := by unfold b; linarith
    rw [div_pow]
    nlinarith [hd2]
  have hroot : Real.sqrt (delta (u / 2) (d / 2)) = q / 2 := by
    have he : delta (u / 2) (d / 2) = (q / 2) ^ 2 := by rw [hΔ, div_pow, hq2]; norm_num
    rw [he, Real.sqrt_sq (by positivity : 0 ≤ q / 2)]
  unfold eFirst
  rw [hb, hroot]
  change -(b u D + 2) / (Real.pi * u * q) = _
  field_simp [hu.ne', hq.ne', Real.pi_ne_zero]; ring

/-- The lens/G contact has T²=D²+3.  Its two angles are still the actual
principal triangle and tangent angles at that exact contact. -/
theorem lens_value_at_contact {u D : ℝ}
    (hu : 2 < u) (hD : 1 < D) (hcontact : u ^ 2 = D ^ 2 + 3) :
    e u D + cap D = Real.arcsin (2 / u) / Real.pi := by
  let d := Real.sqrt (D ^ 2 - 1)
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd2 : d ^ 2 = D ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hβ : Physical u D :=
    ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  have hγ : Physical D d :=
    ⟨hD, hd, by nlinarith, by nlinarith⟩
  have hj := joined_value hβ hγ (by nlinarith)
  rw [e_eq_cap_at_contact hD hd (by nlinarith)] at hj
  have hcsmall : e (u / 2) (d / 2) = cap (u / 2) :=
    e_eq_cap_at_contact (by linarith) (by positivity) (by nlinarith)
  rw [hcsmall] at hj
  simpa only [cap, one_div_div] using hj

theorem lens_first_at_contact {u D : ℝ}
    (hu : 2 < u) (_hD : 1 < D) (hcontact : u ^ 2 = D ^ 2 + 3) :
    eFirst u D = DiskCovering.Energy.SupportCapacity.profileFirst 0 2 u := by
  have hu0 : 0 < u := by linarith
  have hb : b u D = 2 := by unfold b; linarith
  have hq : 0 < Real.sqrt (u ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
  have hq2 := Real.sq_sqrt (show 0 ≤ u ^ 2 - 4 by nlinarith)
  have hΔ : delta u D = (2 * Real.sqrt (u ^ 2 - 4)) ^ 2 := by
    unfold delta
    rw [hb, mul_pow, hq2]
    nlinarith
  have hroot : Real.sqrt (delta u D) = 2 * Real.sqrt (u ^ 2 - 4) := by
    rw [hΔ, Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (u ^ 2 - 4))]
  simp only [eFirst, hb, hroot, DiskCovering.Energy.SupportCapacity.profileFirst,
    DiskCovering.Energy.SupportCapacity.profileRoot, sub_zero]
  norm_num only [show (2 : ℝ) + 2 = 4 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num]
  field_simp [hu0.ne', hq.ne', Real.pi_ne_zero]; ring

/-- Transfer from a proved support inequality on the left.  This form also
allows the left function to have earlier, already justified seams. -/
theorem transfer_tangent_left_of_line {U : Set ℝ} {g : ℝ → ℝ}
    {y x seam anchor seamSlope anchorSlope : ℝ}
    (hg : ConcaveOn ℝ U g) (hgs : seam ∈ U) (hga : anchor ∈ U)
    (hxs : x ≤ seam) (hsa : seam < anchor)
    (hleft : y ≤ g seam + seamSlope * (x - seam))
    (hgd : HasDerivAt g seamSlope seam) (had : HasDerivAt g anchorSlope anchor) :
    y ≤ g anchor + anchorSlope * (x - anchor) := by
  have hgline := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent hg hga hgs had
  have hds : anchorSlope ≤ seamSlope :=
    (hg.le_slope_of_hasDerivAt hgs hga hsa had).trans
      (hg.slope_le_of_hasDerivAt hgs hga hsa hgd)
  have hmul := mul_le_mul_of_nonpos_right hds (sub_nonpos.mpr hxs)
  nlinarith

end
end DiskCovering.N19.Lower.Energy.TriangleCapacity
