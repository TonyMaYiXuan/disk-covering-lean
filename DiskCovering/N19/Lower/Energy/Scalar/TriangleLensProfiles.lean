module

public import DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles
public import DiskCovering.N19.Lower.Energy.TriangleCapacityLens

@[expose] public section

/-!
Actual M/N support lines across all responsibility seams encountered by a
body-anchor certificate.  A linked N anchor has C>2 and B≥C.  Its left
branch is the complete saturated EG, whose own support-line theorem already
crosses the earlier G/EG seam.  The proof uses that theorem directly and
therefore needs no unproved global C¹-selection hypothesis.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles
open Root (radius radius_pos)

open Classification.Model
noncomputable section

def lensDomain (z : ℝ) : Set ℝ :=
  DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.branchDomain radius 0 1 (z + 1)

theorem lensDomain_mem {a z : ℝ} (hz : 0 < z) (ha : a ∈ domain z)
    (hb : (z + 1) ^ 2 ≤ (T a) ^ 2 - 1) : a ∈ lensDomain z := by
  refine ⟨ha.1, ?_⟩
  apply (DiskCovering.Energy.Analytic.TriangleCapacity.mem_physicalDomain_iff (show 0 < z + 1 by linarith)).mpr
  rw [argument_lens]
  exact ⟨by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1], by linarith, hb,
    by linarith [ha.2]⟩

theorem Mbody_concave (z : ℝ) (hz : 0 < z) :
    ConcaveOn ℝ (lensDomain z) (fun a => Mbody a z) := by
  have h := (DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.body_concaveOn_branch (shift := 0)
    radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths (by norm_num : (0 : ℝ) < 1)
    (by linarith : 0 < z + 1)).add_const (Real.arcsin (1 / (z + 1)) / Real.pi)
  have heq : DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body radius 0 1 (z + 1) +
      (fun _ : ℝ => Real.arcsin (1 / (z + 1)) / Real.pi) =
      (fun a => Mbody a z) := by
    funext a
    simp only [Pi.add_apply, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body, argument_lens, Mbody]
  change ConcaveOn ℝ (lensDomain z) _ at h
  rw [heq] at h
  exact h

theorem Nbody_concave (d z : ℝ) (hz : 0 < z) :
    ConcaveOn ℝ (lensDomain z) (fun a => Nbody a d z) := by
  have h := (DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.body_concaveOn_branch (shift := 0)
    radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths (by norm_num : (0 : ℝ) < 1)
    (by linarith : 0 < z + 1)).add_const (DiskCovering.Energy.Analytic.TriangleCapacity.e (z + 1) d)
  have heq : DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body radius 0 1 (z + 1) +
      (fun _ : ℝ => DiskCovering.Energy.Analytic.TriangleCapacity.e (z + 1) d) =
      (fun a => Nbody a d z) := by
    funext a
    simp only [Pi.add_apply, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body, argument_lens, Nbody]
  change ConcaveOn ℝ (lensDomain z) _ at h
  rw [heq] at h
  exact h

theorem hasDerivAt_Mbody {a z : ℝ} (hz : 0 < z) (ha : a ∈ Set.Ioo 0 A)
    (hb : (z + 1) ^ 2 ≤ (T a) ^ 2 - 1) (hstrict : T a - 2 < z) :
    HasDerivAt (fun x => Mbody x z) (MFirst a z) a := by
  have hai : a ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain radius) := by
    simpa only [DiskCovering.Energy.SupportCapacity.physicalDomain, DiskCovering.Energy.SupportCapacity.maxArc, A, interior_Icc] using ha
  have hp : DiskCovering.Energy.Analytic.TriangleCapacity.Physical
      (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 0 1 a) (z + 1) := by
    rw [argument_lens]
    exact ⟨by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha.1.le, ha.2.le⟩).1],
      by linarith, hb, by linarith⟩
  have h := (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.hasDerivAt_body radius_pos
    DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths hai hp (by rw [argument_lens]; linarith)).add_const
      (Real.arcsin (1 / (z + 1)) / Real.pi)
  simpa only [Mbody, MFirst, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body,
    DiskCovering.Energy.Analytic.TriangleCapacity.Radial.bodyFirst, argument_lens, div_one] using h

theorem hasDerivAt_Nbody {a d z : ℝ} (hz : 0 < z) (ha : a ∈ Set.Ioo 0 A)
    (hb : (z + 1) ^ 2 ≤ (T a) ^ 2 - 1) (hstrict : T a - 2 < z) :
    HasDerivAt (fun x => Nbody x d z) (NFirst a d z) a := by
  have h := ((hasDerivAt_Mbody hz ha hb hstrict).sub_const
    (Real.arcsin (1 / (z + 1)) / Real.pi)).add_const (DiskCovering.Energy.Analytic.TriangleCapacity.e (z + 1) d)
  simpa only [Mbody, Nbody, NFirst, add_sub_cancel_right] using h

theorem Mbody_eq_G_at_contact {a z : ℝ} (hz : 0 < z) (ha : a ∈ Set.Icc 0 A)
    (hcontact : (T a) ^ 2 = (z + 1) ^ 2 + 3) : Mbody a z = G a := by
  exact DiskCovering.N19.Lower.Energy.TriangleCapacity.lens_value_at_contact
    (by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha).1]) (by linarith) hcontact

theorem hasDerivAt_G_at_lens_contact {a z : ℝ} (hz : 0 < z) (ha : a ∈ Set.Ioo 0 A)
    (hcontact : (T a) ^ 2 = (z + 1) ^ 2 + 3) : HasDerivAt G (MFirst a z) a := by
  have hai : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin radius / Real.pi)) := by
    simpa only [A, interior_Icc] using ha
  have h := DiskCovering.Energy.SupportCapacity.CapacityCalculus.hasDerivAt_repeated radius_pos
    DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths hai
  change HasDerivAt G _ a at h
  apply h.congr_deriv
  have he := DiskCovering.N19.Lower.Energy.TriangleCapacity.lens_first_at_contact
    (by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha.1.le, ha.2.le⟩).1] : 2 < T a)
    (by linarith : 1 < z + 1) hcontact
  change DiskCovering.Energy.SupportCapacity.CapacityCalculus.outerFirst 2 (T a) *
    DiskCovering.Energy.SupportCapacity.radialFirst radius a =
      DiskCovering.Energy.Analytic.TriangleCapacity.eFirst (T a) (z + 1) * DiskCovering.Energy.SupportCapacity.radialFirst radius a
  rw [he, DiskCovering.Energy.SupportCapacity.CapacityCalculus.outerFirst_eq_profileFirst]

theorem M_eq_body_of_branch {a z : ℝ} (hz : 0 < z) (ha : a ∈ Set.Icc 0 A)
    (hb : (z + 1) ^ 2 + 3 ≤ (T a) ^ 2) : M a z = Mbody a z := by
  unfold M
  split_ifs with h
  · exact (Mbody_eq_G_at_contact hz ha (le_antisymm h hb)).symm
  · rfl

/-- A false-majorant M row supports the whole feasible M, including its
G branch and both continuous physical endpoints. -/
theorem M_le_body_tangent {a a₀ z : ℝ} (hz : 0 < z)
    (ha₀ : a₀ ∈ Set.Ioo 0 A) (ha : a ∈ domain z)
    (hb₀ : (z + 1) ^ 2 ≤ (T a₀) ^ 2 - 3) (hstrict : T a₀ - 2 < z) :
    M a z ≤ Mbody a₀ z + MFirst a₀ z * (a - a₀) := by
  have ha₀c : a₀ ∈ Set.Icc 0 A := ⟨ha₀.1.le, ha₀.2.le⟩
  have hb₀' : (z + 1) ^ 2 ≤ (T a₀) ^ 2 - 1 := by linarith
  have ha₀domain : a₀ ∈ domain z := ⟨ha₀c, hstrict.le⟩
  by_cases hb : (z + 1) ^ 2 + 3 ≤ (T a) ^ 2
  · rw [M_eq_body_of_branch hz ha.1 hb]
    exact Mbody_le_tangent hz ha₀ ha hb₀' (by linarith) hstrict
  · rw [M, ite_eq_left (by linarith : (T a) ^ 2 ≤ (z + 1) ^ 2 + 3)]
    by_cases hcontact : (T a₀) ^ 2 = (z + 1) ^ 2 + 3
    · have h := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent Model.FGConcavity.G_concave
        ha₀c ha.1 (hasDerivAt_G_at_lens_contact hz ha₀ hcontact)
      rwa [← Mbody_eq_G_at_contact hz ha₀c hcontact] at h
    · let cutoff := Real.sqrt ((z + 1) ^ 2 + 3)
      have hcut : 0 ≤ cutoff := Real.sqrt_nonneg _
      have hcut2 : cutoff ^ 2 = (z + 1) ^ 2 + 3 := Real.sq_sqrt (by positivity)
      have hsquare : (z + 1) ^ 2 + 3 < (T a₀) ^ 2 :=
        lt_of_le_of_ne (by linarith) (Ne.symm hcontact)
      have hleft : T a < cutoff := by nlinarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1]
      have hright : cutoff < T a₀ := by nlinarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha₀c).1, hsquare]
      have haa₀ : a < a₀ := by
        by_contra hn
        have horder := T_monotone ha₀c ha.1 (le_of_not_gt hn)
        linarith
      have hTcontinuous : Continuous T := DiskCovering.Energy.SupportCapacity.continuous_radialT radius
      obtain ⟨seam, hs, hseam⟩ := intermediate_value_Ioo haa₀.le hTcontinuous.continuousOn
        (show cutoff ∈ Set.Ioo (T a) (T a₀) from ⟨hleft, hright⟩)
      have hsi : seam ∈ Set.Ioo 0 A := ⟨ha.1.1.trans_lt hs.1, hs.2.trans ha₀.2⟩
      have hsc : seam ∈ Set.Icc 0 A := ⟨hsi.1.le, hsi.2.le⟩
      have hseamContact : (T seam) ^ 2 = (z + 1) ^ 2 + 3 := by rw [hseam]; exact hcut2
      have hseamStrict : T seam - 2 < z := by
        have horder := T_monotone hsc ha₀c hs.2.le
        linarith
      have hseamBody : (z + 1) ^ 2 ≤ (T seam) ^ 2 - 1 := by linarith
      exact DiskCovering.Energy.Analytic.TriangleCapacity.transfer_tangent_left Model.FGConcavity.G_concave
        (Mbody_concave z hz) ha.1 hsc
        (lensDomain_mem hz ⟨hsc, hseamStrict.le⟩ hseamBody)
        (lensDomain_mem hz ha₀domain hb₀') hs.1.le hs.2
        (Mbody_eq_G_at_contact hz hsc hseamContact).symm
        (hasDerivAt_G_at_lens_contact hz hsi hseamContact)
        (hasDerivAt_Mbody hz hsi hseamBody hseamStrict)
        (hasDerivAt_Mbody hz ha₀ hb₀' hstrict)

theorem linked_gamma_physical {a d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    (ha : a ∈ linkedDomain d z) (hc : 2 ≤ linkedC d z)
    (hb : linkedC d z ≤ linkedB a z) : DiskCovering.Energy.Analytic.TriangleCapacity.Physical (z + 1) d := by
  have hT : 0 < T a := by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1]
  have hupper : T a ≤ d + 2 := by linarith [ha.2.1]
  have hp := mul_nonneg (sub_nonneg.mpr hupper)
    (show 0 ≤ d + 2 + T a by linarith)
  dsimp [linkedB, linkedC] at hc hb
  refine ⟨by linarith, hd, by nlinarith, ?_⟩
  nlinarith

theorem linked_beta_physical {a d z : ℝ} (hz : 0 < z)
    (ha : a ∈ linkedDomain d z) (hc : 2 ≤ linkedC d z)
    (hb : linkedC d z ≤ linkedB a z) : DiskCovering.Energy.Analytic.TriangleCapacity.Physical (T a) (z + 1) := by
  dsimp [linkedB] at hb
  exact ⟨by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1], by linarith,
    by linarith, by linarith [ha.2.2]⟩

theorem Nbody_eq_EGbody_at_contact {a d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    (ha : a ∈ linkedDomain d z) (hc : 2 ≤ linkedC d z)
    (hcontact : linkedB a z = linkedC d z) : Nbody a d z = EGbody a d := by
  have hβ := linked_beta_physical hz ha hc hcontact.ge
  have hγ := linked_gamma_physical hd hz ha hc hcontact.ge
  have hj : (T a) ^ 2 + d ^ 2 = 2 * (z + 1) ^ 2 + 2 := by
    dsimp [linkedB, linkedC] at hcontact
    linarith
  exact DiskCovering.N19.Lower.Energy.TriangleCapacity.joined_value hβ hγ hj

theorem NFirst_eq_EGFirst_at_contact {a d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    (ha : a ∈ linkedDomain d z) (hc : 2 ≤ linkedC d z)
    (hcontact : linkedB a z = linkedC d z) (hstrict : T a - 2 < z) :
    NFirst a d z = EGFirst a d := by
  have hβ := linked_beta_physical hz ha hc hcontact.ge
  have hγ := linked_gamma_physical hd hz ha hc hcontact.ge
  have hj : (T a) ^ 2 + d ^ 2 = 2 * (z + 1) ^ 2 + 2 := by
    dsimp [linkedB, linkedC] at hcontact
    linarith
  have he := DiskCovering.N19.Lower.Energy.TriangleCapacity.joined_first hβ hγ hj (by linarith)
  unfold NFirst MFirst EGFirst
  rw [he]
  ring

theorem EG_eq_body_at_linked_contact {a d z : ℝ} (hc : 2 < linkedC d z)
    (hcontact : linkedB a z = linkedC d z) : EG a d = EGbody a d := by
  have hnot : ¬(T a) ^ 2 ≤ d ^ 2 + 4 := by
    dsimp [linkedB, linkedC] at hc hcontact
    linarith
  exact ite_eq_right hnot

theorem N_eq_body_of_branch {a d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    (ha : a ∈ linkedDomain d z) (hc : 2 < linkedC d z)
    (hb : linkedC d z ≤ linkedB a z) : N a d z = Nbody a d z := by
  unfold N
  rw [ite_eq_right (not_le_of_gt hc)]
  split_ifs with h
  · have he := le_antisymm h hb
    rw [EG_eq_body_at_linked_contact hc he]
    exact (Nbody_eq_EGbody_at_contact hd hz ha hc.le he).symm
  · rfl

/-- A cap-body N row controls the complete feasible linked capacity.  Its
left-hand EG support already includes the still earlier G saturation. -/
theorem N_le_body_tangent {a a₀ d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    (ha₀ : a₀ ∈ Set.Ioo 0 A) (ha : a ∈ linkedDomain d z)
    (hc : 2 < linkedC d z) (hb₀ : linkedC d z ≤ linkedB a₀ z)
    (hstrictD : T a₀ - 2 < d) (hstrictZ : T a₀ - 2 < z) :
    N a d z ≤ Nbody a₀ d z + NFirst a₀ d z * (a - a₀) := by
  have ha₀c : a₀ ∈ Set.Icc 0 A := ⟨ha₀.1.le, ha₀.2.le⟩
  have ha₀domain : a₀ ∈ linkedDomain d z := ⟨ha₀c, hstrictD.le, hstrictZ.le⟩
  have hb₀' : (z + 1) ^ 2 ≤ (T a₀) ^ 2 - 1 := by
    dsimp [linkedB] at hb₀
    linarith
  by_cases hb : linkedC d z ≤ linkedB a z
  · rw [N_eq_body_of_branch hd hz ha hc hb]
    exact Nbody_le_tangent hz ha₀ ha hb₀'
      (by dsimp [linkedB] at hb; linarith) hstrictZ
  · rw [N, ite_eq_right (not_le_of_gt hc), ite_eq_left (le_of_not_ge hb)]
    by_cases hcontact : linkedB a₀ z = linkedC d z
    · have hegb : d ^ 2 ≤ (T a₀) ^ 2 - 4 := by
        dsimp [linkedB, linkedC] at hc hcontact
        linarith
      have h := EG_le_body_tangent hd ha₀ ⟨ha.1, ha.2.1⟩ hegb hstrictD
      rw [← Nbody_eq_EGbody_at_contact hd hz ha₀domain hc.le hcontact,
        ← NFirst_eq_EGFirst_at_contact hd hz ha₀domain hc.le hcontact hstrictZ] at h
      exact h
    · let cutoff := Real.sqrt (2 * (z + 1) ^ 2 - d ^ 2 + 2)
      have hrad : 0 ≤ 2 * (z + 1) ^ 2 - d ^ 2 + 2 := by
        dsimp [linkedC] at hc
        nlinarith [sq_nonneg (z + 1)]
      have hcut : 0 ≤ cutoff := Real.sqrt_nonneg _
      have hcut2 : cutoff ^ 2 = 2 * (z + 1) ^ 2 - d ^ 2 + 2 := Real.sq_sqrt hrad
      have hbranchStrict : linkedC d z < linkedB a₀ z :=
        lt_of_le_of_ne hb₀ (Ne.symm hcontact)
      have hleft : T a < cutoff := by
        dsimp [linkedB, linkedC] at hb
        nlinarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1]
      have hright : cutoff < T a₀ := by
        dsimp [linkedB, linkedC] at hbranchStrict
        nlinarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha₀c).1]
      have haa₀ : a < a₀ := by
        by_contra hn
        have horder := T_monotone ha₀c ha.1 (le_of_not_gt hn)
        linarith
      have hTcontinuous : Continuous T := DiskCovering.Energy.SupportCapacity.continuous_radialT radius
      obtain ⟨seam, hs, hseam⟩ := intermediate_value_Ioo haa₀.le hTcontinuous.continuousOn
        (show cutoff ∈ Set.Ioo (T a) (T a₀) from ⟨hleft, hright⟩)
      have hsi : seam ∈ Set.Ioo 0 A := ⟨ha.1.1.trans_lt hs.1, hs.2.trans ha₀.2⟩
      have hsc : seam ∈ Set.Icc 0 A := ⟨hsi.1.le, hsi.2.le⟩
      have hseamContact : linkedB seam z = linkedC d z := by
        dsimp [linkedB, linkedC]
        rw [hseam]
        linarith [hcut2]
      have horder := T_monotone hsc ha₀c hs.2.le
      have hseamStrictD : T seam - 2 < d := by linarith
      have hseamStrictZ : T seam - 2 < z := by linarith
      have hseamDomain : seam ∈ linkedDomain d z :=
        ⟨hsc, hseamStrictD.le, hseamStrictZ.le⟩
      have hseamBody : (z + 1) ^ 2 ≤ (T seam) ^ 2 - 1 := by
        dsimp [linkedB] at hseamContact
        linarith
      have hEGbody : d ^ 2 ≤ (T seam) ^ 2 - 4 := by
        dsimp [linkedB, linkedC] at hc hseamContact
        linarith
      have hleftLine := EG_le_body_tangent hd hsi ⟨ha.1, ha.2.1⟩ hEGbody hseamStrictD
      rw [← Nbody_eq_EGbody_at_contact hd hz hseamDomain hc.le hseamContact,
        ← NFirst_eq_EGFirst_at_contact hd hz hseamDomain hc.le hseamContact hseamStrictZ]
        at hleftLine
      exact DiskCovering.N19.Lower.Energy.TriangleCapacity.transfer_tangent_left_of_line (Nbody_concave d z hz)
        (lensDomain_mem hz ⟨hsc, hseamStrictZ.le⟩ hseamBody)
        (lensDomain_mem hz ⟨ha₀c, hstrictZ.le⟩ hb₀') hs.1.le hs.2 hleftLine
        (hasDerivAt_Nbody hz hsi hseamBody hseamStrictZ)
        (hasDerivAt_Nbody hz ha₀ hb₀' hstrictZ)

end
end DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles
