module

public import DiskCovering.Energy.Analytic.TriangleCapacityRadial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
Exact saturation contacts and a one-dimensional support-line gluing lemma.
Only the branch contact needs a derivative.  In particular the degenerate
triangle endpoint is not assumed differentiable.
-/

namespace DiskCovering.Energy.Analytic.TriangleCapacity

noncomputable section

def cap (u : ℝ) : ℝ := Real.arcsin (1 / u) / Real.pi

theorem lower_lt_upper {d : ℝ} (hd : 0 < d) : Real.sqrt (d ^ 2 + 1) < d + 1 := by
  have hsq := Real.sq_sqrt (show 0 ≤ d ^ 2 + 1 by positivity)
  have hn := Real.sqrt_nonneg (d ^ 2 + 1)
  nlinarith

theorem hasDerivAt_cap {u : ℝ} (hu : 1 < u) :
    HasDerivAt cap (DiskCovering.Energy.SupportCapacity.profileFirst 0 1 u) u := by
  have h := DiskCovering.Energy.SupportCapacity.hasDerivAt_profile (j := 0) (c := 1)
    (T := u) (by norm_num) (by simpa using hu)
  have hf : DiskCovering.Energy.SupportCapacity.profile 0 1 = cap := by
    funext x
    simp only [DiskCovering.Energy.SupportCapacity.profile, sub_zero, cap]
  rwa [hf] at h

theorem e_eq_cap_at_contact {u d : ℝ}
    (hu : 1 < u) (hd : 0 < d) (hcontact : u ^ 2 = d ^ 2 + 1) :
    e u d = cap u := by
  have hu0 : 0 < u := by linarith
  have hc : cosine u d = d / u := by
    unfold cosine
    field_simp [hu0.ne', hd.ne']
    nlinarith [hcontact]
  have hrad : 1 - (1 / u) ^ 2 = (d / u) ^ 2 := by
    field_simp [hu0.ne']
    nlinarith [hcontact]
  have hcos : Real.cos (Real.arcsin (1 / u)) = d / u := by
    rw [Real.cos_arcsin, hrad, Real.sqrt_sq (div_nonneg hd.le hu0.le)]
  have ha0 : 0 ≤ Real.arcsin (1 / u) :=
    Real.arcsin_nonneg.mpr (by positivity)
  have haπ : Real.arcsin (1 / u) ≤ Real.pi := by
    linarith [Real.arcsin_le_pi_div_two (1 / u), Real.pi_pos]
  unfold e cap
  rw [hc, ← hcos, Real.arccos_cos ha0 haπ]

theorem eFirst_eq_profileFirst_at_contact {u d : ℝ}
    (hu : 1 < u) (hd : 0 < d) (hcontact : u ^ 2 = d ^ 2 + 1) :
    eFirst u d = DiskCovering.Energy.SupportCapacity.profileFirst 0 1 u := by
  have hu0 : 0 < u := by linarith
  have hb : b u d = 0 := by dsimp [b]; linarith
  have hΔ : delta u d = (2 * d) ^ 2 := by unfold delta; rw [hb]; ring
  have hq : Real.sqrt (delta u d) = 2 * d := by
    rw [hΔ, Real.sqrt_sq (by positivity : 0 ≤ 2 * d)]
  have hroot : Real.sqrt (u ^ 2 - 1) = d := by
    rw [show u ^ 2 - 1 = d ^ 2 by linarith, Real.sqrt_sq hd.le]
  simp only [eFirst, hb, zero_add, hq, DiskCovering.Energy.SupportCapacity.profileFirst,
    DiskCovering.Energy.SupportCapacity.profileRoot, sub_zero, one_pow, hroot]
  field_simp [hu0.ne', hd.ne', Real.pi_ne_zero]

theorem e_le_cap {u d : ℝ} (h : Physical u d) : e u d ≤ cap u := by
  have hu : 0 < u := by linarith [h.1]
  have hd := h.2.1
  have hi : 0 ≤ 1 - (1 / u) ^ 2 := by
    have hInv : (1 : ℝ) / u < 1 := (div_lt_one hu).mpr h.1
    have hInv0 : 0 < (1 : ℝ) / u := by positivity
    nlinarith
  have hroot2 := Real.sq_sqrt hi
  have hid : cosine u d ^ 2 - (1 - (1 / u) ^ 2) =
      b u d ^ 2 / (2 * d * u) ^ 2 := by
    unfold cosine b
    field_simp [hu.ne', hd.ne']; ring
  have hs : 0 ≤ cosine u d ^ 2 - (1 - (1 / u) ^ 2) := by
    rw [hid]
    positivity
  have hroot : Real.sqrt (1 - (1 / u) ^ 2) ≤ cosine u d := by
    have hc := cosine_pos h
    have hn := Real.sqrt_nonneg (1 - (1 / u) ^ 2)
    nlinarith
  have hc := Real.arccos_le_arccos hroot
  have he : Real.arccos (Real.sqrt (1 - (1 / u) ^ 2)) = Real.arcsin (1 / u) := by
    rw [← Real.cos_arcsin]
    apply Real.arccos_cos (Real.arcsin_nonneg.mpr (by positivity))
    linarith [Real.arcsin_le_pi_div_two (1 / u), Real.pi_pos]
  rw [he] at hc
  exact div_le_div_of_nonneg_right hc Real.pi_pos.le

/-- A right-branch tangent remains a support line to a left concave branch
when their real values and actual derivatives agree at the intervening
contact.  This is a support-line theorem, not an assumed C¹ extension. -/
theorem transfer_tangent_left {S U : Set ℝ} {f g : ℝ → ℝ}
    {x seam anchor seamSlope anchorSlope : ℝ}
    (hf : ConcaveOn ℝ S f) (hg : ConcaveOn ℝ U g)
    (hx : x ∈ S) (hs : seam ∈ S) (hgs : seam ∈ U) (hga : anchor ∈ U)
    (hxs : x ≤ seam) (hsa : seam < anchor)
    (hvalue : f seam = g seam)
    (hfd : HasDerivAt f seamSlope seam) (hgd : HasDerivAt g seamSlope seam)
    (had : HasDerivAt g anchorSlope anchor) :
    f x ≤ g anchor + anchorSlope * (x - anchor) := by
  have hfline := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent hf hs hx hfd
  have hgline := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent hg hga hgs had
  have hds : anchorSlope ≤ seamSlope :=
    (hg.le_slope_of_hasDerivAt hgs hga hsa had).trans
      (hg.slope_le_of_hasDerivAt hgs hga hsa hgd)
  have hmul := mul_le_mul_of_nonpos_right hds (sub_nonpos.mpr hxs)
  rw [hvalue] at hfline
  nlinarith


end
end DiskCovering.Energy.Analytic.TriangleCapacity
