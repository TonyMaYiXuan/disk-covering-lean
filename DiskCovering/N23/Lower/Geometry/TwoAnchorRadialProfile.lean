module

public import DiskCovering.N23.Lower.Geometry.TwoAnchorRadial

@[expose] public section

/-! Exact continuous information retained by the same-point two-anchor
quadratic.  Its square-root domain follows from that quadratic, rather
than being supplied as an extra realizability hypothesis.  The lower
radial profile and the full lifted span refer to the original point and
the original pair of anchors.  No fixed-point radius loss is promoted
to a uniform angular-capacity saving.
-/
namespace DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

def radialLower (r δ : ℝ) : ℝ :=
  Real.cos (Real.pi*δ)-Real.sqrt (r^2-(Real.sin (Real.pi*δ))^2)

def radialUpper (r δ : ℝ) : ℝ :=
  Real.cos (Real.pi*δ)+Real.sqrt (r^2-(Real.sin (Real.pi*δ))^2)

theorem square_bound {p : Point} {r δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤r^2) :
    (length p-Real.cos (Real.pi*δ))^2≤r^2-(Real.sin (Real.pi*δ))^2 := by
  nlinarith only [hquad,Real.sin_sq_add_cos_sq (Real.pi*δ)]

theorem radicand_nonneg {p : Point} {r δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤r^2) :
    0≤r^2-(Real.sin (Real.pi*δ))^2 :=
  (sq_nonneg (length p-Real.cos (Real.pi*δ))).trans (square_bound hquad)

/-- Both branches are retained.  In particular the lower square-root
branch is justified on its full actual domain, not extrapolated from
a numerical cosine gate. -/
theorem radial_bounds {p : Point} {r δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤r^2) :
    radialLower r δ≤length p ∧ length p≤radialUpper r δ := by
  have hn := radicand_nonneg hquad
  have hs := square_bound hquad
  have hab : |length p-Real.cos (Real.pi*δ)|≤
      Real.sqrt (r^2-(Real.sin (Real.pi*δ))^2) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt hn]
    exact hs
  obtain ⟨hl,hu⟩ := abs_le.mp hab
  dsimp only [radialLower,radialUpper]
  constructor <;> linarith only [hl,hu]

theorem sin_span_le {p : Point} {r δ : ℝ}
    (hr : 0≤r) (hδ : δ∈Set.Icc (0 : ℝ) (1/2))
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤r^2) :
    Real.sin (Real.pi*δ)≤r := by
  have hs0 : 0≤Real.sin (Real.pi*δ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hδ.1) (by nlinarith [Real.pi_pos,hδ.2])
  apply (sq_le_sq₀ hs0 hr).mp
  linarith only [radicand_nonneg hquad]

/-- The complete lifted interval must fit into the footprint of a disk
of radius r.  This is derived from the same-point quadratic; the larger
arc of the two endpoints cannot be chosen independently. -/
theorem span_le_arcsin {p : Point} {r δ : ℝ}
    (hr : 0≤r) (hδ : δ∈Set.Icc (0 : ℝ) (1/2))
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤r^2) :
    δ≤Real.arcsin r/Real.pi := by
  have h := Real.arcsin_le_arcsin (sin_span_le hr hδ hquad)
  rw [Real.arcsin_sin
    (by nlinarith [Real.pi_pos,hδ.1] : -(Real.pi/2)≤Real.pi*δ)
    (by nlinarith [Real.pi_pos,hδ.2] : Real.pi*δ≤Real.pi/2)] at h
  apply (le_div_iff₀ Real.pi_pos).mpr
  simpa only [mul_comm] using h

/-- A later exact rational radius threshold is meaningful only after
it has been verified for this same continuous lower profile. -/
theorem radius_ge_of_profile {p : Point} {r δ b : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤r^2)
    (hb : b≤radialLower r δ) : b≤length p :=
  hb.trans (radial_bounds hquad).1

end
end DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile
