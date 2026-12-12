module

public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking

@[expose] public section

/-!
A real disk missing the origin has a single compatible direction interval.
The center phase, every represented point, and the interval width are tied
to the same real points.  This is the geometric source of the F/G capacities.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (dot length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg)

open Geometry.Wheel.RelativeBoundaryAngle Geometry.Wheel.PolarChordDistance

noncomputable section

private theorem cosine_abs (x : ℝ) : Real.cos |x| = Real.cos x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.cos_neg]

theorem disk_projection_pos {c p : Point} {θ R : ℝ}
    (hc : c = polarPoint (length c) θ) (hR : 0 ≤ R) (hsep : R < length c)
    (hp : sqDist p c ≤ R ^ 2) : 0 < dot (unitPoint θ) p := by
  have hn := length_nonneg c
  have he : sqDist p c = sqNorm p + length c ^ 2 -
      2 * length c * dot (unitPoint θ) p := by
    rw [sqDist_eq, ← length_sq c]
    have hdot : dot p c = length c * dot (unitPoint θ) p := by
      calc
        _ = dot p (polarPoint (length c) θ) := congrArg (dot p) hc
        _ = _ := by unfold dot unitPoint polarPoint; ring
    rw [hdot]
    ring
  by_contra! hnot
  have hdot := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * length c by positivity) hnot
  have hstrict : R ^ 2 < length c ^ 2 := by
    have hprod := mul_pos (sub_pos.mpr hsep) (by linarith : 0 < length c + R)
    nlinarith
  nlinarith [sqNorm_nonneg p]

/-- The actual point has the unique lift in the center's half-turn window,
and that lift is bounded by the sharp tangent half-angle of the disk. -/
theorem disk_angleLift_cap {c p : Point} {θ R : ℝ}
    (hc : c = polarPoint (length c) θ) (hR : 0 ≤ R) (hsep : R < length c)
    (hp : sqDist p c ≤ R ^ 2) :
    0 < length p ∧ p = polarPoint (length p) (angleLift p θ) ∧
      |angleLift p θ - θ| ≤ Real.arcsin (R / length c) := by
  have hproj := disk_projection_pos hc hR hsep hp
  have hp0 := length_pos_of_projection hproj
  have hrepr := angleLift_represents hproj
  have hwindow := angleLift_mem p θ
  let η := angleLift p θ - θ
  have hηhalf : |η| ≤ Real.pi / 2 := abs_le.mpr hwindow
  have hηpi : |η| ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin |η| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hηpi
  have he : sqDist p c =
      (length p - length c * Real.cos |η|) ^ 2 +
        (length c * Real.sin |η|) ^ 2 := by
    rw [sqDist_eq, ← length_sq p, ← length_sq c]
    have hdot : dot p c = length p * length c * Real.cos (θ - angleLift p θ) := by
      calc
        _ = dot (polarPoint (length p) (angleLift p θ))
            (polarPoint (length c) θ) := congrArg₂ dot hrepr hc
        _ = _ := dot_polarPoint _ _ _ _
    rw [hdot]
    have hcη : Real.cos (θ - angleLift p θ) = Real.cos |η| := by
      rw [cosine_abs]
      change Real.cos (θ - angleLift p θ) = Real.cos (angleLift p θ - θ)
      rw [show θ - angleLift p θ = -(angleLift p θ - θ) by ring, Real.cos_neg]
    rw [hcη]
    have hcircle := congrArg (fun s : ℝ => length c ^ 2 * s)
      (Real.sin_sq_add_cos_sq |η|)
    nlinarith
  have hc0 : 0 < length c := lt_of_le_of_lt hR hsep
  have hsin : Real.sin |η| ≤ R / length c := by
    apply (le_div_iff₀ hc0).mpr
    have hnonneg : 0 ≤ length c * Real.sin |η| := mul_nonneg hc0.le hsin0
    have hsq : (length c * Real.sin |η|) ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_nonneg (length p - length c * Real.cos |η|)]
    nlinarith
  have hratio : R / length c ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have hnonneg := div_nonneg hR hc0.le
      linarith
    · apply (div_le_iff₀ hc0).mpr
      simpa using hsep.le
  have hdom : |η| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg η, Real.pi_pos], hηhalf⟩
  exact ⟨hp0, hrepr, (Real.le_arcsin_iff_sin_le hdom hratio).mpr hsin⟩

theorem disk_direction_interval {c : Point} {R : ℝ}
    (hR : 0 ≤ R) (hsep : R < length c) :
    ∃ θ : ℝ, ∀ p : Point, sqDist p c ≤ R ^ 2 →
      0 < length p ∧ ∃ φ : ℝ,
        φ ∈ Set.Icc (θ - Real.arcsin (R / length c))
          (θ + Real.arcsin (R / length c)) ∧
        p = polarPoint (length p) φ := by
  obtain ⟨θ, hθ, hc⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (lt_of_le_of_lt hR hsep)
  refine ⟨θ, ?_⟩
  intro p hp
  obtain ⟨hp0, hrepr, hcap⟩ := disk_angleLift_cap hc hR hsep hp
  have hbounds := abs_le.mp hcap
  exact ⟨hp0, angleLift p θ,
    ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩, hrepr⟩

end
end DiskCovering.N15.Lower.Classification
