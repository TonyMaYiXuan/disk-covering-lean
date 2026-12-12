module

public import DiskCovering.N19.Configuration
public import DiskCovering.N19.Upper.Cells

@[expose] public section

namespace DiskCovering.N19.Upper
open Root (anchor0_distance anchors anchors_unit frame frame_distance frame_norm frame_preimage radius_eq_def radius_pos radius_sq unframe)
open Geometry.Basic (sqNorm)
noncomputable section

/-- Continuous coverage of the entire closed unit disk by the actual 19 centers.
No triangulation, winding argument, certificate flag, or numerical premise is used. -/
theorem centers_cover : covers 19 centers radius := by
  refine ⟨le_of_lt radius_pos, ?_⟩
  intro p hp
  let x := (unframe p).1
  let y := (unframe p).2
  have he : frame x y = p := frame_preimage p
  have hn : sqNorm p ≤ 1 := by simpa [sqNorm, inUnitDisk, sqDist] using hp
  have hf := frame_norm x y
  rw [he] at hf
  have hraw : 3*x^2+y^2 ≤ 13 := by nlinarith only [hn, hf]
  obtain ⟨i, hi⟩ := raw_lattice_cover x y hraw
  refine ⟨i, ?_⟩
  have hd := frame_distance x y (rawCenters i).1 (rawCenters i).2
  rw [he] at hd
  change sqDist p (centers i) = rawDist x y i / 13 at hd
  rw [hd, radius_sq]
  linarith only [hi]

theorem radius_feasible : feasible 19 radius := ⟨centers, centers_cover⟩

/-- This is sharpness for the specified lattice configuration, not a lower
bound for arbitrary 19-center coverings. The latter remains the global target. -/
theorem centers_cover_iff (r : ℝ) : covers 19 centers r ↔ radius ≤ r := by
  constructor
  · intro hc
    have ha : inUnitDisk (anchors 0) := by
      simpa [inUnitDisk, sqDist, sqNorm] using le_of_eq (anchors_unit 0)
    obtain ⟨i, hi⟩ := hc.2 (anchors 0) ha
    have hd := anchor0_distance i
    have hi' : sqDist (anchors 0) (Root.centers i) ≤ r ^ 2 := hi
    have hr := hc.1
    have hp := radius_pos
    nlinarith
  · intro hr
    refine ⟨radius_pos.le.trans hr, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := centers_cover.2 p hp
    refine ⟨i, hi.trans ?_⟩
    have hn := radius_pos
    nlinarith

theorem smaller_radius_rejected {r : ℝ} (hr : r < radius) : ¬ covers 19 centers r := by
  rw [centers_cover_iff]
  exact not_le_of_gt hr

theorem optimalRadius_le : optimalRadius 19 ≤ radius :=
  csInf_le (feasible_bddBelow 19) radius_feasible

theorem optimalRadius_le_inverse_sqrt : optimalRadius 19 ≤ 1/Real.sqrt 13 := by
  rw [← radius_eq_def]
  exact optimalRadius_le

end
end DiskCovering.N19.Upper
