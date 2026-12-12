module

public import DiskCovering.N15.Lower.Classification.ActualCoreBudget
public import DiskCovering.Geometry.Circle.CircleArcConvexity

@[expose] public section

/-!
The radial lower bound of an actual owner is recovered from the two
endpoints of its own responsibility arc.  These are the same endpoints
and the same owner already supplied by the real boundary-cycle theorem.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (dot dot_comm dot_le_length_mul length length_le_of_sq_le length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.Wheel.RelativeBoundaryAngle Geometry.Circle.CircleArcConvexity Geometry.Wheel.PolarChordDistance
open Geometry.UnitDiskVoronoi

noncomputable section

theorem radial_lower_of_two_anchors {p : Point} {θ a : ℝ}
    (ha : PhysicalResponsibility a)
    (hleft : sqDist (unitPoint (θ - Real.pi * a)) p ≤ radiusMajorant ^ 2)
    (hright : sqDist (unitPoint (θ + Real.pi * a)) p ≤ radiusMajorant ^ 2) :
    supportingRadius a ≤ length p := by
  let c := Real.cos (Real.pi * a)
  let d := Real.sqrt (radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2)
  have hc : 0 ≤ c := (physical_cosine_pos ha).le
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = radiusMajorant ^ 2 - Real.sin (Real.pi * a) ^ 2 :=
    Real.sq_sqrt (physical_radical_nonneg ha)
  have he : vadd (unitPoint (θ - Real.pi * a)) (unitPoint (θ + Real.pi * a)) =
      vsmul (2 * c) (unitPoint θ) := by
    rw [unit_pair_sum]
    have harg : ((θ + Real.pi * a) - (θ - Real.pi * a)) / 2 = Real.pi * a := by ring
    have hmid : ((θ - Real.pi * a) + (θ + Real.pi * a)) / 2 = θ := by ring
    rw [harg, hmid]
  have hdot : dot p (unitPoint (θ - Real.pi * a)) +
      dot p (unitPoint (θ + Real.pi * a)) = 2 * c * dot p (unitPoint θ) := by
    calc
      _ = dot p (vadd (unitPoint (θ - Real.pi * a))
          (unitPoint (θ + Real.pi * a))) := by unfold dot vadd; ring
      _ = _ := by rw [he]; unfold dot vsmul; ring
  have hL : 1 + sqNorm p - 2 * dot p (unitPoint (θ - Real.pi * a)) ≤
      radiusMajorant ^ 2 := by
    simpa only [sqDist_eq, unitPoint_sqNorm, dot_comm (unitPoint (θ - Real.pi * a)) p]
      using hleft
  have hR : 1 + sqNorm p - 2 * dot p (unitPoint (θ + Real.pi * a)) ≤
      radiusMajorant ^ 2 := by
    simpa only [sqDist_eq, unitPoint_sqNorm, dot_comm (unitPoint (θ + Real.pi * a)) p]
      using hright
  have hp := dot_le_length_mul p (unitPoint θ)
  rw [unitPoint_length, mul_one] at hp
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * c by positivity)
  have hsq := length_sq p
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi * a)
  have hdist : (length p - c) ^ 2 ≤ d ^ 2 := by
    dsimp [c] at *
    nlinarith
  have hlower : c - d ≤ length p := by
    by_contra! hn
    have hpos : 0 < (c - length p - d) * (c - length p + d) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  exact hlower

namespace ActualBoundaryData
open Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem owner_radial_lower (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    supportingRadius (D.responsibility b) ≤ length (D.prepared.center (D.cycle.owner b)) := by
  let u := D.cycle.turns b.castSucc
  let v := D.cycle.turns b.succ
  let θ := Real.pi * (u + v)
  have ha := D.responsibility_physical hρ b
  have hsquare : ρ ^ 2 ≤ radiusMajorant ^ 2 := by
    have hnonneg := D.prepared.cover.1
    nlinarith [radiusMajorant_pos]
  have hends := D.cycle.arc_endpoints b
  have hleft := (cell_distance_le D.prepared.cover hends.1).trans hsquare
  have hright := (cell_distance_le D.prepared.cover hends.2).trans hsquare
  have heleft : unitPoint (θ - Real.pi * D.responsibility b) = boundaryPoint u := by
    rw [unitPoint_eq_boundaryPoint]
    congr 1
    have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    dsimp [θ, u, v, responsibility]
    field_simp [hp]
    ring
  have heright : unitPoint (θ + Real.pi * D.responsibility b) = boundaryPoint v := by
    rw [unitPoint_eq_boundaryPoint]
    congr 1
    have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    dsimp [θ, u, v, responsibility]
    field_simp [hp]
    ring
  exact radial_lower_of_two_anchors ha (by rwa [heleft]) (by rwa [heright])

theorem owner_radial_gt_two_majorant (hρ : ρ < radiusMajorant)
    (b : Fin D.boundaryCount) :
    2 * radiusMajorant < length (D.prepared.center (D.cycle.owner b)) :=
  (two_radiusMajorant_lt_supportingRadius (D.responsibility_physical hρ b)).trans_le
    (D.owner_radial_lower hρ b)

/-- The same actual BII witness lies beyond `t(a)-U`.  Its radius-ρ disk
therefore misses the origin, with the precise radial denominator used by F. -/
theorem supported_witness_radial (hρ : ρ < radiusMajorant)
    (f : D.prepared.toPreparedCover.Face) (b : Fin D.boundaryCount)
    (hb : D.cycle.owner b ∈ f.val) :
    supportingRadius (D.responsibility b) - radiusMajorant <
      length (D.prepared.toPreparedCover.faceWitness f) := by
  have hrod := D.actual_face_rods f hb
  have hlen : length (vsub (D.prepared.toPreparedCover.faceWitness f)
      (D.prepared.center (D.cycle.owner b))) ≤ ρ :=
    length_le_of_sq_le D.prepared.cover.1 hrod
  have htri := length_vsub_triangle
    (D.prepared.center (D.cycle.owner b))
    (D.prepared.toPreparedCover.faceWitness f) (0, 0)
  rw [length_vsub_swap (D.prepared.center (D.cycle.owner b))
    (D.prepared.toPreparedCover.faceWitness f)] at htri
  have hz (p : Point) : vsub p (0, 0) = p := by
    apply Prod.ext <;> simp [vsub]
  rw [hz, hz] at htri
  have howner := D.owner_radial_lower hρ b
  linarith

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
