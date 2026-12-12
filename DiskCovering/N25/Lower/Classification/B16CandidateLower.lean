module

public import DiskCovering.N25.Lower.Classification.B16CandidateSource
public import DiskCovering.N25.Lower.Candidate.FullDomain

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B16CandidateSource
open Root (radius_nonneg)

namespace Diagram

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
  (D : Diagram C hB)

noncomputable def angle : DiskCovering.N25.Lower.Candidate.Angle := fun i =>
  2*Real.pi*D.phase.turn (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) i.val

private theorem step (j : Fin 16) :
    (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) (j.val+1) - (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) j.val =
      (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (index16 C hB j) := by
  change _ = (if j.val+1 < C.boundary.count then (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) (j.val+1)
    else 1) - (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) j.val
  by_cases hj : j.val+1 < C.boundary.count
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C.boundary) (Nat.le_of_not_gt hj)]

theorem ordered : DiskCovering.N25.Lower.Candidate.OrderedDomain D.angle := by
  let t := (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary)
  have ht : t 16 = t 0 + 1 := by
    change (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) 16 = (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) 0 + 1
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C.boundary) (le_of_eq hB), (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_zero C.boundary), zero_add]
  refine ⟨?_, ?_⟩
  · simp only [angle, Fin.val_zero, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn_zero, mul_zero]
  · intro i
    let j : Fin 16 := ⟨D.phase.gapIndex i, D.phase.gapIndex_lt i⟩
    have hg : DiskCovering.N25.Lower.Candidate.cyclicGap D.angle i =
        (2*Real.pi) * (D.phase.turn t (i.val+1)-D.phase.turn t i.val) := by
      by_cases hi : i.val+1 < 16
      · simp only [DiskCovering.N25.Lower.Candidate.cyclicGap, hi, dite_eq_left, angle, t, mul_sub]
      · have he : i.val+1 = 16 := by have := i.isLt; omega
        rw [he, D.phase.turn_period, D.phase.turn_zero]
        simp only [DiskCovering.N25.Lower.Candidate.cyclicGap, dite_eq_right hi, angle, t, zero_add, mul_sub, mul_one]
    rw [hg, D.phase.turn_step t ht i]
    change 0 ≤ 2*Real.pi*(t (j.val+1)-t j.val) ∧
      2*Real.pi*(t (j.val+1)-t j.val) ≤ 2*Real.pi*(DiskCovering.N25.Lower.Candidate.gapCap : ℝ)
    rw [show t (j.val+1)-t j.val = (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (index16 C hB j)
      from step (C := C) (hB := hB) j]
    refine ⟨mul_nonneg (by positivity) ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_pos C.boundary) _).le, ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C.boundary)]
    exact (C.gap_lt_cap _).le

noncomputable def point (v : DiskCovering.N25.Lower.Candidate.Vertex) : Point :=
  D.phase.frame (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary)
    ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C.boundary)
      ((original C hB D.site D.face).point (reindex D.phase (decode v))))

theorem realization : DiskCovering.N25.Lower.Candidate.Realization D.angle D.point ρ where
  radius_nonneg := C.cover.1
  anchor := by
    intro i
    have hi : decode (Fin.castAdd 57 i) = .anchor i := by
      simp only [decode, Fin.val_castAdd, i.isLt, dite_eq_left]
    rw [point, hi]
    change D.phase.frame _
      ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C.boundary)
        (C.boundary.switch (index16 C hB ⟨D.phase.index i.val,D.phase.index_lt i.val⟩))) = _
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch C.boundary)]
    exact D.phase.frame_point (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) i.val
  rods := by
    intro e
    rw [point, point, D.phase.frame_sqDist, (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist C.boundary)]
    exact (original C hB D.site D.face).rod_sq_le (D.incidence (edge_incidence e))

include D in
theorem impossible : False :=
  (not_le_of_gt C.radius_lt)
    (DiskCovering.N25.Lower.Candidate.candidate_lower D.angle D.point ρ D.ordered D.realization)

end Diagram


end DiskCovering.N25.Lower.Classification.B16CandidateSource
