module

public import DiskCovering.N10.Lower.Classification.EightCircleTransport
public import DiskCovering.N10.Lower.Classification.LowerPreparation

@[expose] public section

/-!
The actual eight-boundary-owner branch of an arbitrary
ten-disk cover of radius sigma<radius is impossible.

The points here are the already constructed physical radius-r intersections
of consecutive actual boundary owners. Their real circle incidences, real
boundary cuts, and true complementary covering disks populate the finite
transport. The h bound, compatible residual angles, step-three/step-four
distance bounds and odd-cycle contradiction are derived in its dependency
chain. No such conclusion is a field of this final cover-level theorem.
-/

namespace DiskCovering.N10.Lower.Classification.Inner.TwoInnerLower
open Root (radius radius_coarse_bounds)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialPhysicalIntersections
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.N10.Lower.Classification.EightCircleTransport
noncomputable section

def cycleIndex {centers : Fin 10 → Point} (C : BoundaryCycle centers)
    (hcount : C.count=8) (i : Fin 8) : Fin C.count := Fin.cast hcount.symm i

def cutIndex {centers : Fin 10 → Point} (C : BoundaryCycle centers)
    (hcount : C.count=8) (i : Fin 9) : Fin (C.count+1) :=
  Fin.cast (show 9=C.count+1 by omega) i

theorem cutIndex_succ {centers : Fin 10 → Point} (C : BoundaryCycle centers)
    (hcount : C.count=8) (i : Fin 8) :
    cutIndex C hcount i.succ = (cycleIndex C hcount i).succ := by
  apply Fin.ext
  rfl

theorem cutIndex_castSucc {centers : Fin 10 → Point} (C : BoundaryCycle centers)
    (hcount : C.count=8) (i : Fin 8) :
    cutIndex C hcount i.castSucc = (cycleIndex C hcount i).castSucc := by
  apply Fin.ext
  rfl

theorem cycleIndex_next {centers : Fin 10 → Point} (C : BoundaryCycle centers)
    (hcount : C.count=8) (i : Fin 8) :
    C.next (cycleIndex C hcount i) = cycleIndex C hcount (DiskCovering.N10.Lower.Classification.EightCircleTransport.next i) := by
  apply Fin.ext
  change (i.val+1)%C.count = (i.val+1)%8
  rw [hcount]

def data {centers : Fin 10 → Point} (C : BoundaryCycle centers)
    (hcount : C.count=8) : DiskCovering.N10.Lower.Classification.EightCircleTransport.Data where
  point i := C.innerIntersection radius (cycleIndex C hcount i)
  center i := centers (C.owner (cycleIndex C hcount i))
  cut i := 2*Real.pi*C.turns (cutIndex C hcount i)

private theorem unitPoint_of_turn (u : ℝ) :
    unitPoint (2*Real.pi*u) = boundaryPoint u := by
  simp only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,boundaryPoint,one_mul]

/-- Exact reindexing of the actual boundary cycle, with every incidence
discharged from the original smaller cover and its fixed-radius normalization. -/
theorem geometry {centers : Fin 10 → Point} {sigma : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers radius)
    (hc : covers 10 centers sigma) (hsigma : sigma < radius) (hcount : C.count=8) :
    DiskCovering.N10.Lower.Classification.EightCircleTransport.Geometry (data C hcount) := by
  constructor
  · have hlast : cutIndex C hcount 8 = Fin.last C.count := by
      apply Fin.ext
      change 8=C.count
      exact hcount.symm
    have hzero : cutIndex C hcount 0 = (⟨0,by omega⟩ : Fin (C.count+1)) := by
      apply Fin.ext
      rfl
    dsimp [data]
    rw [hlast,hzero,C.period]
    ring
  · intro i
    have hg := C.arc_span_pos (cycleIndex C hcount i)
    have hprod := mul_pos (show 0 < 2*Real.pi by positivity) hg
    dsimp [data]
    rw [cutIndex_succ,cutIndex_castSucc]
    nlinarith [hprod]
  · intro i
    have hg := C.halfArc_le_arcsin h radius_coarse_bounds.2 (cycleIndex C hcount i)
    dsimp [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] at hg
    dsimp [data]
    rw [cutIndex_succ,cutIndex_castSucc]
    nlinarith [hg]
  · intro i
    exact (C.innerIntersection_properties h hc hsigma (cycleIndex C hcount i)).1
  · intro i
    exact (C.innerIntersection_properties h hc hsigma (cycleIndex C hcount i)).2.1
  · intro i
    have hp := (C.innerIntersection_properties h hc hsigma (cycleIndex C hcount i)).2.2
    rw [cycleIndex_next C hcount i] at hp
    exact hp
  · intro i
    have hp := cell_distance_le h.covering (C.arc_endpoints (cycleIndex C hcount i)).1
    dsimp [data]
    rw [cutIndex_castSucc,unitPoint_of_turn]
    exact hp
  · intro i
    have hp := cell_distance_le h.covering (C.arc_endpoints (cycleIndex C hcount i)).2
    dsimp [data]
    rw [cutIndex_succ,unitPoint_of_turn]
    exact hp

theorem eight_boundary_impossible {centers : Fin 10 → Point} {sigma : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers radius)
    (hc : covers 10 centers sigma) (hsigma : sigma < radius) (hcount : C.count=8) : False := by
  obtain ⟨left,right,hne,hlabels,hpoints⟩ :=
    eight_boundary_inner_intersections_covered_by_two C h hc hsigma hcount
  have hsigmaSq : sigma^2 ≤ radius^2 := by
    have hR0 : 0 < radius := by linarith [radius_coarse_bounds.1]
    have hprod := mul_nonneg (sub_nonneg.mpr hsigma.le)
      (show 0 ≤ radius+sigma by linarith [hc.1])
    nlinarith [hprod]
  apply DiskCovering.N10.Lower.Classification.EightCircleTransport.no_two_disks (geometry C h hc hsigma hcount)
  refine ⟨![centers left,centers right],?_⟩
  intro i
  rcases (hpoints (cycleIndex C hcount i)).2.2.2 with hleft | hright
  · refine ⟨0,?_⟩
    change sqDist (C.innerIntersection radius (cycleIndex C hcount i)) (centers left) ≤ radius^2
    exact hleft.trans hsigmaSq
  · refine ⟨1,?_⟩
    change sqDist (C.innerIntersection radius (cycleIndex C hcount i)) (centers right) ≤ radius^2
    exact hright.trans hsigmaSq

end
end DiskCovering.N10.Lower.Classification.Inner.TwoInnerLower

namespace DiskCovering.N10.Lower.Classification.Inner
open Root (radius)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

/-- An arbitrary strict ten-disk cover reduces to the genuine nine-owner
branch. The eight-owner case is ruled out by its actual physical points. -/
theorem strict_cover_has_nine_boundary_owners {centers : Fin 10 → Point} {r : ℝ}
    (hc : covers 10 centers r) (hr : r < radius) :
    ∃ (sigma : ℝ) (moved : Fin 10 → Point) (C : BoundaryCycle moved),
      r < sigma ∧ sigma < radius ∧ covers 10 moved sigma ∧
      NormalizedCover moved radius ∧ C.count=9 := by
  obtain ⟨sigma,moved,C,hrSigma,hSigma,hcover,hnorm,hcases⟩ :=
    strict_cover_normalized_boundary_class hc hr
  rcases hcases with h8 | h9
  · exact False.elim (TwoInnerLower.eight_boundary_impossible C hnorm hcover hSigma h8)
  · exact ⟨sigma,moved,C,hrSigma,hSigma,hcover,hnorm,h9⟩

end
end DiskCovering.N10.Lower.Classification.Inner
