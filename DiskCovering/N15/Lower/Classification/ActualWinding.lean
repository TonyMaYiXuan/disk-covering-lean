module

public import DiskCovering.N15.Lower.Classification.SignedWinding
public import DiskCovering.N15.Lower.Classification.DirectedBoundary
public import DiskCovering.N15.Lower.Classification.OriginCarrier

@[expose] public section

/-! The actual inner-face chain supplies a real simple cycle that meets
every ray from the origin.  This part is independent of the later F/G
capacity estimates and keeps the original face and site labels. -/
namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (InTriangle PreparedCover blend length sqDist_pos sqNorm vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Wheel.PolarChordDistance
noncomputable section

namespace FaceCombination
open Geometry.Basic (InTriangle PreparedCover)
variable {budget : ℕ} {ρ : ℝ} {C : PreparedCover budget ρ}
  {f : C.Face} {p : Point}

theorem inTriangle (H : FaceCombination C f p) :
    InTriangle (C.center (f.labels 0)) (C.center (f.labels 1))
      (C.center (f.labels 2)) p := by
  have he : ![C.center (f.labels 0), C.center (f.labels 1), C.center (f.labels 2)] =
      (fun i : Fin 3 => C.center (f.labels i)) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨H.weight, H.nonnegative, H.sum_one, ?_, ?_⟩
  · simpa only [he] using H.x_coordinate
  · simpa only [he] using H.y_coordinate

theorem positiveTriangle (H : FaceCombination C f p) :
    InTriangle (C.center (f.labels 0)) (C.center f.positiveSecond)
      (C.center f.positiveThird) p := by
  classical
  by_cases h : 0 < f.originalOrientation
  · simpa only [Geometry.UnitDiskVoronoi.VoronoiFace.positiveSecond, Geometry.UnitDiskVoronoi.VoronoiFace.positiveThird, h, ite_eq_left]
      using H.inTriangle
  · simpa [Geometry.UnitDiskVoronoi.VoronoiFace.positiveSecond, Geometry.UnitDiskVoronoi.VoronoiFace.positiveThird, h]
      using DiskCovering.N15.Lower.Classification.SignedAngle.inTriangle_swap_last H.inTriangle
end FaceCombination

namespace ActualBoundaryData
open Geometry.Basic (blend length sqDist_pos sqNorm vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def angularFaceWeight (f : D.ActualFace) : ℝ :=
  ∑ e ∈ f.positiveEdges, DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center e.1) (D.prepared.center e.2)

theorem angularFaceWeight_eq_triangle (f : D.ActualFace) :
    D.angularFaceWeight f = DiskCovering.N15.Lower.Classification.SignedAngle.triangleWeight
      (D.prepared.center (f.labels 0)) (D.prepared.center f.positiveSecond)
      (D.prepared.center f.positiveThird) := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have h1 : (a,b) ≠ (b,c) := fun h => hab (congrArg Prod.fst h)
  have h2 : (a,b) ≠ (c,a) := fun h => hac (congrArg Prod.fst h)
  have h3 : (b,c) ≠ (c,a) := fun h => hbc (congrArg Prod.fst h)
  simp [angularFaceWeight, Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges, DiskCovering.N15.Lower.Classification.SignedAngle.triangleWeight,
    a, b, c, h1, h2, h3, add_assoc]

theorem angularFaceWeight_nonneg (f : D.ActualFace) : 0 ≤ D.angularFaceWeight f := by
  rw [D.angularFaceWeight_eq_triangle]
  exact DiskCovering.N15.Lower.Classification.SignedAngle.triangleWeight_nonneg
    (f.positive_orientation D.prepared.general_position.no_three)

theorem angularFaceWeight_pos_of_origin (f : D.ActualFace)
    (H : FaceCombination D.prepared.toPreparedCover f (0,0)) :
    0 < D.angularFaceWeight f := by
  rw [D.angularFaceWeight_eq_triangle]
  exact DiskCovering.N15.Lower.Classification.SignedAngle.triangleWeight_pos_of_origin
    (f.positive_orientation D.prepared.general_position.no_three) H.positiveTriangle

theorem inner_angular_sum_pos (hρ : ρ < radiusMajorant) :
    0 < ∑ f ∈ D.innerFaces, D.angularFaceWeight f := by
  have hρthird := hρ.trans radiusMajorant_lt_one_third
  obtain ⟨f, ⟨H⟩, hinner⟩ :=
    DiskCovering.N15.Lower.Classification.AffineCarrier.origin_inner_face D.prepared.toPreparedCover hρthird
  have hf : f ∈ D.innerFaces := (D.mem_innerFaces f).mpr hinner
  apply (Finset.sum_pos_iff_of_nonneg (fun f _ => D.angularFaceWeight_nonneg f)).2
  exact ⟨f, hf, D.angularFaceWeight_pos_of_origin f H⟩

/-- An original supported boundary edge cannot contain the origin: if it
did, the same outside face would contain the origin and an actual boundary
owner, contradicting the proved face exclusion. -/
theorem reducedInnerEdge_avoids_origin (hρ : ρ < radiusMajorant)
    {e : Fin D.prepared.m × Fin D.prepared.m} (he : e ∈ D.reducedInnerEdges)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < length (blend s (D.prepared.center e.1) (D.prepared.center e.2)) := by
  classical
  let S := Classical.choice (D.reducedInnerEdge_support he)
  let C := D.prepared.toPreparedCover
  let X : Set Point := (↑(S.outside.val.image C.center) : Set Point)
  have hx : C.center e.1 ∈ convexHull ℝ X := by
    apply subset_convexHull ℝ X
    exact Finset.mem_image.mpr ⟨e.1, S.first_mem, rfl⟩
  have hy : C.center e.2 ∈ convexHull ℝ X := by
    apply subset_convexHull ℝ X
    exact Finset.mem_image.mpr ⟨e.2, S.second_mem, rfl⟩
  have hblend := (convex_convexHull ℝ X) hx hy hs0 (sub_nonneg.mpr hs1)
    (show s + (1-s) = 1 by ring)
  have hpoint : blend s (C.center e.1) (C.center e.2) ∈ convexHull ℝ X := by
    have he : s • C.center e.1 + (1-s) • C.center e.2 =
        blend s (C.center e.1) (C.center e.2) := by
      apply Prod.ext <;> simp [blend, smul_eq_mul]
    rw [← he]
    exact hblend
  have hne : blend s (C.center e.1) (C.center e.2) ≠ (0,0) := by
    intro hzero
    rw [hzero] at hpoint
    obtain ⟨H⟩ := DiskCovering.N15.Lower.Classification.AffineCarrier.combination_of_hull C S.outside (0,0) hpoint
    have hnot := origin_face_has_no_boundary_owner C
      (hρ.trans radiusMajorant_lt_one_third) S.outside H S.guard_mem
    apply hnot
    change D.cycle.owner S.guard ∈ unitBoundaryCells D.prepared.center
    exact (D.cycle.owner_range _).mpr ⟨S.guard, rfl⟩
  have hsq : 0 < sqNorm (blend s (C.center e.1) (C.center e.2)) := by
    simpa [sqDist, vsub, sqNorm] using sqDist_pos hne
  exact Real.sqrt_pos.mpr hsq

theorem exists_origin_winding_cycle (hρ : ρ < radiusMajorant) :
    ∃ c : SimpleCycle D.reducedInnerEdges,
      (∑ i : Fin c.length, DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex i))
        (D.prepared.center (c.vertex (finRotate c.length i)))) ≠ 0 ∧
      ∀ θ : ℝ, ∃ i : Fin c.length, ∃ s R : ℝ,
        0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧
        blend s (D.prepared.center (c.vertex i))
          (D.prepared.center (c.vertex (finRotate c.length i))) = polarPoint R θ := by
  have hsum := ne_of_gt (D.inner_angular_sum_pos hρ)
  obtain ⟨c, hc⟩ := D.nonzero_weight_cycle_of_face_sum
    (fun i j => DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center i) (D.prepared.center j))
    (fun i j => DiskCovering.N15.Lower.Classification.SignedAngle.weight_swap _ _) hsum
  refine ⟨c, hc, ?_⟩
  apply DiskCovering.N15.Lower.Classification.SignedAngle.nonzero_cycle_meets_every_ray
    (fun i => D.prepared.center (c.vertex i))
  · intro i s hs0 hs1
    exact D.reducedInnerEdge_avoids_origin hρ (c.edge_mem i) hs0 hs1
  · exact hc

end ActualBoundaryData
end
end DiskCovering.N15.Lower.Classification
