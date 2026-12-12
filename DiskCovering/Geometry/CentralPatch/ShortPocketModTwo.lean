module

public import DiskCovering.Geometry.FiniteComplex.FinitePolygonArc
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling

@[expose] public section

/-!
A chord plus the forward rim arc has one original-face filling.
A two-step original owner ear supplies the one-face instance. The ordinary
signed turn is retained separately from the mod-two chain.
-/
namespace DiskCovering.Geometry.CentralPatch.ShortPocketModTwo
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses)

open FiniteComplex.FiniteCycleFilling DiskCovering.Geometry.UnitDiskVoronoi UnitDiskVoronoi.VoronoiCycleFilling
open Radial.UnitDiskVoronoi.RadialBoundaryCycle Radial.RadialNormalization
open FiniteComplex.FiniteBoundaryIntegral UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators

theorem interval_fill {K : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (C : FiniteComplex.FinitePolygonComplex.Data K F) {a b : Fin K} (hab : C.graph.Adj a b)
    (horder : a.val < b.val) :
    ∃! coeff : F → ZMod 2,
      (∑ f, coeff f • C.faceBoundary f) = C.intervalCycle a b hab :=
  C.existsUnique_filling _ (C.intervalCycle_closed hab horder)

/-- The exact rim coefficient of the filling at every original edge index. -/
theorem interval_fill_rim {K : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (C : FiniteComplex.FinitePolygonComplex.Data K F) {a b : Fin K} (hab : C.graph.Adj a b)
    (horder : a.val < b.val) (hchord : ({a,b} : Finset (Fin K)) ∉ C.rim)
    {coeff : F → ZMod 2}
    (hfill : (∑ f, coeff f • C.faceBoundary f) = C.intervalCycle a b hab)
    (v : Fin K) :
    (∑ f, coeff f • C.faceBoundary f) (C.boundaryEdge v) =
      if a.val ≤ v.val ∧ v.val < b.val then 1 else 0 := by
  rw [hfill, C.intervalCycle_boundary_value hab horder hchord]

/-- An actual short owner pocket has an original face on its interior side.
The unique mod-two filling of its three-edge chain is that very face. -/
theorem original_ear_fill {n : ℕ} {c : Fin n → Point} {r R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hR : R < 1/2)
    (hs : NormalizedCover c r) (hp : PrivateWitnesses c r) (hcount : 4 ≤ C.count)
    (i : Fin C.count)
    (chord : VoronoiAdjacent c (C.owner (C.next (C.next i))) (C.owner i)) :
    ∃ ear back : VoronoiFace c, ear ≠ back ∧
      ear.val = {C.owner i, C.owner (C.next i), C.owner (C.next (C.next i))} ∧
      (C.owner i, C.owner (C.next (C.next i))) ∈ directedEdges (positiveTriangle back) ∧
      (∃! coeff : VoronoiFace c → ZMod 2, (∑ f, coeff f • faceBoundary f) = faceBoundary ear) := by
  obtain ⟨ear, back, hne, hear, hback⟩ := UnitDiskVoronoi.OriginalOwnerEar.exists_faces C h hR hs hp hcount i chord
  exact ⟨ear, back, hne, hear, hback, existsUnique_actual_filling h _ (faceBoundary_closed h ear)⟩

theorem exterior_pocket_turn_zero {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (pocket : Finset (VoronoiFace c))
    (hfar : ∀ f ∈ pocket, ∀ i ∈ f.val, r < length (c i)) :
    (∑ e ∈ boundaryEdges pocket (fun f => directedEdges (positiveTriangle f)),
      Basic.SignedAngle.turn (c e.1) (c e.2)) = 0 :=
  UnitDiskVoronoi.VoronoiPatchWinding.boundary_turn_zero h pocket hfar

end DiskCovering.Geometry.CentralPatch.ShortPocketModTwo
