module

public import DiskCovering.N28.Lower.Minimality.OwnerBudget16
public import DiskCovering.N28.Lower.Minimality.OwnerPrice16

@[expose] public section

/-! Sixteen original perimeter charges leave less than 0.730 for the
faces of the original interior, even in the presence of an owner ear. -/
namespace DiskCovering.N28.Lower.Minimality.DeepBudget16
open Root (upperRadius)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.N28.Lower.Minimality.FiveStarSettlement (edgeSquare scaled_square)
open scoped Classical BigOperators

noncomputable section

variable {d : Fin 27 → Point}

private theorem supports (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius) (i : Fin C.count) :
    (961601/100000:ℝ)*DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta C i ≤
      1257/1000+DiskCovering.N28.Lower.Minimality.OwnerBudget16.base C i-(13562/100000)*edgeSquare d (C.owner i) (C.owner (C.next i)) := by
  simpa only [DiskCovering.N28.Lower.Minimality.OwnerBudget16.base,scaled_square] using DiskCovering.N28.Lower.Minimality.OwnerPrice16.price C hn i

theorem unpaid_loss (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16) (faces : Finset (VoronoiFace d))
    (free : ∀ f∈faces, Disjoint (directedEdges (positiveTriangle f)) (outerEdges C)) :
    (∑ f∈faces, DiskCovering.N28.Lower.Minimality.OwnerBudget16.loss f) < (73/100 : ℝ) :=
  DiskCovering.N28.Lower.Minimality.OwnerBudget16.loss_of_unpaid_of_support C hn h16 faces free (supports C hn)

/-- All original deep sites have degree at most seven. -/
theorem degree_le_seven (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16) {z : Fin 27} (hz : z∈Geometry.CentralPatch.CentralBarrier.deepSites d) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card ≤ 7 := by
  obtain ⟨hi,hs⟩ := Finset.mem_sdiff.mp hz
  refine DiskCovering.N28.Lower.Minimality.OwnerBudget16.degree_le_seven_of_support C hn h16
    (Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi) ?_ (supports C hn)
  intro i ha
  exact hs (Finset.mem_filter.mpr ⟨hi,C.owner i,C.owner_boundary i,ha⟩)

end
end DiskCovering.N28.Lower.Minimality.DeepBudget16
