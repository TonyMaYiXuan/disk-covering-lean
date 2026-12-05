module

public import DiskCovering.Geometry.Circle.EmptyQuadrilateral
public import DiskCovering.N27.Lower.Classification.ReplacementBudget

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi EmptyTriangle EmptyEdgeScreen
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- Interior labels of the actual quadrilateral triangulated along i-k.
General position later identifies this with all sites in its topological
interior: no other actual site lies on its diagonal or any boundary edge. -/
def quadrilateralInterior (i j k l : Fin C.siteCount) : Finset (Fin C.siteCount) :=
  Finset.univ.filter fun z => C.centers z∈EmptyQuadrilateral.strictRegion
    (C.centers i) (C.centers j) (C.centers k) (C.centers l)

theorem mem_quadrilateralInterior {i j k l z : Fin C.siteCount} :
    z ∈ C.quadrilateralInterior i j k l ↔
      C.centers z ∈ EmptyQuadrilateral.strictRegion
        (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
  simp only [quadrilateralInterior,Finset.mem_filter,Finset.mem_univ,true_and]

/-- A genuine four-cycle can contain at most one actual interior center.
The only geometric choice is an internal diagonal, expressed by the two
positive oriented triangle areas. All four edges and all deleted labels
belong to the SAME minimum-cardinality covering. -/
theorem quadrilateral_interior_card_le_one {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l)) :
    (C.quadrilateralInterior i j k l).card≤1 := by
  classical
  obtain ⟨Wab⟩ := strictPair_of_adjacent C.prepared.normalizedCover hij
  obtain ⟨Wbc⟩ := strictPair_of_adjacent C.prepared.normalizedCover hjk
  obtain ⟨Wcd⟩ := strictPair_of_adjacent C.prepared.normalizedCover hkl
  obtain ⟨Wda⟩ := strictPair_of_adjacent C.prepared.normalizedCover hli
  let region := EmptyQuadrilateral.region (C.centers i) (C.centers j)
    (C.centers k) (C.centers l)
  let midpoint := blend (1/2) (C.centers i) (C.centers k)
  have hretained : i∉C.quadrilateralInterior i j k l ∧
      j∉C.quadrilateralInterior i j k l ∧
      k∉C.quadrilateralInterior i j k l ∧
      l∉C.quadrilateralInterior i j k l := by
    have hne (z : Fin C.siteCount) (hz : z∈C.quadrilateralInterior i j k l) :=
      EmptyQuadrilateral.strict_ne_vertices habc hacd (C.mem_quadrilateralInterior.mp hz)
    exact ⟨fun hi => (hne i hi).1 rfl,
      fun hj => (hne j hj).2.1 rfl,
      fun hk => (hne k hk).2.2.1 rfl,
      fun hl => (hne l hl).2.2.2 rfl⟩
  apply C.deleted_card_le_one_of_region (C.quadrilateralInterior i j k l) region midpoint
  · intro z hz p hp hout
    have hz' := C.mem_quadrilateralInterior.mp hz
    rcases EmptyQuadrilateral.screen habc hacd hz' Wab Wbc Wcd Wda hp.2 hout with
      hi | hj | hk | hl
    · exact ⟨i,hretained.1,hi⟩
    · exact ⟨j,hretained.2.1,hj⟩
    · exact ⟨k,hretained.2.2.1,hk⟩
    · exact ⟨l,hretained.2.2.2,hl⟩
  · intro p hp _
    rcases EmptyQuadrilateral.fill
      (EmptyQuadrilateral.pair_length_le Wab.toPairWitness)
      (EmptyQuadrilateral.pair_length_le Wbc.toPairWitness)
      (EmptyQuadrilateral.pair_length_le Wcd.toPairWitness)
      (EmptyQuadrilateral.pair_length_le Wda.toPairWitness) hp with
      hi | hj | hk | hl | hm
    · exact Or.inl ⟨i,hretained.1,hi⟩
    · exact Or.inl ⟨j,hretained.2.1,hj⟩
    · exact Or.inl ⟨k,hretained.2.2.1,hk⟩
    · exact Or.inl ⟨l,hretained.2.2.2,hl⟩
    · exact Or.inr hm

/-- Directly consumable prohibition of two different interior labels. -/
theorem quadrilateral_two_interior_excluded {i j k l z w : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hz : C.centers z∈EmptyQuadrilateral.strictRegion
      (C.centers i) (C.centers j) (C.centers k) (C.centers l))
    (hw : C.centers w∈EmptyQuadrilateral.strictRegion
      (C.centers i) (C.centers j) (C.centers k) (C.centers l))
    (hzw : z≠w) : False := by
  classical
  have hcard := C.quadrilateral_interior_card_le_one hij hjk hkl hli habc hacd
  have hz' : z∈C.quadrilateralInterior i j k l := C.mem_quadrilateralInterior.mpr hz
  have hw' : w∈C.quadrilateralInterior i j k l := C.mem_quadrilateralInterior.mpr hw
  have hsub : ({z,w} : Finset (Fin C.siteCount))⊆C.quadrilateralInterior i j k l := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hh := Finset.card_le_card hsub
  have htwo : ({z,w} : Finset (Fin C.siteCount)).card=2 := by simp [hzw]
  omega

end
end DiskCovering.N27.Classification.ActualCompetitor
