module

public import DiskCovering.N29.Lower.B17.K10.CoreAddress
public import DiskCovering.N29.Lower.Classification.OriginalFourLink

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim normalized_edges positiveOwners)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem zipMap {α β : Type*} (f : α→β) (a b : List α) :
  (a.map f).zip (b.map f)=(a.zip b).map (fun p => (f p.1,f p.2)) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih => cases b with
    | nil => rfl
    | cons y b => exact congrArg (List.cons (f x,f y)) (ih b)

private theorem cycleMap {α β : Type*} (g : α→β) (xs : List α) :
  Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (xs.map g)=(Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun p => (g p.1,g p.2)) := by
  have last : Geometry.FiniteComplex.FiniteLinkOrder.closingPair (xs.map g)=(Geometry.FiniteComplex.FiniteLinkOrder.closingPair xs).map (fun p => (g p.1,g p.2)) := by
    simp only [Geometry.FiniteComplex.FiniteLinkOrder.closingPair,List.head?_map,List.getLast?_map]
    cases xs.head? <;> cases xs.getLast? <;> rfl
  have tail : (xs.map g).tail=xs.tail.map g := by cases xs <;> rfl
  rw [Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs,Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs,List.map_append,tail,zipMap,last]

def StarWalk (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∃ l : List (Fin n),l.Nodup ∧ l.toFinset=neighbors D.labels.1 x ∧ y∈l ∧
    (∀ i∈l,i≠y → i∈shell Q (positiveOwners d) D.labels.1) ∧
    D.labels.1.filter (fun f => x∈f)= ((Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs l).map
      (fun e => ({x,e.1,e.2}:Finset (Fin n)))).toFinset

/-- The far deep vertex occurs once in this original link. Traversing its
remaining vertices traverses the consecutive DSS fan, bounded by the two
real DDS seam faces. No assumed fan order or face labels enter. -/
theorem star_walk (A : Autonomous d mark r D.labels Q) (full : Q=Finset.univ \ positiveOwners d)
    {x y : Fin n} (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (adj : y∈neighbors D.labels.1 x) :
    StarWalk D Q x y := by
  let S := shell Q (positiveOwners d) D.labels.1
  have xm : x∈Q\S := pair.symm ▸ (by simp)
  have xq := (Finset.mem_sdiff.mp xm).1
  have no := Finset.disjoint_left.mp A.nonowners xq
  obtain ⟨_,_,_,e,C,ha,hr,hF,_⟩ := D.incidences.recurs 1 zero_lt_one
  have lift (i : Fin n) : VoronoiAdjacent e x i ↔ i∈neighbors D.labels.1 x := by
    rw [mem_neighbors,←hF,normalized_edges C ha.normalized hr]
    exact (pair_mem_voronoiEdges_iff _ x i).symm
  obtain ⟨xs,nd,_,all,_,faces⟩ := exists_ordered_internal_link ha.normalized
    (show x∉unitBoundaryCells e by simpa only [ha.boundary_labels] using no)
  let f : Neighbor e x → Fin n := Subtype.val
  let l := xs.map f
  have mem (i : Fin n) : i∈l ↔ i∈neighbors D.labels.1 x := by
    constructor
    · intro h
      obtain ⟨j,_,id⟩ := List.mem_map.mp h
      exact id ▸ (lift j.val).mp j.property
    · intro h
      let j : Neighbor e x := ⟨i,(lift i).mpr h⟩
      exact List.mem_map.mpr ⟨j,all j,rfl⟩
  refine ⟨l,nd.map Subtype.val_injective,?_,(mem y).mpr adj,?_,?_⟩
  · ext i;simpa only [List.mem_toFinset] using mem i
  · intro i m iy
    have nei := (mem i).mp m
    by_contra bad
    by_cases own : i∈positiveOwners d
    · exact (Finset.mem_sdiff.mp xm).2 (Finset.mem_filter.mpr ⟨xq,i,own,mem_neighbors.mp nei⟩)
    have iq : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩
    have tag : i∈({x,y}:Finset (Fin n)) := pair ▸ Finset.mem_sdiff.mpr ⟨iq,bad⟩
    rcases Finset.mem_insert.mp tag with rfl|tail
    · exact not_self _ _ nei
    · exact iy (Finset.mem_singleton.mp tail)
  · have kept : D.labels.1.filter (fun g => x∈g)=
        (Finset.univ.filter (fun g : VoronoiFace e => x∈g.val)).image Subtype.val := by
      ext g
      constructor
      · intro h
        obtain ⟨has,atx⟩ := Finset.mem_filter.mp h
        let face : VoronoiFace e := ⟨g,hF.symm ▸ has⟩
        exact Finset.mem_image.mpr ⟨face,Finset.mem_filter.mpr ⟨Finset.mem_univ _,atx⟩,rfl⟩
      · intro h
        obtain ⟨face,seen,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨hF ▸ face.property,(Finset.mem_filter.mp seen).2⟩
    simp only [kept,faces,show l=xs.map f by rfl,cycleMap,List.map_map]
    rfl

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
