module

public import DiskCovering.N29.Lower.Classification.OriginalFourFaces
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence
public import DiskCovering.N29.Lower.Classification.ShellPatch

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.FiveLink
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

structure Ordered {n : ℕ} (F : FaceSet n) (z : Fin n) where
  label : Fin 5 ↪ Fin n
  adjacent : ∀ i,label i∈neighbors F z
  face : ∀ i,({z,label i,label (i+1)} : Finset (Fin n))∈F

/-- Five distinct original neighbor labels, in link order, with the five
actual triangles in between. One fixed perturbation provides all labels. -/
theorem ordered {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {z : Fin n} (no : z∉positiveOwners d)
    (deg : (neighbors D.labels.1 z).card=5) : Nonempty (Ordered D.labels.1 z) := by
  obtain ⟨_,_,_,e,C,ha,hr,hF,_⟩ := D.incidences.recurs 1 zero_lt_one
  have lift (i : Fin n) : VoronoiAdjacent e z i ↔ i∈neighbors D.labels.1 z := by
    rw [mem_neighbors,←hF,normalized_edges C ha.normalized hr]
    exact (pair_mem_voronoiEdges_iff _ z i).symm
  let eq : Neighbor e z ≃ ↥(neighbors D.labels.1 z) := {
    toFun := fun j => ⟨j.val,(lift j.val).mp j.property⟩
    invFun := fun j => ⟨j.val,(lift j.val).mpr j.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  obtain ⟨xs,nd,_,all,_,faces⟩ := exists_ordered_internal_link ha.normalized
    (show z∉unitBoundaryCells e by simpa only [ha.boundary_labels] using no)
  have top : xs.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun j => List.mem_toFinset.mpr (all j))
  have sz : xs.length=5 := by
    rw [←List.toFinset_card_of_nodup nd,top,Finset.card_univ,Fintype.card_congr eq,Fintype.card_coe,deg]
  let idx := finCongr sz.symm
  let l : Fin 5→Neighbor e z := fun i => xs.get (idx i)
  have inj : Function.Injective l := nd.injective_get.comp idx.injective
  let L : Fin 5 ↪ Fin n := ⟨fun j => (l j).val,Subtype.val_injective.comp inj⟩
  refine ⟨⟨L,fun i => (lift _).mp (l i).property,?_⟩⟩
  intro i
  let face : Finset (Fin n) := {z,L i,L (i+1)}
  have next : finRotate xs.length (idx i) = idx (i+1) := by
    have rot := (Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate sz.symm i).symm
    simpa only [(by decide : ∀ j : Fin 5, finRotate 5 j = j+1) i] using rot
  have slot : ((l i,l (i+1)))∈Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs :=
    (Geometry.FiniteComplex.FiniteCyclicList.cyclePairs_mem_iff xs (by omega) _ _).mpr ⟨idx i,rfl,congrArg xs.get next⟩
  have h : face∈(Finset.univ.filter (fun f : VoronoiFace e => z∈f.val)).image Subtype.val := by
    rw [faces]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,slot,rfl⟩)
  obtain ⟨f,_,fv⟩ := Finset.mem_image.mp h
  have original : face ∈ voronoiFaces e := fv ▸ f.property
  exact hF ▸ original

end
end DiskCovering.N29.Lower.Classification.FiveLink
