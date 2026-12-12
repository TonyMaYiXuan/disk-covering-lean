module

public import DiskCovering.N29.Lower.Classification.OriginalFourFaces
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.N29.Lower.Classification.ShellPatch

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.FourLink
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section

private theorem four_list {α : Type*} (l : List α) (h : l.length=4) :
    ∃ a b c d : α,l=[a,b,c,d] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => simp at h
        | cons d l =>
          cases l with
          | nil => exact ⟨a,b,c,d,rfl⟩
          | cons x xs => simp only [List.length_cons] at h; omega

structure Ordered {n : ℕ} (F : FaceSet n) (z : Fin n) where
  label : Fin 4 ↪ Fin n
  adjacent : ∀ i,label i∈neighbors F z
  face : ∀ i,({z,label i,label (i+1)} : Finset (Fin n))∈F

/-- Four distinct original neighbor labels, in link order, with the four
actual triangles in between. One fixed perturbation provides all labels. -/
theorem ordered {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {z : Fin n} (no : z∉positiveOwners d)
    (deg : (neighbors D.labels.1 z).card=4) : Nonempty (Ordered D.labels.1 z) := by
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
  have sz : xs.length=4 := by
    rw [←List.toFinset_card_of_nodup nd,top,Finset.card_univ,Fintype.card_congr eq,Fintype.card_coe,deg]
  obtain ⟨a,b,c,t,rfl⟩ := four_list xs sz
  let l : Fin 4 → Neighbor e z := [a,b,c,t].get
  have inj : Function.Injective l := nd.injective_get
  let L : Fin 4 ↪ Fin n := ⟨fun j => (l j).val,Subtype.val_injective.comp inj⟩
  refine ⟨⟨L,fun i => (lift _).mp (l i).property,?_⟩⟩
  intro i
  let face : Finset (Fin n) := {z,L i,L (i+1)}
  have slot : ((l i,l (i+1)))∈Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs [a,b,c,t] := by
    fin_cases i <;> simp [l,Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs,Geometry.FiniteComplex.FiniteLinkOrder.closingPair]
  have h : face∈(Finset.univ.filter (fun f : VoronoiFace e => z∈f.val)).image Subtype.val := by
    rw [faces]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,slot,rfl⟩)
  obtain ⟨f,_,fv⟩ := Finset.mem_image.mp h
  change face ∈ D.labels.1
  rw [← hF, ← fv]
  exact f.property

end
end DiskCovering.N29.Lower.Classification.FourLink
