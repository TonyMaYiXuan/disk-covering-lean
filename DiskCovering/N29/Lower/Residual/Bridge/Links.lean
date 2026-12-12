module

public import DiskCovering.N29.Lower.Residual.Bridge.Leaf
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical
noncomputable section

abbrev OwnerSlot := Fin 17
def nextOwner (i : OwnerSlot) : OwnerSlot := i+1
def prevOwner (i : OwnerSlot) : OwnerSlot := i-1
private theorem next_prev17 : ∀ i : OwnerSlot,nextOwner (prevOwner i)=i := by decide

def linkFaces {n : ℕ} (x : Fin n) (xs : List (Fin n)) : FaceSet n :=
  ((xs.zip xs.tail).map (fun p => ({x,p.1,p.2}:Finset (Fin n)))).toFinset

private theorem zip_transport {α β γ : Type*} (v : α→β) (f : β→β→γ) (xs : List α) :
    (((xs.map v).zip (xs.map v).tail).map (fun p => f p.1 p.2))=
      (xs.zip xs.tail).map (fun p => f (v p.1) (v p.2)) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change _::_ = _::_
      exact congrArg (fun q => f (v a) (v b)::q) ih

/-- The full list at each original owner goes from the next to the
previous real owner; consecutive entries enumerate exactly its actual
incident triangles. This works through a limiting cocircular event. -/
theorem original_owner_link_at {I : Type*} {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (o : I→Fin n) (nextOwner prevOwner : I→I) (inverse : ∀ j,nextOwner (prevOwner j)=j)
    (rim : ∀ i,(o i,o (nextOwner i))∈D.labels.2) (i : I) :
    ∃ xs : List (Fin n), xs.Nodup ∧ 2≤xs.length ∧
      xs.head?=some (o (nextOwner i)) ∧ xs.getLast?=some (o (prevOwner i)) ∧
      (∀ j,j∈xs ↔ j∈neighbors D.labels.1 (o i)) ∧
      D.labels.1.filter (fun f => o i∈f)=linkFaces (o i) xs := by
  obtain ⟨_,_,_,e,C,h,small,hF,hR⟩ := D.incidences.recurs 1 zero_lt_one
  have which (j : I) : ∃ a,C.owner a=o j ∧ C.owner (C.next a)=o (nextOwner j) := by
    have H := rim j
    rw [←hR] at H
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp H
    exact ⟨a,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  obtain ⟨a,mid,right⟩ := which i
  obtain ⟨b,bx,bprev⟩ := which (prevOwner i)
  rw [inverse] at bprev
  have ba := Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.eq_prev_of_next C (C.owner_injective (bprev.trans mid.symm))
  have left : C.owner (Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C a)=o (prevOwner i) := ba ▸ bx
  obtain ⟨ys,nodup,len,hd,last,allY,_,face⟩ :=
    Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.exists_ordered_boundary_link C h.normalized small a
  let v := @Subtype.val (Fin n) (fun j => VoronoiAdjacent e (C.owner a) j)
  refine ⟨ys.map v,nodup.map Subtype.val_injective,by simpa using len,?_,?_,?_,?_⟩
  · rw [List.head?_map, hd]
    exact congrArg some right
  · rw [List.getLast?_map, last]
    exact congrArg some left
  · intro j
    rw [mem_neighbors,←hF,normalized_edges C h.normalized small,←mid,pair_mem_voronoiEdges_iff]
    constructor
    · intro H
      obtain ⟨z,_,eq⟩ := List.mem_map.mp H
      exact eq ▸ z.property
    · intro adjacent
      exact List.mem_map.mpr ⟨⟨j,adjacent⟩,allY _,rfl⟩
  · have orig : (Finset.univ.filter (fun f : VoronoiFace e => C.owner a∈f.val)).image Subtype.val=
        D.labels.1.filter (fun f => o i∈f) := by
      rw [←hF,←mid]
      ext f
      constructor
      · intro H
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp H
        exact Finset.mem_filter.mpr ⟨g.property,(Finset.mem_filter.mp hg).2⟩
      · intro H
        obtain ⟨hf,hm⟩ := Finset.mem_filter.mp H
        exact Finset.mem_image.mpr ⟨⟨f,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩
    unfold linkFaces
    rw [←orig, face, ←mid]
    rw [zip_transport v (fun x y => ({C.owner a, x, y} : Finset (Fin n))) ys]

theorem original_owner_link {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (o : OwnerSlot→Fin n)
    (rim : ∀ i,(o i,o (nextOwner i))∈D.labels.2) (i : OwnerSlot) :
    ∃ xs : List (Fin n), xs.Nodup ∧ 2≤xs.length ∧
      xs.head?=some (o (nextOwner i)) ∧ xs.getLast?=some (o (prevOwner i)) ∧
      (∀ j,j∈xs ↔ j∈neighbors D.labels.1 (o i)) ∧
      D.labels.1.filter (fun f => o i∈f)=linkFaces (o i) xs := original_owner_link_at D o nextOwner prevOwner next_prev17 rim i

/-- At an actual owner without internal owner-owner chords, every label
other than the two ends of its complete link is a nonowner. -/
theorem only_outer_neighbors {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (o : OwnerSlot→Fin n) (oi : Function.Injective o)
    (actual : Finset.univ.image o=positiveOwners d)
    (rim : D.labels.2=Finset.univ.image (fun j => (o j,o (nextOwner j))))
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2)
    (i : OwnerSlot) {u : Fin n} (adj : u∈neighbors D.labels.1 (o i))
    (uo : u∈positiveOwners d) :
    u=o (nextOwner i) ∨ u=o (prevOwner i) := by
  have here : o i∈positiveOwners d := actual ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have isR := noChord {o i,u} (mem_neighbors.mp adj) (by simp [Finset.insert_subset_iff,here,uo])
  rw [rim,rimEdges,Finset.image_image] at isR
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp isR
  change ({o j,o (nextOwner j)}:Finset (Fin n))={o i,u} at he
  have first : o i∈({o j,o (nextOwner j)}:Finset (Fin n)) := he.symm ▸ (by simp : o i∈({o i,u}:Finset (Fin n)))
  have second : u∈({o j,o (nextOwner j)}:Finset (Fin n)) := he.symm ▸ (by simp : u∈({o i,u}:Finset (Fin n)))
  have ne : u≠o i := fun eq => not_self _ _ (eq ▸ adj)
  rcases Finset.mem_insert.mp first with same | last
  · have eq := oi same
    subst j
    exact Or.inl (Finset.mem_singleton.mp ((Finset.mem_insert.mp second).resolve_left ne))
  · have eq := oi (Finset.mem_singleton.mp last)
    have jprev : j=prevOwner i := by
      rw [eq]
      exact (by decide : ∀ k : OwnerSlot,k=prevOwner (nextOwner k)) j
    rcases Finset.mem_insert.mp second with a | b
    · exact Or.inr (a.trans (congrArg o jprev))
    · exact (ne ((Finset.mem_singleton.mp b).trans (congrArg o eq.symm))).elim

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
