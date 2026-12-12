module

public import DiskCovering.N14.Lower.Classification.OuterRing
public import DiskCovering.N14.Lower.Classification.SmallCore
public import DiskCovering.N14.Lower.Classification.FaceCount

@[expose] public section

/-! The whole actual B10 face set consists of ten boundary BBI faces, four
different guarded BII faces and the two actual III faces. Completeness uses
the proved real incidence/Euler count, not a supplied graph census. -/
namespace DiskCovering.N14.Lower.Classification.B10Faces
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore
noncomputable section

variable {ρ : ℝ} {D : ActualBoundaryData ρ}
variable (K : QuadrilateralCore D)

def next (i : Fin 4) : Fin 4 := DiskCovering.N14.Lower.Classification.SmallCore.next (by decide) i

theorem next_ne (i : Fin 4) : next i≠i := by
  fin_cases i <;> decide

def innerFace (i : Fin 2) : D.prepared.toPreparedCover.Face :=
  if i.val=0 then Classical.choose K.first_face else Classical.choose K.second_face

theorem innerFace_zero : (innerFace K 0).val={K.label 0,K.label 1,K.label 2} := by
  simp only [innerFace,Fin.val_zero]
  exact Classical.choose_spec K.first_face

theorem innerFace_one : (innerFace K 1).val={K.label 0,K.label 2,K.label 3} := by
  simp only [innerFace,show (1 : Fin 2).val≠0 by decide,ite_false]
  exact Classical.choose_spec K.second_face

theorem innerFace_inner (i : Fin 2) : D.IsInnerFace (innerFace K i) := by
  apply (K.complete _).2
  fin_cases i
  · exact Or.inl (innerFace_zero K)
  · exact Or.inr (innerFace_one K)

theorem innerFace_injective : Function.Injective (innerFace K) := by
  have hne : innerFace K 0≠innerFace K 1 := by
    intro h
    have hm : K.label 1∈(innerFace K 0).val := by rw [innerFace_zero]; simp
    rw [h,innerFace_one] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hm|hm|hm <;>
      have hh := K.injective hm <;> norm_num [Fin.ext_iff] at hh
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne hij).elim
  · exact (hne hij.symm).elim
  · rfl

def guardFace (i : Fin 4) : D.prepared.toPreparedCover.Face := (K.edge i).face

theorem guardFace_val (i : Fin 4) :
    (guardFace K i).val={K.label i,K.label (next i),D.cycle.owner (K.edge i).guard} := by
  have hi : K.label i∈(guardFace K i).val := by
    simpa only [guardFace,← K.edge_left i] using (K.edge i).left_mem
  have hj : K.label (next i)∈(guardFace K i).val := by
    simpa only [guardFace,next,← K.edge_right i] using (K.edge i).right_mem
  have hgi : K.label i≠D.cycle.owner (K.edge i).guard := by
    intro he
    exact K.inner i (he.symm ▸ D.cycle.owner_boundary _)
  have hgj : K.label (next i)≠D.cycle.owner (K.edge i).guard := by
    intro he
    exact K.inner (next i) (he.symm ▸ D.cycle.owner_boundary _)
  exact (guardFace K i).eq_three_members (K.injective.ne (next_ne i).symm)
    hgi hgj hi hj (K.edge i).guard_mem

theorem guardFace_outer_members (i : Fin 4) (j : Fin D.boundaryCount) :
    D.cycle.owner j∈(guardFace K i).val ↔ j=(K.edge i).guard := by
  rw [guardFace_val]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact (K.inner i (h ▸ D.cycle.owner_boundary j)).elim
    · exact (K.inner (next i) (h ▸ D.cycle.owner_boundary j)).elim
    · exact D.cycle.owner_injective h
  · intro h
    exact Or.inr (Or.inr (congrArg D.cycle.owner h))

theorem guardFace_not_inner (i : Fin 4) : ¬D.IsInnerFace (guardFace K i) := by
  intro hi
  exact hi _ (K.edge i).guard_mem (D.cycle.owner_boundary _)

theorem guardFace_injective (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10) :
    Function.Injective (guardFace K) := by
  intro i j hij
  apply SmallCore.QuadrilateralCore.guards_injective D K hρ hB
  apply (guardFace_outer_members K j (K.edge i).guard).1
  rw [← hij]
  exact (K.edge i).guard_mem

theorem guardFace_ne_outerFace (hρ : ρ<radiusMajorant)
    (i : Fin 4) (j : Fin D.boundaryCount) : guardFace K i≠D.outerFace hρ j := by
  intro he
  have hleft := (D.outerFace_contains hρ j).1
  have hright := (D.outerFace_contains hρ j).2
  rw [← he] at hleft hright
  have hl := (guardFace_outer_members K i j).1 hleft
  have hr := (guardFace_outer_members K i (D.cycle.next j)).1 hright
  have hne := D.cycle.neighbor_labels_ne
    (by change 1<D.boundaryCount; have := D.ten_le_boundaryCount hρ; omega) j
  exact hne (congrArg D.cycle.owner (hl.trans hr.symm))

abbrev Index := Fin D.boundaryCount ⊕ (Fin 4 ⊕ Fin 2)

def face (hρ : ρ<radiusMajorant) : Index (D := D)→D.prepared.toPreparedCover.Face
  | .inl i => D.outerFace hρ i
  | .inr (.inl i) => guardFace K i
  | .inr (.inr i) => innerFace K i

theorem face_injective (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10) :
    Function.Injective (face K hρ) := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (D.outerFace_injective hρ hB hij)
      | inr j =>
          cases j with
          | inl j => exact (guardFace_ne_outerFace K hρ j i hij.symm).elim
          | inr j =>
              exact (D.outerFace_not_inner hρ i (by
                rw [show D.outerFace hρ i=innerFace K j from hij]
                exact innerFace_inner K j)).elim
  | inr i =>
      cases i with
      | inl i =>
          cases j with
          | inl j => exact (guardFace_ne_outerFace K hρ i j hij).elim
          | inr j =>
              cases j with
              | inl j => exact congrArg (Sum.inr∘Sum.inl) (guardFace_injective K hρ hB hij)
              | inr j =>
                  exact (guardFace_not_inner K i (by
                    rw [show guardFace K i=innerFace K j from hij]
                    exact innerFace_inner K j)).elim
      | inr i =>
          cases j with
          | inl j =>
              exact (D.outerFace_not_inner hρ j (by
                rw [show D.outerFace hρ j=innerFace K i from hij.symm]
                exact innerFace_inner K i)).elim
          | inr j =>
              cases j with
              | inl j => exact (guardFace_not_inner K j (by
                  rw [show guardFace K j=innerFace K i from hij.symm]
                  exact innerFace_inner K i)).elim
              | inr j => exact congrArg (Sum.inr∘Sum.inr) (innerFace_injective K hij)

theorem face_surjective (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10) :
    Function.Surjective (face K hρ) := by
  classical
  have hcard : Fintype.card D.prepared.toPreparedCover.Face=16 := by
    change Fintype.card {s // s∈voronoiFaces D.prepared.center}=16
    rw [Fintype.card_coe]
    exact D.face_card_ten hρ hB (SmallCore.QuadrilateralCore.fourteen D K hB)
  have hind : Fintype.card (Index (D := D))=16 := by
    simp only [Index,Fintype.card_sum,Fintype.card_fin]
    omega
  let S : Finset D.prepared.toPreparedCover.Face := Finset.univ.image (face K hρ)
  have hS : S.card=16 := by
    rw [Finset.card_image_of_injective _ (face_injective K hρ hB),Finset.card_univ,hind]
  have hSU : S=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by
    simp only [Finset.card_univ,hcard,hS,le_refl])
  intro f
  have hf : f∈S := by rw [hSU]; exact Finset.mem_univ _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hf
  exact ⟨i,hi⟩

/-- This is the exhaustive actual face partition used by the local mixed
path argument. A hidden BII face or a disconnected mixed component has no
room in the complete sixteen-face set. -/
theorem complete (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    (f : D.prepared.toPreparedCover.Face) :
    (∃ i,f=D.outerFace hρ i) ∨ (∃ i,f=guardFace K i) ∨ (∃ i,f=innerFace K i) := by
  obtain ⟨i,hi⟩ := face_surjective K hρ hB f
  cases i with
  | inl i => exact Or.inl ⟨i,hi.symm⟩
  | inr i =>
      cases i with
      | inl i => exact Or.inr (Or.inl ⟨i,hi.symm⟩)
      | inr i => exact Or.inr (Or.inr ⟨i,hi.symm⟩)

include K in
theorem bii_unique_at_owner (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    (i : Fin D.boundaryCount) (f g : D.prepared.toPreparedCover.Face)
    (hfi : D.cycle.owner i∈f.val) (hgi : D.cycle.owner i∈g.val)
    (hf : ∀j,f≠D.outerFace hρ j) (hg : ∀j,g≠D.outerFace hρ j) : f=g := by
  rcases complete K hρ hB f with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact (hf j hj).elim
  · rcases complete K hρ hB g with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨k,hk⟩
    · exact (hg k hk).elim
    · have hfg : j=k := SmallCore.QuadrilateralCore.guards_injective D K hρ hB (by
        have h1 := (guardFace_outer_members K j i).1 (hj ▸ hfi)
        have h2 := (guardFace_outer_members K k i).1 (hk ▸ hgi)
        exact h1.symm.trans h2)
      rw [hj,hk,hfg]
    · exact (innerFace_inner K k _ (hk ▸ hgi) (D.cycle.owner_boundary i)).elim
  · exact (innerFace_inner K j _ (hj ▸ hfi) (D.cycle.owner_boundary i)).elim

end
end DiskCovering.N14.Lower.Classification.B10Faces
