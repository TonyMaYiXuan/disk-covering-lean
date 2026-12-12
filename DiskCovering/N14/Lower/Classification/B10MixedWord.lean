module

public import DiskCovering.N14.Lower.Classification.B10Faces

@[expose] public section

/-! The real B10 local links collapse to two boundary faces and, at a
guard, one BII face. The second actual face across each BI pair forces the
unique mixed path. This proves the required circle word without assuming
that an abstract link is connected or that a proposed mesh is complete. -/
namespace DiskCovering.N14.Lower.Classification.B10MixedWord
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.B10Faces
noncomputable section

variable {ρ : ℝ} {D : ActualBoundaryData ρ}
variable (K : QuadrilateralCore D) (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)

def word (i : Fin D.boundaryCount) : Fin D.prepared.m := D.outerInner hρ i

theorem inner_member_outerFace (i : Fin D.boundaryCount) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hf : x∈(D.outerFace hρ i).val) : x=word hρ i := by
  rw [D.outerFace_val] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with he|he|he
  · exact (hx (he.symm ▸ D.cycle.owner_boundary _)).elim
  · exact (hx (he.symm ▸ D.cycle.owner_boundary _)).elim
  · exact he

include hB in
theorem outerFace_at_owner {i j : Fin D.boundaryCount}
    (h : D.cycle.owner i∈(D.outerFace hρ j).val) : j=i ∨ j=D.previous i := by
  rcases (D.outerFace_outer_members hρ hB j i).1 h with hi|hi
  · exact Or.inl hi.symm
  · exact Or.inr (by rw [hi,D.previous_next])

include hB in
theorem guard_inner_options (j : Fin 4) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hxf : x∈(guardFace K j).val) :
    x=word hρ (D.previous (K.edge j).guard) ∨ x=word hρ (K.edge j).guard := by
  let i := (K.edge j).guard
  have hxi : x≠D.cycle.owner i := by
    intro he
    exact hx (he.symm ▸ D.cycle.owner_boundary _)
  obtain ⟨f,hfg,hxf',hif⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.other_face_of_inner
    D.prepared.toPreparedCover (guardFace K j) hxi hxf (K.edge j).guard_mem hx
  rcases DiskCovering.N14.Lower.Classification.B10Faces.complete K hρ hB f with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨k,hk⟩
  · have hindex := outerFace_at_owner hρ hB (hk ▸ hif)
    have hw := inner_member_outerFace hρ k hx (hk ▸ hxf')
    rcases hindex with hki|hki
    · exact Or.inr (by simpa only [hki] using hw)
    · exact Or.inl (by simpa only [hki] using hw)
  · have hindex : k=j := SmallCore.QuadrilateralCore.guards_injective D K hρ hB
      ((guardFace_outer_members K k i).1 (hk ▸ hif)).symm
    exact (hfg (by rw [hk,hindex])).elim
  · exact (innerFace_inner K k _ (hk ▸ hif) (D.cycle.owner_boundary i)).elim

include hB in
/-- Each real guard changes the word across exactly its own core edge.
Both orientations are retained at this stage; no symmetry is imposed on
the actual cover. -/
theorem guard_transition (j : Fin 4) :
    (word hρ (D.previous (K.edge j).guard)=K.label j ∧
      word hρ (K.edge j).guard=K.label (DiskCovering.N14.Lower.Classification.B10Faces.next j)) ∨
    (word hρ (D.previous (K.edge j).guard)=K.label (DiskCovering.N14.Lower.Classification.B10Faces.next j) ∧
      word hρ (K.edge j).guard=K.label j) := by
  have hx : K.label j∈(guardFace K j).val := by rw [guardFace_val]; simp
  have hy : K.label (DiskCovering.N14.Lower.Classification.B10Faces.next j)∈(guardFace K j).val := by rw [guardFace_val]; simp
  have hxo := guard_inner_options K hρ hB j (K.inner j) hx
  have hyo := guard_inner_options K hρ hB j (K.inner _) hy
  have hne : K.label j≠K.label (DiskCovering.N14.Lower.Classification.B10Faces.next j) :=
    K.injective.ne (DiskCovering.N14.Lower.Classification.B10Faces.next_ne j).symm
  rcases hxo with hx|hx <;> rcases hyo with hy|hy
  · exact (hne (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx.symm,hy.symm⟩
  · exact Or.inr ⟨hy.symm,hx.symm⟩
  · exact (hne (hx.trans hy.symm)).elim

include hB in
theorem guard_changes (j : Fin 4) :
    word hρ (D.previous (K.edge j).guard)≠word hρ (K.edge j).guard := by
  rcases guard_transition K hρ hB j with h|h
  · rw [h.1,h.2]
    exact K.injective.ne (DiskCovering.N14.Lower.Classification.B10Faces.next_ne j).symm
  · rw [h.1,h.2]
    exact K.injective.ne (DiskCovering.N14.Lower.Classification.B10Faces.next_ne j)

include hB in
theorem change_has_guard (i : Fin D.boundaryCount)
    (hchange : word hρ (D.previous i)≠word hρ i) :
    ∃j : Fin 4,(K.edge j).guard=i := by
  have hxinner := D.outerInner_inner hρ hB i
  have hxi := (D.outerInner_spec hρ i).2.1
  obtain ⟨f,hfi,hxf,hif⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.other_face_of_inner
    D.prepared.toPreparedCover (D.outerFace hρ i) hxi
    (D.outerInner_spec hρ i).1 (D.outerFace_contains hρ i).1 hxinner
  rcases DiskCovering.N14.Lower.Classification.B10Faces.complete K hρ hB f with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨k,hk⟩
  · rcases outerFace_at_owner hρ hB (hk ▸ hif) with hki|hki
    · exact (hfi (by rw [hk,hki])).elim
    · have hw := inner_member_outerFace hρ k hxinner (hk ▸ hxf)
      have he : word hρ i=word hρ (D.previous i) := by simpa only [hki,word] using hw
      exact (hchange he.symm).elim
  · exact ⟨k,((guardFace_outer_members K k i).1 (hk ▸ hif)).symm⟩
  · exact (innerFace_inner K k _ (hk ▸ hif) (D.cycle.owner_boundary i)).elim

include hB in
theorem change_iff_guard (i : Fin D.boundaryCount) :
    word hρ (D.previous i)≠word hρ i ↔ ∃j : Fin 4,(K.edge j).guard=i := by
  constructor
  · exact change_has_guard K hρ hB i
  · rintro ⟨j,rfl⟩
    exact guard_changes K hρ hB j

include hB in
theorem constant_at_non_guard (i : Fin D.boundaryCount)
    (hi : ∀j : Fin 4,(K.edge j).guard≠i) :
    word hρ (D.previous i)=word hρ i := by
  by_contra hn
  obtain ⟨j,hj⟩ := change_has_guard K hρ hB i hn
  exact hi j hj

include K hB in
theorem all_inner_neighbors (i : Fin D.boundaryCount) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hedge : VoronoiAdjacent D.prepared.center x (D.cycle.owner i)) :
    x=word hρ (D.previous i) ∨ x=word hρ i := by
  obtain ⟨f,_,_,hxf,hif,_,_⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.two_faces_of_no_boundary_pair
    D.prepared.toPreparedCover hedge
    (DiskCovering.N14.Lower.Geometry.ActualPairSupport.no_boundary_pair_of_inner D.prepared.toPreparedCover hx)
  rcases DiskCovering.N14.Lower.Classification.B10Faces.complete K hρ hB f with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨k,hk⟩
  · have hw := inner_member_outerFace hρ k hx (hk ▸ hxf)
    rcases outerFace_at_owner hρ hB (hk ▸ hif) with hki|hki
    · exact Or.inr (by simpa only [hki] using hw)
    · exact Or.inl (by simpa only [hki] using hw)
  · have hi' := (guardFace_outer_members K k i).1 (hk ▸ hif)
    have h := guard_inner_options K hρ hB k hx (hk ▸ hxf)
    simpa only [← hi'] using h
  · exact (innerFace_inner K k _ (hk ▸ hif) (D.cycle.owner_boundary i)).elim

end
end DiskCovering.N14.Lower.Classification.B10MixedWord
