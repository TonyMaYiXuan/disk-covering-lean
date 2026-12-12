module

public import DiskCovering.N14.Lower.Classification.B11Ring
public import DiskCovering.N14.Lower.Classification.FanArc

@[expose] public section

/-! The complete virtual inner word on the original eleven-owner circle.
The two edge slots around an isolated ear carry the same bridge inner label.
Exactly the three actual BII guards change the word. -/
namespace DiskCovering.N14.Lower.Classification.B11MixedWord
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N14.Lower.Classification.SmallCore DiskCovering.N14.Lower.Classification.B11Faces
noncomputable section
variable {ρ : ℝ} {D : ActualBoundaryData ρ}
variable (K : TriangleCore D) (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)

def word (i : Fin D.boundaryCount) : Fin D.prepared.m := D.ringInner hρ hB i

include K in
theorem word_inner (i : Fin D.boundaryCount) :
    word hρ hB i∉D.prepared.toPreparedCover.boundaryOwners := D.ringInner_inner K hρ hB i

theorem guard_inner_options (j : Fin 3) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hxf : x∈(guardFace K j).val) :
    x=word hρ hB (D.previous (K.edge j).guard) ∨ x=word hρ hB (K.edge j).guard := by
  let i := (K.edge j).guard
  have hxi : x≠D.cycle.owner i := by
    intro he
    exact hx (he.symm ▸ D.cycle.owner_boundary i)
  obtain ⟨f,hfg,hxf',hif⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.other_face_of_inner
    D.prepared.toPreparedCover (guardFace K j) hxi hxf (K.edge j).guard_mem hx
  rcases D.mixed_face_options K hρ hB i f hx hxf' hif with ⟨k,hk⟩ | hk | hk
  · have hkj : k=j := guard_unique_at_owner K hρ i
      (hk ▸ hif) (K.edge j).guard_mem
    exact (hfg (by rw [hk,hkj])).elim
  · exact Or.inl (D.ringFace_inner_unique hρ hB (D.previous i) hx (hk ▸ hxf'))
  · exact Or.inr (D.ringFace_inner_unique hρ hB i hx (hk ▸ hxf'))

theorem guard_transition (j : Fin 3) :
    (word hρ hB (D.previous (K.edge j).guard)=K.label j ∧
      word hρ hB (K.edge j).guard=K.label (next j)) ∨
    (word hρ hB (D.previous (K.edge j).guard)=K.label (next j) ∧
      word hρ hB (K.edge j).guard=K.label j) := by
  have hx : K.label j∈(guardFace K j).val := by rw [guardFace_val]; simp
  have hy : K.label (next j)∈(guardFace K j).val := by rw [guardFace_val]; simp
  have hxo := guard_inner_options K hρ hB j (K.inner j) hx
  have hyo := guard_inner_options K hρ hB j (K.inner _) hy
  have hne : K.label j≠K.label (next j) := K.injective.ne (next_ne j).symm
  rcases hxo with hx | hx <;> rcases hyo with hy | hy
  · exact (hne (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx.symm,hy.symm⟩
  · exact Or.inr ⟨hy.symm,hx.symm⟩
  · exact (hne (hx.trans hy.symm)).elim

theorem guard_changes (j : Fin 3) :
    word hρ hB (D.previous (K.edge j).guard)≠word hρ hB (K.edge j).guard := by
  rcases guard_transition K hρ hB j with h | h
  · rw [h.1,h.2]
    exact K.injective.ne (next_ne j).symm
  · rw [h.1,h.2]
    exact K.injective.ne (next_ne j)

theorem change_has_guard (i : Fin D.boundaryCount)
    (hchange : word hρ hB (D.previous i)≠word hρ hB i) :
    ∃ j : Fin 3, (K.edge j).guard=i := by
  have hni : ¬D.IsEar i := by
    intro hi
    exact hchange (D.ringInner_at_ear hρ hB i hi)
  have hxinner := word_inner K hρ hB i
  have hxi : word hρ hB i≠D.cycle.owner i := by
    intro he
    exact hxinner (he.symm ▸ D.cycle.owner_boundary i)
  obtain ⟨f,hfi,hxf,hif⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.other_face_of_inner
    D.prepared.toPreparedCover (D.ringFace hρ hB i) hxi
    (D.ringInner_mem hρ hB i) (D.ringFace_left hρ hB i hni) hxinner
  rcases D.mixed_face_options K hρ hB i f hxinner hxf hif with ⟨j,hj⟩ | hj | hj
  · exact ⟨j,((guardFace_outer_members K j i).1 (hj ▸ hif)).symm⟩
  · have he := D.ringFace_inner_unique hρ hB (D.previous i) hxinner (hj ▸ hxf)
    exact (hchange he.symm).elim
  · exact (hfi hj).elim

theorem change_iff_guard (i : Fin D.boundaryCount) :
    word hρ hB (D.previous i)≠word hρ hB i ↔ ∃ j : Fin 3, (K.edge j).guard=i := by
  constructor
  · exact change_has_guard K hρ hB i
  · rintro ⟨j,rfl⟩
    exact guard_changes K hρ hB j

theorem constant_at_non_guard (i : Fin D.boundaryCount)
    (hi : ∀ j : Fin 3, (K.edge j).guard≠i) :
    word hρ hB (D.previous i)=word hρ hB i := by
  by_contra hn
  obtain ⟨j,hj⟩ := change_has_guard K hρ hB i hn
  exact hi j hj

include K in
theorem all_inner_neighbors (i : Fin D.boundaryCount) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hadj : VoronoiAdjacent D.prepared.center x (D.cycle.owner i)) :
    x=word hρ hB (D.previous i) ∨ x=word hρ hB i := by
  obtain ⟨f,_,_,hxf,hif,_,_⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.two_faces_of_no_boundary_pair
    D.prepared.toPreparedCover hadj
    (DiskCovering.N14.Lower.Geometry.ActualPairSupport.no_boundary_pair_of_inner D.prepared.toPreparedCover hx)
  rcases D.mixed_face_options K hρ hB i f hx hxf hif with ⟨j,hj⟩ | hj | hj
  · have hi' := (guardFace_outer_members K j i).1 (hj ▸ hif)
    simpa only [← hi'] using guard_inner_options K hρ hB j hx (hj ▸ hxf)
  · exact Or.inl (D.ringFace_inner_unique hρ hB (D.previous i) hx (hj ▸ hxf))
  · exact Or.inr (D.ringFace_inner_unique hρ hB i hx (hj ▸ hxf))

include K in
theorem word_right_pair (i : Fin D.boundaryCount) (hi : ¬D.IsEar i) :
    VoronoiAdjacent D.prepared.center (word hρ hB i) (D.cycle.owner i) := by
  have hne : word hρ hB i≠D.cycle.owner i := by
    intro he
    exact word_inner K hρ hB i (he.symm ▸ D.cycle.owner_boundary i)
  exact D.face_pair (D.ringFace hρ hB i) hne (D.ringInner_mem hρ hB i)
    (D.ringFace_left hρ hB i hi)

include K in
theorem word_left_pair (i : Fin D.boundaryCount) (hi : ¬D.IsEar i) :
    VoronoiAdjacent D.prepared.center (word hρ hB (D.previous i)) (D.cycle.owner i) := by
  have hne : word hρ hB (D.previous i)≠D.cycle.owner i := by
    intro he
    exact word_inner K hρ hB _ (he.symm ▸ D.cycle.owner_boundary i)
  have hright := D.ringFace_right hρ hB (D.previous i)
    (by simpa only [D.next_previous] using hi)
  rw [D.next_previous] at hright
  exact D.face_pair (D.ringFace hρ hB (D.previous i)) hne
    (D.ringInner_mem hρ hB _) hright

private theorem face_owner_anchor_close
    (f : D.prepared.toPreparedCover.Face) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners) (hxf : x∈f.val)
    (i : Fin D.boundaryCount) (hif : D.cycle.owner i∈f.val)
    (q : Point) (hq : VoronoiCell D.prepared.center (D.cycle.owner i) q) :
    length (vsub (D.prepared.center x) q)≤3*ρ := by
  have hne : x≠D.cycle.owner i := by
    intro he
    exact hx (he.symm ▸ D.cycle.owner_boundary i)
  have hpair := D.adjacent_site_distance (D.face_pair f hne hxf hif)
  have hrod : length (vsub q (D.prepared.center (D.cycle.owner i)))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 (cell_distance_le D.prepared.cover hq)
  have ht := length_vsub_triangle (D.prepared.center x)
    (D.prepared.center (D.cycle.owner i)) q
  rw [length_vsub_swap (D.prepared.center (D.cycle.owner i)) q] at ht
  linarith

include K in
/-- The original three successive anchors around any virtual word slot
are three rods from its actual inner label. At an ear the adjacent real
owner supplies the endpoint rod; the ear tip receives no invented BI edge. -/
theorem word_three_anchors (i : Fin D.boundaryCount) :
    length (vsub (D.prepared.center (word hρ hB i))
      (boundaryPoint (D.cycle.turns i.castSucc)))≤3*ρ ∧
    length (vsub (D.prepared.center (word hρ hB i))
      (boundaryPoint (D.cycle.turns (D.cycle.next i).castSucc)))≤3*ρ ∧
    length (vsub (D.prepared.center (word hρ hB i))
      (boundaryPoint (D.cycle.turns (D.cycle.next (D.cycle.next i)).castSucc)))≤3*ρ := by
  classical
  have near (j : Fin D.boundaryCount)
      (hj : D.cycle.owner j∈(D.ringFace hρ hB i).val) :
      length (vsub (D.prepared.center (word hρ hB i))
        (boundaryPoint (D.cycle.turns j.castSucc)))≤3*ρ ∧
      length (vsub (D.prepared.center (word hρ hB i))
        (boundaryPoint (D.cycle.turns (D.cycle.next j).castSucc)))≤3*ρ := by
    constructor
    · exact face_owner_anchor_close (D.ringFace hρ hB i)
        (word_inner K hρ hB i) (D.ringInner_mem hρ hB i) j hj _
        (D.cycle.arc_endpoints j).1
    · apply face_owner_anchor_close (D.ringFace hρ hB i)
        (word_inner K hρ hB i) (D.ringInner_mem hρ hB i) j hj
      have h := (D.cycle.switch_cells j).1
      rw [D.cycle.switch_eq_next_start] at h
      exact h
  by_cases hi : D.IsEar i
  · have hf : D.ringFace hρ hB i=D.bridgeFace hρ hB i hi := by
      simp only [DiskCovering.N14.Lower.Classification.ActualBoundaryData.ringFace,dite_eq_left hi]
    have hp := near (D.previous i) (by rw [hf]; exact (D.bridgeFace_spec hρ hB i hi).2.1)
    have hn := near (D.cycle.next i) (by rw [hf]; exact (D.bridgeFace_spec hρ hB i hi).2.2)
    rw [D.next_previous] at hp
    exact ⟨hp.2,hn.1,hn.2⟩
  by_cases hn : D.IsEar (D.cycle.next i)
  · have hf : D.ringFace hρ hB i=D.bridgeFace hρ hB (D.cycle.next i) hn := by
      simp only [DiskCovering.N14.Lower.Classification.ActualBoundaryData.ringFace,dite_eq_right hi,dite_eq_left hn]
    have hp := near i (by
      rw [hf]
      simpa only [D.previous_next] using (D.bridgeFace_spec hρ hB _ hn).2.1)
    have hq := near (D.cycle.next (D.cycle.next i))
      (by rw [hf]; exact (D.bridgeFace_spec hρ hB _ hn).2.2)
    exact ⟨hp.1,hp.2,hq.1⟩
  · have hp := near i (D.ringFace_left hρ hB i hi)
    have hq := near (D.cycle.next i) (D.ringFace_right hρ hB i hn)
    exact ⟨hp.1,hq.1,hq.2⟩

end
end DiskCovering.N14.Lower.Classification.B11MixedWord
