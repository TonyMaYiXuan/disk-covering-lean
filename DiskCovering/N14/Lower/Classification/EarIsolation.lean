module

public import DiskCovering.N14.Lower.Classification.B11Faces

@[expose] public section

/-! A real B11 ear tip has no BI neighbor and belongs to just its BBB
face.  The proof uses the complete three-BII family and the unique face
of each original boundary edge.  No general vertex-link theorem is assumed. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.N14.Lower.Classification.SmallCore
noncomputable section

namespace ActualBoundaryData
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def IsEar (i : Fin D.boundaryCount) : Prop :=
  VoronoiAdjacent D.prepared.center (D.cycle.owner (D.previous i))
    (D.cycle.owner (D.cycle.next i))

def earFace (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) : D.prepared.toPreparedCover.Face :=
  Classical.choose (D.ear_of_next_next hρ hB (D.previous i)
    (by simpa only [IsEar,D.next_previous] using hi))

theorem earFace_val (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    (D.earFace hρ hB i hi).val={D.cycle.owner (D.previous i),D.cycle.owner i,
      D.cycle.owner (D.cycle.next i)} := by
  simpa only [earFace,D.next_previous] using Classical.choose_spec
    (D.ear_of_next_next hρ hB (D.previous i)
      (by simpa only [IsEar,D.next_previous] using hi))

theorem earFace_all_outer (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i)
    {x : Fin D.prepared.m} (hx : x∈(D.earFace hρ hB i hi).val) :
    x∈D.prepared.toPreparedCover.boundaryOwners := by
  rw [D.earFace_val] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> exact D.cycle.owner_boundary _

theorem earFace_outer_left (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    D.earFace hρ hB i hi=D.outerFace hρ (D.previous i) := by
  apply D.outerFace_unique hρ
  rw [D.earFace_val,D.next_previous]
  simp

theorem earFace_outer_right (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    D.earFace hρ hB i hi=D.outerFace hρ i := by
  apply D.outerFace_unique hρ
  rw [D.earFace_val]
  simp

private theorem previous_ne_three (hB : D.boundaryCount=11) (i : Fin D.boundaryCount) :
    D.previous i ≠ i ∧ D.previous i ≠ D.cycle.next i ∧
      D.previous i ≠ D.cycle.next (D.cycle.next i) := by
  have hp := (D.previous i).isLt
  have hi := i.isLt
  have hn := congrArg Fin.val (D.next_previous i)
  simp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at hn
  change ((D.previous i).val+1)%D.boundaryCount=i.val at hn
  simp only [hB] at hp hi hn
  have ha : (D.previous i).val ≠ i.val ∧
      (D.previous i).val ≠ (i.val+1)%11 ∧
      (D.previous i).val ≠ (((i.val+1)%11)+1)%11 := by omega
  refine ⟨fun h => ha.1 (congrArg Fin.val h),?_,?_⟩
  · intro h
    have hv := congrArg Fin.val h
    simp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at hv
    simp only [hB] at hv
    exact ha.2.1 hv
  · intro h
    have hv := congrArg Fin.val h
    simp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at hv
    simp only [hB] at hv
    exact ha.2.2 hv

/-- Adjacent ear tips would give two different faces on the same original
one-face boundary edge. -/
theorem adjacent_ears_impossible (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) : ¬D.IsEar (D.cycle.next i) := by
  intro hj
  have he : D.earFace hρ hB i hi=D.earFace hρ hB (D.cycle.next i) hj := by
    rw [D.earFace_outer_right,D.earFace_outer_left,D.previous_next]
  have hm : D.cycle.owner (D.previous i)∈(D.earFace hρ hB i hi).val := by
    rw [D.earFace_val]
    simp
  rw [he,D.earFace_val,D.previous_next] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have hn := D.previous_ne_three hB i
  rcases hm with h | h | h
  · exact hn.1 (D.cycle.owner_injective h)
  · exact hn.2.1 (D.cycle.owner_injective h)
  · exact hn.2.2 (D.cycle.owner_injective h)

theorem outer_pair_four_options (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) {i j : Fin D.boundaryCount}
    (hadj : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j)) :
    j=D.cycle.next i ∨ j=D.cycle.next (D.cycle.next i) ∨
      i=D.cycle.next (D.cycle.next j) ∨ i=D.cycle.next j := by
  have hone {a b : Fin D.boundaryCount} (h : D.forwardDistance a b=1) :
      b=D.cycle.next a := by
    have hindex := D.cyclicIndex_forwardDistance a b
    rw [h] at hindex
    simpa only [D.cyclicIndex_next,D.cyclicIndex_zero] using hindex.symm
  have htwo {a b : Fin D.boundaryCount} (h : D.forwardDistance a b=2) :
      b=D.cycle.next (D.cycle.next a) := by
    have hindex := D.cyclicIndex_forwardDistance a b
    rw [h] at hindex
    simpa only [D.cyclicIndex_next,D.cyclicIndex_zero] using hindex.symm
  have hne : i ≠ j := fun h => hadj.1 (congrArg D.cycle.owner h)
  have hreverse := D.forwardDistance_reverse hne
  rcases D.boundary_pair_span_eleven hρ hB hadj with h | h | h | h
  · exact Or.inl (hone h)
  · exact Or.inr (Or.inl (htwo h))
  · exact Or.inr (Or.inr (Or.inl (htwo (by omega))))
  · exact Or.inr (Or.inr (Or.inr (hone (by omega))))

theorem ear_outer_neighbors (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) {j : Fin D.boundaryCount}
    (hadj : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j)) :
    j=D.previous i ∨ j=D.cycle.next i := by
  rcases D.outer_pair_four_options hρ hB hadj with h | h | h | h
  · exact Or.inr h
  · have hj : D.IsEar (D.cycle.next i) := by
      simpa only [IsEar,D.previous_next,h] using hadj
    exact (D.adjacent_ears_impossible hρ hB i hi hj).elim
  · have hj : D.IsEar (D.cycle.next j) := by
      obtain ⟨p,hpi,hpj⟩ := hadj.2
      have hji : VoronoiAdjacent D.prepared.center (D.cycle.owner j) (D.cycle.owner i) :=
        ⟨hadj.1.symm,p,hpj,hpi⟩
      simpa only [IsEar,D.previous_next,h] using hji
    exact (D.adjacent_ears_impossible hρ hB (D.cycle.next j) hj
      (by simpa only [← h] using hi)).elim
  · exact Or.inl (by rw [h,D.previous_next])

private theorem ear_face_with_inner_is_guard (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i)
    (f : D.prepared.toPreparedCover.Face) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hxf : x∈f.val) (hif : D.cycle.owner i∈f.val) :
    ∃ j : Fin 3, f=DiskCovering.N14.Lower.Classification.B11Faces.guardFace K j := by
  rcases DiskCovering.N14.Lower.Classification.B11Faces.owner_inner_face_cases K hρ hB i f hx hxf hif with h | ⟨j,hji,hval⟩
  · exact h
  have hownerj : D.cycle.owner j∈f.val := by rw [hval]; simp
  have hpair := D.face_pair f (D.cycle.owner_injective.ne hji.symm) hif hownerj
  have he : f=D.earFace hρ hB i hi := by
    rcases D.ear_outer_neighbors hρ hB i hi hpair with hj | hj
    · rw [D.earFace_outer_left]
      apply D.outerFace_unique hρ
      simpa only [hj,D.next_previous] using And.intro hownerj hif
    · rw [D.earFace_outer_right]
      apply D.outerFace_unique hρ
      simpa only [← hj] using And.intro hif hownerj
  exact (hx (D.earFace_all_outer hρ hB i hi (he ▸ hxf))).elim

/-- An ear tip has no actual edge to any inner center. Both incident
faces of a hypothetical BI pair would have to be the same unique BII. -/
theorem ear_no_inner_neighbor (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i)
    {x : Fin D.prepared.m} (hx : x∉D.prepared.toPreparedCover.boundaryOwners) :
    ¬VoronoiAdjacent D.prepared.center x (D.cycle.owner i) := by
  intro hadj
  obtain ⟨f,g,hfg,hxf,hif,hxg,hig⟩ :=
    DiskCovering.N14.Lower.Geometry.ActualPairSupport.two_faces_of_no_boundary_pair D.prepared.toPreparedCover hadj
      (DiskCovering.N14.Lower.Geometry.ActualPairSupport.no_boundary_pair_of_inner D.prepared.toPreparedCover hx)
  obtain ⟨a,ha⟩ := D.ear_face_with_inner_is_guard K hρ hB i hi f hx hxf hif
  obtain ⟨b,hb⟩ := D.ear_face_with_inner_is_guard K hρ hB i hi g hx hxg hig
  have hab : a=b := DiskCovering.N14.Lower.Classification.B11Faces.guard_unique_at_owner K hρ i (ha ▸ hif) (hb ▸ hig)
  exact hfg (by rw [ha,hb,hab])

theorem ear_not_guard (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) (j : Fin 3) :
    (K.edge j).guard ≠ i := by
  intro he
  have hxf : K.label j∈(DiskCovering.N14.Lower.Classification.B11Faces.guardFace K j).val := by
    rw [DiskCovering.N14.Lower.Classification.B11Faces.guardFace_val]
    simp
  have hif : D.cycle.owner i∈(DiskCovering.N14.Lower.Classification.B11Faces.guardFace K j).val := by
    simpa only [he,DiskCovering.N14.Lower.Classification.B11Faces.guardFace] using (K.edge j).guard_mem
  have hxi : K.label j ≠ D.cycle.owner i := by
    intro hx
    exact K.inner j (hx.symm ▸ D.cycle.owner_boundary i)
  exact D.ear_no_inner_neighbor K hρ hB i hi (K.inner j)
    (D.face_pair _ hxi hxf hif)

/-- The original ear tip belongs to only its actual BBB face. -/
theorem ear_unique_face (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i)
    (f : D.prepared.toPreparedCover.Face) (hif : D.cycle.owner i∈f.val) :
    f=D.earFace hρ hB i hi := by
  obtain ⟨x,hxf,hxi,_⟩ := face_exists_third_label f (D.cycle.owner i) (D.cycle.owner i)
  have hx : x∈D.prepared.toPreparedCover.boundaryOwners := by
    by_contra hx
    exact D.ear_no_inner_neighbor K hρ hB i hi hx (D.face_pair f hxi hxf hif)
  obtain ⟨j,hj⟩ := (D.cycle.owner_range x).1 hx
  have hpair : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j) :=
    D.face_pair f (by rw [hj]; exact hxi.symm) hif (by rw [hj]; exact hxf)
  rcases D.ear_outer_neighbors hρ hB i hi hpair with h | h
  · rw [D.earFace_outer_left]
    apply D.outerFace_unique hρ
    exact ⟨by simpa only [← h,hj] using hxf,by simpa only [D.next_previous] using hif⟩
  · rw [D.earFace_outer_right]
    apply D.outerFace_unique hρ
    exact ⟨hif,by simpa only [← h,hj] using hxf⟩

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
