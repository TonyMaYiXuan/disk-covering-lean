module

public import DiskCovering.N14.Lower.Classification.EarIsolation

@[expose] public section

/-! The real mixed boundary after isolated ears are skipped. A bridge is
the other actual face of the ear chord. Its single inner center is recorded
at both original edge positions bordering the ear, retaining all eleven
responsibility arcs without asserting a BI edge at the ear tip. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.N14.Lower.Classification.SmallCore
noncomputable section

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem ear_chord_no_boundary (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    ∀ p, sqNorm p=1 →
      ¬(VoronoiCell D.prepared.center (D.cycle.owner (D.previous i)) p ∧
        VoronoiCell D.prepared.center (D.cycle.owner (D.cycle.next i)) p) := by
  intro p hp hcells
  obtain ⟨k,_,hk⟩ := D.boundary_pair_is_switch hρ hi.1 p hp hcells.1 hcells.2
  apply D.ear_pair_not_switch hB (D.previous i) k
  have h0 : D.earLabel (D.previous i) 0=D.cycle.owner (D.previous i) := by
    change D.cycle.owner (D.cyclicIndex (D.previous i) 0)=_
    rw [D.cyclicIndex_zero]
  have h2 : D.earLabel (D.previous i) 2=D.cycle.owner (D.cycle.next i) := by
    change D.cycle.owner (D.cyclicIndex (D.previous i) 2)=_
    rw [D.cyclicIndex_next,D.cyclicIndex_next,D.cyclicIndex_zero,D.next_previous]
  simpa only [h0,h2] using hk

theorem bridgeFace_exists (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    ∃ f : D.prepared.toPreparedCover.Face,
      f≠D.earFace hρ hB i hi ∧ D.cycle.owner (D.previous i)∈f.val ∧
        D.cycle.owner (D.cycle.next i)∈f.val := by
  obtain ⟨f,g,hfg,hfl,hfr,hgl,hgr⟩ :=
    DiskCovering.N14.Lower.Geometry.ActualPairSupport.two_faces_of_no_boundary_pair D.prepared.toPreparedCover hi
      (D.ear_chord_no_boundary hρ hB i hi)
  by_cases hf : f=D.earFace hρ hB i hi
  · exact ⟨g,fun hg => hfg (hf.trans hg.symm),hgl,hgr⟩
  · exact ⟨f,hf,hfl,hfr⟩

def bridgeFace (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) : D.prepared.toPreparedCover.Face :=
  Classical.choose (D.bridgeFace_exists hρ hB i hi)

theorem bridgeFace_spec (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    D.bridgeFace hρ hB i hi≠D.earFace hρ hB i hi ∧
      D.cycle.owner (D.previous i)∈(D.bridgeFace hρ hB i hi).val ∧
      D.cycle.owner (D.cycle.next i)∈(D.bridgeFace hρ hB i hi).val :=
  Classical.choose_spec (D.bridgeFace_exists hρ hB i hi)

def bridgeInner (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) : Fin D.prepared.m :=
  Classical.choose (face_exists_third_label (D.bridgeFace hρ hB i hi)
    (D.cycle.owner (D.previous i)) (D.cycle.owner (D.cycle.next i)))

theorem bridgeInner_spec (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    D.bridgeInner hρ hB i hi∈(D.bridgeFace hρ hB i hi).val ∧
      D.bridgeInner hρ hB i hi≠D.cycle.owner (D.previous i) ∧
      D.bridgeInner hρ hB i hi≠D.cycle.owner (D.cycle.next i) :=
  Classical.choose_spec (face_exists_third_label (D.bridgeFace hρ hB i hi)
    (D.cycle.owner (D.previous i)) (D.cycle.owner (D.cycle.next i)))

theorem bridgeFace_val (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    (D.bridgeFace hρ hB i hi).val={D.cycle.owner (D.previous i),
      D.cycle.owner (D.cycle.next i),D.bridgeInner hρ hB i hi} :=
  (D.bridgeFace hρ hB i hi).eq_three_members hi.1
    (D.bridgeInner_spec hρ hB i hi).2.1.symm
    (D.bridgeInner_spec hρ hB i hi).2.2.symm
    (D.bridgeFace_spec hρ hB i hi).2.1 (D.bridgeFace_spec hρ hB i hi).2.2
    (D.bridgeInner_spec hρ hB i hi).1

private theorem third_outer_across_ear (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (i k : Fin D.boundaryCount)
    (hl : VoronoiAdjacent D.prepared.center
      (D.cycle.owner (D.previous i)) (D.cycle.owner k))
    (hr : VoronoiAdjacent D.prepared.center
      (D.cycle.owner (D.cycle.next i)) (D.cycle.owner k)) : k=i := by
  have h1 := D.boundary_pair_span_eleven hρ hB hl
  have h2 := D.boundary_pair_span_eleven hρ hB hr
  have hp := congrArg Fin.val (D.next_previous i)
  have hi := i.isLt
  have hk := k.isLt
  have hprev := (D.previous i).isLt
  dsimp only [forwardDistance,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at h1 h2 hp
  change ((D.previous i).val+1)%D.boundaryCount=i.val at hp
  simp only [show D.cycle.count=D.boundaryCount from rfl,hB] at h1 h2 hp hi hk hprev
  apply Fin.ext
  omega

theorem bridgeInner_inner (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    D.bridgeInner hρ hB i hi∉D.prepared.toPreparedCover.boundaryOwners := by
  intro hx
  obtain ⟨k,hk⟩ := (D.cycle.owner_range _).1 hx
  have hs := D.bridgeInner_spec hρ hB i hi
  rw [← hk] at hs
  have hf := D.bridgeFace_spec hρ hB i hi
  have hl := D.face_pair (D.bridgeFace hρ hB i hi)
    hs.2.1.symm hf.2.1 hs.1
  have hr := D.face_pair (D.bridgeFace hρ hB i hi)
    hs.2.2.symm hf.2.2 hs.1
  have hki : k=i := D.third_outer_across_ear hρ hB i k hl hr
  have himem : D.cycle.owner i∈(D.bridgeFace hρ hB i hi).val := by
    simpa only [hki] using hs.1
  exact hf.1 (D.ear_unique_face K hρ hB i hi _ himem)

theorem bridgeFace_unique (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i)
    (f : D.prepared.toPreparedCover.Face)
    (hl : D.cycle.owner (D.previous i)∈f.val)
    (hr : D.cycle.owner (D.cycle.next i)∈f.val)
    (hf : f≠D.earFace hρ hB i hi) : f=D.bridgeFace hρ hB i hi := by
  have hleft : D.cycle.owner (D.previous i)∈(D.earFace hρ hB i hi).val := by
    rw [D.earFace_val]; simp
  have hright : D.cycle.owner (D.cycle.next i)∈(D.earFace hρ hB i hi).val := by
    rw [D.earFace_val]; simp
  have hspec := D.bridgeFace_spec hρ hB i hi
  exact (DiskCovering.N14.Lower.Geometry.BoundaryPairFaces.all_faces_of_two D.prepared.toPreparedCover hi.1
    (D.earFace hρ hB i hi) (D.bridgeFace hρ hB i hi) hspec.1.symm
    hleft hright hspec.2.1 hspec.2.2 f hl hr).resolve_left hf

private theorem third_outer_on_original_edge (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (i k : Fin D.boundaryCount)
    (hl : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner k))
    (hr : VoronoiAdjacent D.prepared.center
      (D.cycle.owner (D.cycle.next i)) (D.cycle.owner k)) :
    k=D.previous i ∨ k=D.cycle.next (D.cycle.next i) := by
  have h1 := D.boundary_pair_span_eleven hρ hB hl
  have h2 := D.boundary_pair_span_eleven hρ hB hr
  have hp := congrArg Fin.val (D.next_previous i)
  have hi := i.isLt
  have hk := k.isLt
  have hprev := (D.previous i).isLt
  dsimp only [forwardDistance,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at h1 h2 hp
  change ((D.previous i).val+1)%D.boundaryCount=i.val at hp
  simp only [show D.cycle.count=D.boundaryCount from rfl,hB] at h1 h2 hp hi hk hprev
  have ha : k.val=(D.previous i).val ∨ k.val=(((i.val+1)%11)+1)%11 := by omega
  rcases ha with h | h
  · exact Or.inl (Fin.ext h)
  · apply Or.inr
    apply Fin.ext
    simpa only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,hB] using h

theorem outerInner_inner_without_ears (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (i : Fin D.boundaryCount)
    (hi : ¬D.IsEar i) (hnext : ¬D.IsEar (D.cycle.next i)) :
    D.outerInner hρ i∉D.prepared.toPreparedCover.boundaryOwners := by
  intro hx
  obtain ⟨k,hk⟩ := (D.cycle.owner_range _).1 hx
  have hs := D.outerInner_spec hρ i
  rw [← hk] at hs
  have hf := D.outerFace_contains hρ i
  have hl := D.face_pair (D.outerFace hρ i)
    hs.2.1.symm hf.1 hs.1
  have hr := D.face_pair (D.outerFace hρ i)
    hs.2.2.symm hf.2 hs.1
  rcases D.third_outer_on_original_edge hρ hB i k hl hr with h | h
  · apply hi
    obtain ⟨p,hpr,hpk⟩ := hr.2
    have hh : VoronoiAdjacent D.prepared.center (D.cycle.owner k)
        (D.cycle.owner (D.cycle.next i)) := ⟨hr.1.symm,p,hpk,hpr⟩
    simpa only [IsEar,h] using hh
  · apply hnext
    simpa only [IsEar,D.previous_next,h] using hl

def ringFace (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) : D.prepared.toPreparedCover.Face := by
  classical
  exact if hi : D.IsEar i then D.bridgeFace hρ hB i hi
    else if hj : D.IsEar (D.cycle.next i) then D.bridgeFace hρ hB (D.cycle.next i) hj
    else D.outerFace hρ i

def ringInner (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) : Fin D.prepared.m := by
  classical
  exact if hi : D.IsEar i then D.bridgeInner hρ hB i hi
    else if hj : D.IsEar (D.cycle.next i) then D.bridgeInner hρ hB (D.cycle.next i) hj
    else D.outerInner hρ i

theorem ringInner_inner (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) (i : Fin D.boundaryCount) :
    D.ringInner hρ hB i∉D.prepared.toPreparedCover.boundaryOwners := by
  classical
  unfold ringInner
  split_ifs with hi hj
  · exact D.bridgeInner_inner K hρ hB i hi
  · exact D.bridgeInner_inner K hρ hB _ hj
  · exact D.outerInner_inner_without_ears hρ hB i hi hj

theorem ringInner_mem (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) : D.ringInner hρ hB i∈(D.ringFace hρ hB i).val := by
  classical
  unfold ringInner ringFace
  split_ifs with hi hj
  · exact (D.bridgeInner_spec hρ hB i hi).1
  · exact (D.bridgeInner_spec hρ hB _ hj).1
  · exact (D.outerInner_spec hρ i).1

theorem ringFace_inner_unique (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hxf : x∈(D.ringFace hρ hB i).val) : x=D.ringInner hρ hB i := by
  classical
  unfold ringFace at hxf
  unfold ringInner
  split_ifs at hxf ⊢ with hi hj
  all_goals
    first | rw [D.bridgeFace_val] at hxf | rw [D.outerFace_val] at hxf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxf
    rcases hxf with h | h | h
    · exact (hx (h.symm ▸ D.cycle.owner_boundary _)).elim
    · exact (hx (h.symm ▸ D.cycle.owner_boundary _)).elim
    · exact h

theorem ringFace_left (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : ¬D.IsEar i) :
    D.cycle.owner i∈(D.ringFace hρ hB i).val := by
  classical
  simp only [ringFace,dite_eq_right hi]
  split_ifs with hj
  · simpa only [D.previous_next] using (D.bridgeFace_spec hρ hB _ hj).2.1
  · exact (D.outerFace_contains hρ i).1

theorem ringFace_right (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hj : ¬D.IsEar (D.cycle.next i)) :
    D.cycle.owner (D.cycle.next i)∈(D.ringFace hρ hB i).val := by
  classical
  simp only [ringFace,dite_eq_right hj]
  split_ifs with hi
  · exact (D.bridgeFace_spec hρ hB i hi).2.2
  · exact (D.outerFace_contains hρ i).2

theorem ringFace_at_ear (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    D.ringFace hρ hB (D.previous i)=D.bridgeFace hρ hB i hi ∧
      D.ringFace hρ hB i=D.bridgeFace hρ hB i hi := by
  classical
  have hp : ¬D.IsEar (D.previous i) := by
    intro hp
    exact D.adjacent_ears_impossible hρ hB (D.previous i) hp
      (by simpa only [D.next_previous] using hi)
  constructor
  · simp only [ringFace,dite_eq_right hp,D.next_previous,dite_eq_left hi]
  · simp only [ringFace,dite_eq_left hi]

theorem ringInner_at_ear (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (hi : D.IsEar i) :
    D.ringInner hρ hB (D.previous i)=D.ringInner hρ hB i := by
  classical
  have hp : ¬D.IsEar (D.previous i) := by
    intro hp
    exact D.adjacent_ears_impossible hρ hB (D.previous i) hp
      (by simpa only [D.next_previous] using hi)
  simp only [ringInner,dite_eq_right hp,D.next_previous,dite_eq_left hi]

theorem bbi_face_options (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i j : Fin D.boundaryCount) (hji : j≠i)
    (f : D.prepared.toPreparedCover.Face) {x : Fin D.prepared.m}
    (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hxf : x∈f.val) (hif : D.cycle.owner i∈f.val) (hjf : D.cycle.owner j∈f.val) :
    f=D.ringFace hρ hB (D.previous i) ∨ f=D.ringFace hρ hB i := by
  classical
  have hxi : x≠D.cycle.owner i := by
    intro he
    exact hx (he.symm ▸ D.cycle.owner_boundary i)
  have hxj : x≠D.cycle.owner j := by
    intro he
    exact hx (he.symm ▸ D.cycle.owner_boundary j)
  have hni : ¬D.IsEar i := fun hi =>
    D.ear_no_inner_neighbor K hρ hB i hi hx (D.face_pair f hxi hxf hif)
  have hnj : ¬D.IsEar j := fun hj =>
    D.ear_no_inner_neighbor K hρ hB j hj hx (D.face_pair f hxj hxf hjf)
  have hpair := D.face_pair f (D.cycle.owner_injective.ne hji.symm) hif hjf
  have hneEar (k : Fin D.boundaryCount) (hk : D.IsEar k) : f≠D.earFace hρ hB k hk := by
    intro he
    exact hx (D.earFace_all_outer hρ hB k hk (he ▸ hxf))
  rcases D.outer_pair_four_options hρ hB hpair with h | h | h | h
  · apply Or.inr
    have hn : ¬D.IsEar (D.cycle.next i) := by simpa only [← h] using hnj
    simp only [ringFace,dite_eq_right hni,dite_eq_right hn]
    exact D.outerFace_unique hρ i f ⟨hif,by simpa only [← h] using hjf⟩
  · apply Or.inr
    have hm : D.IsEar (D.cycle.next i) := by
      simpa only [IsEar,D.previous_next,h] using hpair
    simp only [ringFace,dite_eq_right hni,dite_eq_left hm]
    apply D.bridgeFace_unique hρ hB (D.cycle.next i) hm f
    · simpa only [D.previous_next] using hif
    · simpa only [← h] using hjf
    · exact hneEar _ hm
  · apply Or.inl
    have hm : D.IsEar (D.cycle.next j) := by
      obtain ⟨p,hpi,hpj⟩ := hpair.2
      have hh : VoronoiAdjacent D.prepared.center (D.cycle.owner j) (D.cycle.owner i) :=
        ⟨hpair.1.symm,p,hpj,hpi⟩
      simpa only [IsEar,D.previous_next,h] using hh
    have hmidx : D.previous i=D.cycle.next j := by rw [h,D.previous_next]
    rw [hmidx]
    simp only [ringFace,dite_eq_left hm]
    apply D.bridgeFace_unique hρ hB (D.cycle.next j) hm f
    · simpa only [D.previous_next] using hjf
    · simpa only [← h] using hif
    · exact hneEar _ hm
  · apply Or.inl
    have hjprev : D.previous i=j := by rw [h,D.previous_next]
    have hn : ¬D.IsEar (D.cycle.next j) := by simpa only [← h] using hni
    rw [hjprev]
    simp only [ringFace,dite_eq_right hnj,dite_eq_right hn]
    exact D.outerFace_unique hρ j f ⟨hjf,by simpa only [← h] using hif⟩

/-- The complete local BI-face partition. It includes the true bridge
faces, and is valid at every original owner without an assumed link. -/
theorem mixed_face_options (K : TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (i : Fin D.boundaryCount) (f : D.prepared.toPreparedCover.Face)
    {x : Fin D.prepared.m} (hx : x∉D.prepared.toPreparedCover.boundaryOwners)
    (hxf : x∈f.val) (hif : D.cycle.owner i∈f.val) :
    (∃ j : Fin 3, f=DiskCovering.N14.Lower.Classification.B11Faces.guardFace K j) ∨
      f=D.ringFace hρ hB (D.previous i) ∨ f=D.ringFace hρ hB i := by
  rcases DiskCovering.N14.Lower.Classification.B11Faces.owner_inner_face_cases K hρ hB i f hx hxf hif with h | ⟨j,hji,hval⟩
  · exact Or.inl h
  · exact Or.inr (D.bbi_face_options K hρ hB i j hji f hx hxf hif (by rw [hval]; simp))

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
