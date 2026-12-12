module

public import DiskCovering.N14.Lower.Classification.BoundaryChords
public import DiskCovering.N14.Lower.Classification.CoreFaces

@[expose] public section

/-! The B10 boundary ring is extracted from its ten actual one-face
outer edges.  Long-chord exclusion proves that the third site of each
such face is inner, and that different edges give different real faces. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

namespace ActualBoundaryData
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem face_pair (f : D.prepared.toPreparedCover.Face)
    {i j : Fin D.prepared.m} (hij : i≠j) (hi : i∈f.val) (hj : j∈f.val) :
    VoronoiAdjacent D.prepared.center i j :=
  ⟨hij,D.prepared.toPreparedCover.faceWitness f,
    D.prepared.toPreparedCover.faceWitness_nearest f hi,
    D.prepared.toPreparedCover.faceWitness_nearest f hj⟩

theorem no_third_outer_ten (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    (i : Fin D.boundaryCount) (f : D.prepared.toPreparedCover.Face)
    (hi : D.cycle.owner i∈f.val)
    (hj : D.cycle.owner (D.cycle.next i)∈f.val)
    {k : Fin D.prepared.m} (hk : k∈f.val)
    (hki : k≠D.cycle.owner i) (hkj : k≠D.cycle.owner (D.cycle.next i)) :
    k∉D.prepared.toPreparedCover.boundaryOwners := by
  intro houter
  obtain ⟨q,hq⟩ := (D.cycle.owner_range k).1 houter
  have h1 := D.boundary_pair_span_ten hρ hB (i:=i) (j:=q)
    (D.face_pair f (by simpa only [hq] using hki.symm) hi (by simpa only [hq] using hk))
  have h2 := D.boundary_pair_span_ten hρ hB (i:=D.cycle.next i) (j:=q)
    (D.face_pair f (by simpa only [hq] using hkj.symm) hj (by simpa only [hq] using hk))
  have hi' := i.isLt
  have hq' := q.isLt
  dsimp only [forwardDistance,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at h1 h2
  change (q.val+D.boundaryCount-i.val)%D.boundaryCount=1 ∨
    (q.val+D.boundaryCount-i.val)%D.boundaryCount=9 at h1
  change (q.val+D.boundaryCount-(i.val+1)%D.boundaryCount)%D.boundaryCount=1 ∨
    (q.val+D.boundaryCount-(i.val+1)%D.boundaryCount)%D.boundaryCount=9 at h2
  simp only [hB] at h1 h2 hi' hq'
  omega

def outerFace (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    D.prepared.toPreparedCover.Face := Classical.choose (D.outer_edge_unique_face hρ i)

theorem outerFace_contains (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    D.cycle.owner i∈(D.outerFace hρ i).val ∧
      D.cycle.owner (D.cycle.next i)∈(D.outerFace hρ i).val :=
  (Classical.choose_spec (D.outer_edge_unique_face hρ i)).1

theorem outerFace_unique (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount)
    (f : D.prepared.toPreparedCover.Face)
    (hf : D.cycle.owner i∈f.val ∧ D.cycle.owner (D.cycle.next i)∈f.val) :
    f=D.outerFace hρ i :=
  (Classical.choose_spec (D.outer_edge_unique_face hρ i)).2 f hf

def outerInner (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) : Fin D.prepared.m :=
  Classical.choose (face_exists_third_label (D.outerFace hρ i)
    (D.cycle.owner i) (D.cycle.owner (D.cycle.next i)))

theorem outerInner_spec (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    D.outerInner hρ i∈(D.outerFace hρ i).val ∧
    D.outerInner hρ i≠D.cycle.owner i ∧
    D.outerInner hρ i≠D.cycle.owner (D.cycle.next i) :=
  Classical.choose_spec (face_exists_third_label (D.outerFace hρ i)
    (D.cycle.owner i) (D.cycle.owner (D.cycle.next i)))

theorem outerInner_inner (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    (i : Fin D.boundaryCount) :
    D.outerInner hρ i∉D.prepared.toPreparedCover.boundaryOwners :=
  D.no_third_outer_ten hρ hB i (D.outerFace hρ i)
    (D.outerFace_contains hρ i).1 (D.outerFace_contains hρ i).2
    (D.outerInner_spec hρ i).1 (D.outerInner_spec hρ i).2.1 (D.outerInner_spec hρ i).2.2

theorem outerFace_val (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    (D.outerFace hρ i).val=
      {D.cycle.owner i,D.cycle.owner (D.cycle.next i),D.outerInner hρ i} := by
  have hn := D.cycle.neighbor_labels_ne
    (by change 1<D.boundaryCount; have := D.ten_le_boundaryCount hρ; omega) i
  exact (D.outerFace hρ i).eq_three_members hn
    (D.outerInner_spec hρ i).2.1.symm (D.outerInner_spec hρ i).2.2.symm
    (D.outerFace_contains hρ i).1 (D.outerFace_contains hρ i).2 (D.outerInner_spec hρ i).1

theorem outerFace_outer_members (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    (i j : Fin D.boundaryCount) :
    D.cycle.owner j∈(D.outerFace hρ i).val ↔ j=i ∨ j=D.cycle.next i := by
  rw [D.outerFace_val]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact Or.inl (D.cycle.owner_injective h)
    · exact Or.inr (D.cycle.owner_injective h)
    · have hi := D.outerInner_inner hρ hB i
      exact (hi (h ▸ D.cycle.owner_boundary j)).elim
  · rintro (rfl|rfl) <;> simp

theorem outerFace_injective (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10) :
    Function.Injective (D.outerFace hρ) := by
  intro i j hij
  have hi : i=j ∨ i=D.cycle.next j := by
    apply (D.outerFace_outer_members hρ hB j i).1
    rw [← hij]
    exact (D.outerFace_contains hρ i).1
  have hi' : D.cycle.next i=j ∨ D.cycle.next i=D.cycle.next j := by
    apply (D.outerFace_outer_members hρ hB j (D.cycle.next i)).1
    rw [← hij]
    exact (D.outerFace_contains hρ i).2
  rcases hi with he|he
  · exact he
  rcases hi' with he'|he'
  · have hival := congrArg Fin.val he
    have hjval := congrArg Fin.val he'
    have hiLt := i.isLt
    have hjLt := j.isLt
    dsimp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at hival hjval
    change i.val=(j.val+1)%D.boundaryCount at hival
    change (i.val+1)%D.boundaryCount=j.val at hjval
    simp only [hB] at hival hjval hiLt hjLt
    omega
  · exact D.cycle.next_injective he'

theorem outerFace_not_inner (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    ¬D.IsInnerFace (D.outerFace hρ i) := by
  intro hinner
  exact hinner _ (D.outerFace_contains hρ i).1 (D.cycle.owner_boundary i)

theorem outerInner_pair (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    VoronoiAdjacent D.prepared.center (D.outerInner hρ i) (D.cycle.owner i) ∧
    VoronoiAdjacent D.prepared.center (D.outerInner hρ i)
      (D.cycle.owner (D.cycle.next i)) :=
  ⟨D.face_pair _ (D.outerInner_spec hρ i).2.1 (D.outerInner_spec hρ i).1
      (D.outerFace_contains hρ i).1,
    D.face_pair _ (D.outerInner_spec hρ i).2.2 (D.outerInner_spec hρ i).1
      (D.outerFace_contains hρ i).2⟩

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
