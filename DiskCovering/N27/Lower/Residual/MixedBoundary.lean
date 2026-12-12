module

public import DiskCovering.N27.Lower.Residual.MixedIncidence
public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence

@[expose] public section

/-!
# Exact OII identity in the original mixed complex

An original mixed face with two nonowners lies across a real block edge.
The edge has a block face, while the mixed face is outside the block; the
complete two-face incidence forces exactly one block face. The full F₂
boundary then identifies this pair with one actual shell edge. The mixed
face is exactly that edge's original outside face, not an auxiliary face
with the same short rods.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- The selected actual outside face of a physical shell edge is mixed. -/
def boundaryFace (i : Fin C.actualBoundary.size) : Face C :=
  ⟨C.actualBoundary.outsideFace i,by
    refine ⟨⟨C.actualBoundary.support i,?_⟩,⟨C.actualBoundary.vertex i,?_⟩⟩
    · apply Finset.mem_inter.mpr
      refine ⟨?_,C.actualBoundary.support_outer i⟩
      rw [C.actualBoundary.outside_vertices]
      simp
    · apply Finset.mem_sdiff.mpr
      refine ⟨?_,?_⟩
      · rw [C.actualBoundary.outside_vertices]
        simp
      · exact mem_interiorSites.mp
          (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem i)).1)⟩

theorem boundaryFace_inner_set (i : Fin C.actualBoundary.size) :
    (boundaryFace C i).val.val\C.owners=
      {C.actualBoundary.vertex i,
        C.actualBoundary.vertex (finRotate C.actualBoundary.size i)} := by
  have h₀ : C.actualBoundary.vertex i∉C.owners := mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem i)).1)
  have h₁ : C.actualBoundary.vertex (finRotate C.actualBoundary.size i)∉C.owners :=
    mem_interiorSites.mp (C.block_subset_nonowners
      (Finset.mem_inter.mp (C.actualBoundary.vertex_mem _)).1)
  change (C.actualBoundary.outsideFace i).val\C.owners=_
  rw [C.actualBoundary.outside_vertices]
  ext v
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hv,hn⟩
    rcases hv with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hn (C.actualBoundary.support_outer i))
  · rintro (rfl|rfl)
    · exact ⟨Or.inl rfl,h₀⟩
    · exact ⟨Or.inr (Or.inl rfl),h₁⟩

theorem boundaryFace_injective : Function.Injective (boundaryFace C) := by
  intro i j hij
  have hp : ({C.actualBoundary.vertex i,
      C.actualBoundary.vertex (finRotate C.actualBoundary.size i)} :
      Finset (Fin C.siteCount))=
      {C.actualBoundary.vertex j,
        C.actualBoundary.vertex (finRotate C.actualBoundary.size j)} := by
    rw [← boundaryFace_inner_set C i,← boundaryFace_inner_set C j,hij]
  have he : s(C.actualBoundary.vertex i,
      C.actualBoundary.vertex (finRotate C.actualBoundary.size i))=
      s(C.actualBoundary.vertex j,
        C.actualBoundary.vertex (finRotate C.actualBoundary.size j)) := by
    apply Sym2.ext
    intro v
    simpa only [Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] using
      (Finset.ext_iff.mp hp v)
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective C.actualBoundary.size_ge_three
  rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨C.actualBoundary.vertex.injective h₀,
      C.actualBoundary.vertex.injective h₁⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨C.actualBoundary.vertex.injective h₀,
      C.actualBoundary.vertex.injective h₁⟩)

/-- Two nonowner endpoints and a real owner face force a free block edge. -/
theorem mixed_pair_is_rim (ha : C.outsideBlock.card=0)
    (f : C.Face) {a b o : Fin C.siteCount} (hab : a≠b)
    (haf : a∈f.val) (hbf : b∈f.val) (hof : o∈f.val)
    (hao : a∉C.owners) (hbo : b∉C.owners) (ho : o∈C.owners) :
    (a,b)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (b,a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block := by
  have haB := nonowner_mem_block C ha hao
  have hbB := nonowner_mem_block C ha hbo
  have hadj := C.face_adjacency f haf hbf hab
  obtain ⟨g,hgB,hag,hbg⟩ := C.blockEdge_has_blockFace haB hbB hadj
  let S := pairFaces C.centers C.block a b
  let T := pairFaces C.centers Finset.univ a b
  have hgS : g∈S := mem_pairFaces.mpr ⟨(C.mem_blockFaces g).mp hgB,hag,hbg⟩
  have hfnot : f∉S := by
    intro hf
    exact C.owner_face_not_blockFaces f ho hof
      ((C.mem_blockFaces f).mpr (mem_pairFaces.mp hf).1)
  have hsub : insert f S⊆T := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact mem_pairFaces.mpr ⟨Finset.subset_univ _,haf,hbf⟩
    · have h := mem_pairFaces.mp hq
      exact mem_pairFaces.mpr ⟨Finset.subset_univ _,h.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfnot] at hcard
  have hle : T.card≤2 := C.pair_card_le_two Finset.univ hab
  have hpos : 0<S.card := Finset.card_pos.mpr ⟨g,hgS⟩
  have hS : S.card=1 := by omega
  exact C.rim_of_pair_card_one hab hS

/-- On a specified actual shell edge there is exactly one outside face
with an owner. Its inside face is kept as a distinct physical face. -/
theorem face_eq_outside (i : Fin C.actualBoundary.size)
    (f : C.Face) {o : Fin C.siteCount} (ho : o∈C.owners) (hof : o∈f.val)
    (haf : C.actualBoundary.vertex i∈f.val)
    (hbf : C.actualBoundary.vertex (finRotate C.actualBoundary.size i)∈f.val) :
    f=C.actualBoundary.outsideFace i := by
  let D := C.actualBoundary
  let a := D.vertex i
  let b := D.vertex (finRotate D.size i)
  let g := D.insideFace i
  let h := D.outsideFace i
  have hab : a≠b := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne C.prepared.normalizedCover D i
  obtain ⟨_, _, hag, hbg, _⟩ := directed_edge_owners C.prepared.normalizedCover g (D.inside_edge i)
  have hah : a∈h.val := by dsimp [h,a]; rw [D.outside_vertices]; simp
  have hbh : b∈h.val := by dsimp [h,b]; rw [D.outside_vertices]; simp
  have hgB : g∈C.blockFaces := (C.mem_blockFaces g).mpr (D.inside_subset i)
  have hgf : g≠f := by
    intro he
    exact C.owner_face_not_blockFaces f ho hof (he ▸ hgB)
  have hgh : g≠h := by
    intro he
    dsimp only [g, h] at he
    exact D.outside_not_subset C.block_subset_nonowners i (he ▸ D.inside_subset i)
  let e := C.actualPairEdge a b (C.face_adjacency f haf hbf hab)
  have hpair := C.actualEdge_faces_eq_pair e g f hgf
    ((g.linkTriangle_edge a b).mpr ⟨hab,hag,hbg⟩)
    ((f.linkTriangle_edge a b).mpr ⟨hab,haf,hbf⟩)
  have hh : h∈({g,f} : Finset C.Face) := by
    rw [← hpair]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h.linkTriangle_edge a b).mpr ⟨hab,hah,hbh⟩⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with hh|hh
  · exact False.elim (hgh hh.symm)
  · exact hh.symm

/-- Every original OII face is one of the complete actual boundary's
outside faces, with exactly the same face object and shell pair. -/
theorem two_nonowners_are_boundary (ha : C.outsideBlock.card=0)
    (f : C.Face) {a b o : Fin C.siteCount} (hab : a≠b)
    (haf : a∈f.val) (hbf : b∈f.val) (hof : o∈f.val)
    (hao : a∉C.owners) (hbo : b∉C.owners) (ho : o∈C.owners) :
    ∃ i : Fin C.actualBoundary.size, f=C.actualBoundary.outsideFace i ∧
      ((a=C.actualBoundary.vertex i ∧
        b=C.actualBoundary.vertex (finRotate C.actualBoundary.size i)) ∨
       (b=C.actualBoundary.vertex i ∧
        a=C.actualBoundary.vertex (finRotate C.actualBoundary.size i))) := by
  obtain ⟨i,h⟩ := (C.actualBoundary.rim_pair_iff_cycle a b).mp
    (mixed_pair_is_rim C ha f hab haf hbf hof hao hbo ho)
  refine ⟨i,?_,h⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact face_eq_outside C i f ho hof haf hbf
  · exact face_eq_outside C i f ho hof hbf haf

end
end DiskCovering.N27.Lower.Residual.MixedIncidence
