module

public import DiskCovering.N27.Lower.Classification.BoundaryChordFaces
public import DiskCovering.N27.Lower.Classification.CliqueFaces
public import DiskCovering.N27.Lower.Classification.BlockComplex

@[expose] public section

/-! Common-neighbor counts are the actual central-face incidences.
The only enumeration supplied here is one bijection onto the original
central block. The actual three-clique theorem constructs the face;
the full central rim determines whether its pair has one or two faces. -/
namespace DiskCovering.N27.Classification.BlockCommonNeighbors
open UnitDiskVoronoi ActualFaceGeometry CentralPatchIncidence
open scoped Classical
noncomputable section
variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)

def common (v : Fin n → Fin C.siteCount) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun z => VoronoiAdjacent C.centers (v a) (v z) ∧
    VoronoiAdjacent C.centers (v b) (v z))

@[simp] theorem mem_common (v : Fin n → Fin C.siteCount) (a b z : Fin n) :
    z∈common C v a b ↔ VoronoiAdjacent C.centers (v a) (v z) ∧
      VoronoiAdjacent C.centers (v b) (v z) := by simp only [common,Finset.mem_filter,Finset.mem_univ,true_and]

theorem pairFaces_image (v : Fin n → Fin C.siteCount)
    (hv : ∀ a,v a∈C.block) (hsurj : ∀ z∈C.block,∃ a,v a=z)
    (a b : Fin n) (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (pairFaces C.centers C.block (v a) (v b)).image Subtype.val=
      (common C v a b).image (fun z => ({v a,v b,v z} : Finset (Fin C.siteCount))) := by
  ext F
  constructor
  · rintro hF
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hB,ha,hb⟩ := mem_pairFaces.mp hf
    obtain ⟨z,hz,hza,hzb⟩ := face_exists_third_label f (v a) (v b)
    obtain ⟨c,rfl⟩ := hsurj z (hB hz)
    refine Finset.mem_image.mpr ⟨c,(mem_common C v a b c).mpr ⟨?_,?_⟩,?_⟩
    · exact C.face_adjacency f ha hz hza.symm
    · exact C.face_adjacency f hb hz hzb.symm
    · exact (VoronoiFace.eq_three_members f hab.1 hza.symm hzb.symm ha hb hz).symm
  · rintro hF
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hac,hbc⟩ := (mem_common C v a b c).mp hc
    obtain ⟨f,hf⟩ := C.clique_has_actual_face hab hbc
      (voronoiDualGraph_symmetric C.centers hac)
    refine Finset.mem_image.mpr ⟨f,mem_pairFaces.mpr ⟨?_,?_,?_⟩,hf⟩
    · rw [hf]
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> exact hv _
    · rw [hf]; simp
    · rw [hf]; simp

theorem common_card (v : Fin n → Fin C.siteCount) (hinj : Function.Injective v)
    (hv : ∀ a,v a∈C.block) (hsurj : ∀ z∈C.block,∃ a,v a=z)
    (a b : Fin n) (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (common C v a b).card=(pairFaces C.centers C.block (v a) (v b)).card := by
  have hi : Set.InjOn (fun z => ({v a,v b,v z} : Finset (Fin C.siteCount)))
      (common C v a b) := by
    intro c hc d hd hcd
    dsimp only at hcd
    have hne := (mem_common C v a b c).mp hc
    have hm : v c∈({v a,v b,v d} : Finset (Fin C.siteCount)) := by rw [← hcd]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hca|hcb|hcd
    · exact False.elim (hne.1.1 hca.symm)
    · exact False.elim (hne.2.1 hcb.symm)
    · exact hinj hcd
  have he := congrArg Finset.card (pairFaces_image C v hv hsurj a b hab)
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injOn hi] at he
  exact he.symm

theorem common_card_rim (v : Fin n → Fin C.siteCount) (hinj : Function.Injective v)
    (hv : ∀ a,v a∈C.block) (hsurj : ∀ z∈C.block,∃ a,v a=z)
    (a b : Fin n) (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (common C v a b).card=
      if (v a,v b)∈CentralPatchBoundary.rim C.centers C.block ∨
          (v b,v a)∈CentralPatchBoundary.rim C.centers C.block then 1 else 2 := by
  rw [common_card C v hinj hv hsurj a b hab]
  apply pair_card C.prepared.normalizedCover hab.1
  obtain ⟨f,hf,ha,hb⟩ := C.blockEdge_has_blockFace (hv a) (hv b) hab
  exact ⟨f,mem_pairFaces.mpr ⟨(C.mem_blockFaces f).mp hf,ha,hb⟩⟩


end
end DiskCovering.N27.Classification.BlockCommonNeighbors
