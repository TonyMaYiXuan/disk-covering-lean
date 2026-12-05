module

public import DiskCovering.N27.Lower.Classification.OwnerLinks
public import DiskCovering.N27.Lower.Classification.CliqueFaces

@[expose] public section

/-! The entire actual face family, transported through one bijection of
site labels. No proposed triangulation is an input. Every transported
face, pair incidence and three-clique remains tied to the same competitor. -/
namespace DiskCovering.N27.Classification
open UnitDiskVoronoi ActualFaceGeometry CentralBarrier FiniteLinkEuler
open scoped Classical
noncomputable section

structure ActualFaceAtlas {R : ℝ} (C : ActualCompetitor R) (N : ℕ) where
  vertex : Fin N → Fin C.siteCount
  vertex_bijective : Function.Bijective vertex

namespace ActualFaceAtlas
variable {R : ℝ} {N : ℕ} {C : ActualCompetitor R} (E : ActualFaceAtlas C N)

def siteEquiv : Fin N ≃ Fin C.siteCount :=
  Equiv.ofBijective E.vertex ⟨E.vertex_bijective.1,E.vertex_bijective.2⟩

def normalizedFace (f : C.Face) : Finset (Fin N) :=
  Finset.univ.filter (fun a => E.vertex a∈f.val)

@[simp] theorem mem_normalizedFace (f : C.Face) (a : Fin N) :
    a∈E.normalizedFace f ↔ E.vertex a∈f.val := by simp [normalizedFace]

theorem normalizedFace_image (f : C.Face) :
    E.normalizedFace f=f.val.image E.siteEquiv.symm := by
  ext a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨E.vertex a,(E.mem_normalizedFace f a).mp ha,
      E.siteEquiv.symm_apply_apply a⟩
  · rintro ha
    obtain ⟨v,hv,hva⟩ := Finset.mem_image.mp ha
    subst a
    apply (E.mem_normalizedFace f _).mpr
    change E.siteEquiv (E.siteEquiv.symm v)∈f.val
    simpa only [Equiv.apply_symm_apply] using hv

theorem normalizedFace_card (f : C.Face) : (E.normalizedFace f).card=3 := by
  rw [E.normalizedFace_image,Finset.card_image_of_injective _ E.siteEquiv.symm.injective]
  exact f.card

theorem normalizedFace_injective : Function.Injective E.normalizedFace := by
  intro f g hfg
  apply Subtype.ext
  ext v
  obtain ⟨a,rfl⟩ := E.vertex_bijective.2 v
  rw [← E.mem_normalizedFace,← E.mem_normalizedFace,hfg]

def actualFaces : Finset (Finset (Fin N)) := Finset.univ.image E.normalizedFace

theorem image_vertex_normalized (f : C.Face) : (E.normalizedFace f).image E.vertex=f.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact (E.mem_normalizedFace f a).mp ha
  · intro hv
    obtain ⟨a,rfl⟩ := E.vertex_bijective.2 v
    exact Finset.mem_image.mpr ⟨a,(E.mem_normalizedFace f a).mpr hv,rfl⟩

theorem actualFace_exists {f : Finset (Fin N)} (hf : f∈E.actualFaces) :
    ∃ g : C.Face, g.val=f.image E.vertex := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨g,(E.image_vertex_normalized g).symm⟩

theorem actualFaces_card_three {f : Finset (Fin N)} (hf : f∈E.actualFaces) : f.card=3 := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact E.normalizedFace_card g

theorem actualFaces_pair {f : Finset (Fin N)} (hf : f∈E.actualFaces)
    {a b : Fin N} (ha : a∈f) (hb : b∈f) (hne : a≠b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  exact C.face_adjacency g ((E.mem_normalizedFace g a).mp ha)
    ((E.mem_normalizedFace g b).mp hb) (fun h => hne (E.vertex_bijective.1 h))

theorem normalizedFace_triangle (f : C.Face) (a b c : Fin N)
    (hf : f.val={E.vertex a,E.vertex b,E.vertex c}) :
    E.normalizedFace f={a,b,c} := by
  ext v
  simp only [E.mem_normalizedFace,hf,Finset.mem_insert,Finset.mem_singleton,
    (E.vertex_bijective.1).eq_iff]

theorem actualFaces_triangle {a b c : Fin N}
    (hab : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b))
    (hbc : VoronoiAdjacent C.centers (E.vertex b) (E.vertex c))
    (hca : VoronoiAdjacent C.centers (E.vertex c) (E.vertex a)) :
    ({a,b,c} : Finset (Fin N))∈E.actualFaces := by
  obtain ⟨f,hf⟩ := C.clique_has_actual_face hab hbc hca
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,E.normalizedFace_triangle f a b c hf⟩

def incidence (F : Finset (Finset (Fin N))) (a b : Fin N) : ℕ :=
  (F.filter (fun f => a∈f ∧ b∈f)).card

theorem incidence_comm (F : Finset (Finset (Fin N))) (a b : Fin N) :
    incidence F a b=incidence F b a := by
  unfold incidence
  congr 1
  ext f
  simp only [Finset.mem_filter,and_comm]

theorem incidence_transport (a b : Fin N) (hne : a≠b) :
    incidence E.actualFaces a b=
      (Finset.univ.filter (fun f : C.Face =>
        s(E.vertex a,E.vertex b)∈f.linkTriangle.edges)).card := by
  unfold incidence actualFaces
  rw [Finset.filter_image,Finset.card_image_of_injective _ E.normalizedFace_injective]
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,E.mem_normalizedFace,
    Face.linkTriangle_edge]
  exact ⟨fun h => ⟨fun he => hne (E.vertex_bijective.1 he),h⟩,fun h => h.2⟩

theorem not_boundary_of_nonowner {a b : Fin C.siteCount} (ha : a∉C.owners) :
    ({a,b} : Finset (Fin C.siteCount))∉C.ownerBoundaryPairs := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  have hm : a ∈ ({a,b} : Finset (Fin C.siteCount)) := by simp
  rw [← hi] at hm
  change a∈({C.ownerCycle.owner i,C.ownerCycle.owner (C.ownerCycle.next i)} :
      Finset (Fin C.siteCount)) at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ha ((C.ownerCycle_exact _).mpr ⟨i,rfl⟩)
  · exact ha ((C.ownerCycle_exact _).mpr ⟨C.ownerCycle.next i,rfl⟩)

theorem incidence_zero_or_two (a b : Fin N) (hne : a≠b)
    (ha : E.vertex a∉C.owners) :
    incidence E.actualFaces a b=0 ∨ incidence E.actualFaces a b=2 := by
  by_cases he : VoronoiAdjacent C.centers (E.vertex a) (E.vertex b)
  · right
    rw [E.incidence_transport a b hne,C.actualLink_pair_incidence _ _ he,
      ite_eq_right (not_boundary_of_nonowner (C:=C) ha)]
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have h := Finset.mem_filter.mp hf
    exact he (E.actualFaces_pair h.1 h.2.1 h.2.2 hne)

theorem actualFaces_pos_incidence_adj (a b : Fin N) (hne : a≠b)
    (h : 0 < incidence E.actualFaces a b) :
    VoronoiAdjacent C.centers (E.vertex a) (E.vertex b) := by
  obtain ⟨f,hf⟩ := Finset.card_pos.mp h
  have hm := Finset.mem_filter.mp hf
  exact E.actualFaces_pair hm.1 hm.2.1 hm.2.2 hne


end ActualFaceAtlas
end
end DiskCovering.N27.Classification
