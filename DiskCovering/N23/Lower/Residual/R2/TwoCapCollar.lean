module

public import DiskCovering.N23.Lower.Residual.R2.TwoCapBoundary

@[expose] public section

/-! The thirteen OOI faces, seven OII faces and two original caps exhaust
exactly the original exterior faces by Euler counting. This transfers the
actual fan orientation to the thirteen-cycle, before template selection. -/
namespace DiskCovering.N23.Lower.Residual.R2.TwoCapBoundary
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : TwoCapBoundary D)

theorem owner_boundary (i : Fin 13) : P.owner i∈D.boundaryOwners := D.boundary.owner_boundary _

theorem face_outer_members (i j : Fin 13) :
    P.owner j∈(P.face i).val ↔ j=i ∨ j=finRotate 13 i := by
  rw [P.face_vertices]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (he | he | he)
    · exact Or.inl (P.owner_injective he)
    · exact Or.inr (P.owner_injective he)
    · exact (mem_interiorSites.mp (P.third_inner i) (he ▸ P.owner_boundary j)).elim
  · rintro (rfl | rfl) <;> simp

theorem face_injective : Function.Injective P.face := by
  intro i j hij
  have hi : i=j ∨ i=finRotate 13 j := by
    apply (P.face_outer_members j i).mp
    rw [←hij]
    exact (P.face_contains i).1
  have hn : finRotate 13 i=j ∨ finRotate 13 i=finRotate 13 j := by
    apply (P.face_outer_members j (finRotate 13 i)).mp
    rw [←hij]
    exact (P.face_contains i).2
  rcases hi with hi | hi
  · exact hi
  rcases hn with hn | hn
  · have hd:=P.face_direction i
    have he : (P.owner i,P.owner (finRotate 13 i))=(P.owner (finRotate 13 j),P.owner j) :=
      Prod.ext (congrArg P.owner hi) (congrArg P.owner hn)
    rw [hij,he] at hd
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover _
      (P.face_direction j) hd).elim
  · exact (finRotate 13).injective hn

theorem face_exterior (i : Fin 13) : P.face i∈D.exteriorFaces := by
  apply (D.mem_exteriorFaces _).mpr
  intro hf
  exact mem_interiorSites.mp
    (D.centralBlock_interior (hf (P.face_contains i).1)) (P.owner_boundary i)

theorem face_ne_rim (i : Fin 13) (j : Fin D.centralBoundary.size) :
    P.face i≠D.centralBoundary.outsideFace j := by
  intro he
  have h₀:=(P.face_contains i).1
  have h₁:=(P.face_contains i).2
  rw [he] at h₀ h₁
  have hh:=(D.rimFace_outer_member j (P.owner_boundary i) h₀).trans
    (D.rimFace_outer_member j (P.owner_boundary _) h₁).symm
  have hi:=P.owner_injective hh
  have hn : i≠finRotate 13 i := by fin_cases i <;> decide
  exact hn hi

theorem rim_ne_cap (i : Fin D.centralBoundary.size) (j : Fin 2) :
    D.centralBoundary.outsideFace i≠P.cap j := by
  intro he
  have hm : D.centralBoundary.vertex i∈(P.cap j).val := by
    rw [←he,D.centralBoundary.outside_vertices];simp
  exact D.centralVertex_inner i ((D.mem_outerFaces (P.cap j)).mp (P.cap_outer j) hm)

def collar : Fin 13 ⊕ (Fin D.centralBoundary.size ⊕ Fin 2) → D.Face
  | .inl i => P.face i
  | .inr (.inl i) => D.centralBoundary.outsideFace i
  | .inr (.inr j) => P.cap j

theorem collar_injective : Function.Injective P.collar := by
  intro x y he
  rcases x with i | (i | i) <;> rcases y with j | (j | j)
  · exact congrArg Sum.inl (P.face_injective he)
  · exact (P.face_ne_rim i j he).elim
  · exact (P.face_ne_cap i j he).elim
  · exact (P.face_ne_rim j i he.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (D.rimFace_injective he)
  · exact (P.rim_ne_cap i j he).elim
  · exact (P.face_ne_cap j i he.symm).elim
  · exact (P.rim_ne_cap j i he.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (P.cap_injective he)

theorem collar_exterior (i : Fin 13 ⊕ (Fin D.centralBoundary.size ⊕ Fin 2)) :
    P.collar i∈D.exteriorFaces := by
  rcases i with i | (i | j)
  · exact P.face_exterior i
  · exact (D.mem_exteriorFaces _).mpr
      (D.centralBoundary.outside_not_subset D.centralBlock_interior i)
  · exact D.outerFaces_exterior (P.cap_outer j)

theorem collar_image (hq : D.outsideCentral.card=0) :
    Finset.univ.image P.collar=D.exteriorFaces := by
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact P.collar_exterior i
  · rw [Finset.card_image_of_injective _ P.collar_injective,Finset.card_univ,
      Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,D.exterior_face_count,hq,D.centralBoundary_size,P.boundary]
    omega

theorem collar_complete (hq : D.outsideCentral.card=0) (f : D.Face)
    (hf : f∈D.exteriorFaces) :
    (∃ i : Fin 13,f=P.face i) ∨
      (∃ i : Fin D.centralBoundary.size,f=D.centralBoundary.outsideFace i) ∨
      ∃ j : Fin 2,f=P.cap j := by
  rw [←P.collar_image hq] at hf
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hf
  rcases i with i | (i | j)
  · exact Or.inl ⟨i,hi.symm⟩
  · exact Or.inr (Or.inl ⟨i,hi.symm⟩)
  · exact Or.inr (Or.inr ⟨j,hi.symm⟩)

theorem outer_edge_forward (hq : D.outsideCentral.card=0) (f : D.Face)
    (hf : f∈D.exteriorFaces) (hn : ∀ j : Fin 2,f≠P.cap j) {a b : Fin 13}
    (he : (P.owner a,P.owner b)∈directedEdges (positiveTriangle f)) :
    b=finRotate 13 a ∧ f=P.face a := by
  obtain ⟨_,_,ha,hb,hab,_⟩:=directed_edge_owners D.normalizedCover f he
  rcases P.collar_complete hq f hf with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨j,hj⟩
  · have ha':=(P.face_outer_members i a).mp ha
    have hb':=(P.face_outer_members i b).mp hb
    have hdir := P.face_direction i
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨rfl,rfl⟩
    · exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover _
        hdir he).elim
    · exact (hab rfl).elim
  · exact (hab ((D.rimFace_outer_member i (P.owner_boundary a) ha).trans
      (D.rimFace_outer_member i (P.owner_boundary b) hb).symm)).elim
  · exact (hn j hj).elim

end
end DiskCovering.N23.Lower.Residual.R2.TwoCapBoundary
