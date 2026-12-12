module

public import DiskCovering.N23.Lower.Classification.FanPaths

@[expose] public section

/-! The original exterior face census with arbitrary outer caps.
Completeness comes from each actual exterior star path. It does not
assume that the remaining outer boundary has already been relabelled. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem nonouter_exterior_has_shallow (hq : D.outsideCentral.card=0)
    (f : D.Face) (hf : f∈D.exteriorFaces) (hn : f∉D.outerFaces) :
    ∃ i : Fin D.centralBoundary.size,D.centralBoundary.vertex i∈f.val := by
  have hin : ∃ v∈f.val,v∉D.boundaryOwners := by
    by_contra h
    apply hn
    apply (D.mem_outerFaces f).mpr
    intro v hv
    by_contra hnot
    exact h ⟨v,hv,hnot⟩
  obtain ⟨v,hvf,hv⟩:=hin
  have hout : ∃ o∈f.val,o∉D.centralBlock := by
    have h:=(D.mem_exteriorFaces f).mp hf
    change ¬∀ o,o∈f.val → o∈D.centralBlock at h
    push Not at h
    exact h
  obtain ⟨o,hof,hoQ⟩:=hout
  have ho : o∈D.boundaryOwners := by
    by_contra hn
    exact hoQ ((D.no_outside_iff hq o).mpr hn)
  have hvQ : v∈D.centralBlock := (D.no_outside_iff hq v).mpr hv
  have hvo : v≠o := by intro h;subst v;exact hv ho
  have hadj : VoronoiAdjacent D.center v o :=
    ⟨hvo,D.witness f,D.witness_nearest f hvf,D.witness_nearest f hof⟩
  have hs : v∈D.centralShell := by
    refine Finset.mem_inter.mpr ⟨hvQ,?_⟩
    exact Finset.mem_filter.mpr ⟨DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr hv,⟨o,ho,hadj⟩⟩
  change v ∈ D.centralBlock ∩ shellSites D.center at hs
  rw [←D.centralBoundary.vertex_image] at hs
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hs
  exact ⟨i,hi.symm ▸ hvf⟩

theorem exterior_face_fan_or_rim_or_cap (hq : D.outsideCentral.card=0)
    (f : D.Face) (hf : f∈D.exteriorFaces) :
    (∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),D.fanFace i k=f) ∨
      (∃ i : Fin D.centralBoundary.size,D.centralBoundary.outsideFace i=f) ∨
      f∈D.outerFaces := by
  by_cases hc : f∈D.outerFaces
  · exact Or.inr (Or.inr hc)
  obtain ⟨i,hi⟩:=D.nonouter_exterior_has_shallow hq f hf hc
  let S:=D.externalStar i
  obtain ⟨j,hj⟩:=S.face_complete f ((D.mem_exteriorFaces f).mp hf) hi
  by_cases hj0 : j.val=0
  · have he : j=⟨0,by have h:=D.externalStar_three_le i;omega⟩ := Fin.ext hj0
    refine Or.inr (Or.inl ⟨DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i,?_⟩)
    rw [←D.externalStar_first_face,←he]
    exact hj
  · by_cases hjlast : j.val=S.length-2
    · have he : j=⟨S.length-2,by have h:=S.length_ge_two;omega⟩ := Fin.ext hjlast
      refine Or.inr (Or.inl ⟨i,?_⟩)
      rw [←D.externalStar_last_face,←he]
      exact hj
    · let k : Fin (D.fanLength i):=⟨j.val-1,by
        have hl:=D.externalStar_length i
        change S.length = D.fanLength i + 3 at hl
        have hjb:=j.isLt
        omega⟩
      refine Or.inl ⟨i,k,?_⟩
      change S.face ⟨k.val+1,_⟩=f
      have he : (⟨k.val+1, by
          have h := D.externalStar_length i
          change S.length = D.fanLength i + 3 at h
          have hk := k.isLt
          omega⟩ :
          Fin (S.length-1))=j := by
        apply Fin.ext
        dsimp only [k]
        omega
      rw [he]
      exact hj

abbrev FanFaceIndex := Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i)

theorem fanFaceIndex_injective (hq : D.outsideCentral.card=0) :
    Function.Injective (fun p : D.FanFaceIndex=>D.fanFace p.1 p.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  change D.fanFace i k = D.fanFace j l at he
  have hv : D.centralBoundary.vertex i∈(D.fanFace j l).val := by
    rw [←he,D.fanFace_vertices hq]
    simp
  rw [D.fanFace_vertices hq] at hv
  rcases (show D.centralBoundary.vertex i=D.centralBoundary.vertex j ∨
      D.centralBoundary.vertex i=D.boundary.owner (D.fanOwner hq j l.castSucc) ∨
      D.centralBoundary.vertex i=D.boundary.owner (D.fanOwner hq j l.succ) by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hv) with hv | hv | hv
  · have hij:=D.centralBoundary.vertex.injective hv
    subst j
    have hk:=congrArg Fin.val ((D.externalStar i).face.injective he)
    have hkl : k=l := by apply Fin.ext;change k.val+1=l.val+1 at hk;omega
    subst l
    rfl
  · exact (D.centralVertex_inner i (hv.symm ▸ D.boundary.owner_boundary _)).elim
  · exact (D.centralVertex_inner i (hv.symm ▸ D.boundary.owner_boundary _)).elim

theorem fanFace_ne_any_rim (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (j : Fin D.centralBoundary.size) : D.fanFace i k≠D.centralBoundary.outsideFace j := by
  intro he
  have ha : D.boundary.owner (D.fanOwner hq i k.castSucc)∈(D.centralBoundary.outsideFace j).val := by
    rw [←he,D.fanFace_vertices hq]
    simp
  have hb : D.boundary.owner (D.fanOwner hq i k.succ)∈(D.centralBoundary.outsideFace j).val := by
    rw [←he,D.fanFace_vertices hq]
    simp
  have heq:=(D.rimFace_outer_member j (D.boundary.owner_boundary _) ha).trans
    (D.rimFace_outer_member j (D.boundary.owner_boundary _) hb).symm
  have hidx:=congrArg Fin.val (D.fanOwner_injective hq i (D.owner_injective heq))
  simp only [Fin.val_castSucc,Fin.val_succ] at hidx
  omega

theorem fanFace_not_outer (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    D.fanFace i k∉D.outerFaces := by
  intro h
  apply D.centralVertex_inner i
  apply (D.mem_outerFaces _).mp h
  rw [D.fanFace_vertices hq]
  simp

theorem rimFace_not_outer (i : Fin D.centralBoundary.size) :
    D.centralBoundary.outsideFace i∉D.outerFaces := by
  intro h
  apply D.centralVertex_inner i
  apply (D.mem_outerFaces _).mp h
  rw [D.support_face_vertices]
  simp

abbrev ExteriorFaceIndex := D.FanFaceIndex ⊕
  (Fin D.centralBoundary.size ⊕ {f : D.Face // f∈D.outerFaces})

def exteriorFace : D.ExteriorFaceIndex → D.Face
  | .inl p => D.fanFace p.1 p.2
  | .inr (.inl i) => D.centralBoundary.outsideFace i
  | .inr (.inr f) => f.val

theorem exteriorFace_injective (hq : D.outsideCentral.card=0) :
    Function.Injective D.exteriorFace := by
  intro a b h
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  · exact congrArg Sum.inl (D.fanFaceIndex_injective hq h)
  · exact (D.fanFace_ne_any_rim hq a.1 a.2 b h).elim
  · exact (D.fanFace_not_outer hq a.1 a.2 (by
      exact Eq.mpr (congrArg (· ∈ D.outerFaces) h) b.property)).elim
  · exact (D.fanFace_ne_any_rim hq b.1 b.2 a h.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (D.rimFace_injective h)
  · exact (D.rimFace_not_outer a (by
      exact Eq.mpr (congrArg (· ∈ D.outerFaces) h) b.property)).elim
  · exact (D.fanFace_not_outer hq b.1 b.2 (by
      exact Eq.mp (congrArg (· ∈ D.outerFaces) h) a.property)).elim
  · exact (D.rimFace_not_outer b (by
      exact Eq.mp (congrArg (· ∈ D.outerFaces) h) a.property)).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)

theorem exteriorFace_mem (p : D.ExteriorFaceIndex) : D.exteriorFace p∈D.exteriorFaces := by
  rcases p with ⟨i,k⟩ | (i | f)
  · exact (D.mem_exteriorFaces _).mpr ((D.externalStar i).face_allowed _)
  · exact (D.mem_exteriorFaces _).mpr
      (D.centralBoundary.outside_not_subset D.centralBlock_interior i)
  · exact D.outerFaces_exterior f.property

theorem exteriorFace_image (hq : D.outsideCentral.card=0) :
    Finset.univ.image D.exteriorFace=D.exteriorFaces := by
  apply Finset.ext
  intro f
  constructor
  · rintro h
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp h
    exact D.exteriorFace_mem p
  · intro h
    rcases D.exterior_face_fan_or_rim_or_cap hq f h with ⟨i,k,hf⟩ | ⟨i,hf⟩ | hf
    · exact Finset.mem_image.mpr ⟨.inl ⟨i,k⟩,Finset.mem_univ _,hf⟩
    · exact Finset.mem_image.mpr ⟨.inr (.inl i),Finset.mem_univ _,hf⟩
    · exact Finset.mem_image.mpr ⟨.inr (.inr ⟨f,hf⟩),Finset.mem_univ _,rfl⟩

/-- Euler counting after a proved original-face bijection, for every h. -/
theorem fanLength_sum_add_caps (hq : D.outsideCentral.card=0) :
    (∑ i : Fin D.centralBoundary.size,D.fanLength i)+D.capCount=D.B := by
  have h:=congrArg Finset.card (D.exteriorFace_image hq)
  rw [Finset.card_image_of_injective _ (D.exteriorFace_injective hq),Finset.card_univ] at h
  simp only [ExteriorFaceIndex,FanFaceIndex,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_coe,Fintype.card_fin] at h
  rw [D.exterior_face_count,hq] at h
  have hsize:=D.centralBoundary_size
  change (∑ i,D.fanLength i)+D.outerFaces.card=D.B
  omega

theorem b15_two_caps_fan_sum (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) : (∑ i,D.fanLength i)=13 := by
  have h:=D.fanLength_sum_add_caps hq
  omega

theorem b15_three_caps_fan_sum (hB : D.B=15) (hc : D.capCount=3)
    (hq : D.outsideCentral.card=0) : (∑ i,D.fanLength i)=12 := by
  have h:=D.fanLength_sum_add_caps hq
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
