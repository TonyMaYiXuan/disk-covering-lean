module

public import DiskCovering.N23.Lower.Classification.B13DoubleCore
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
meta import DiskCovering.N23.Lower.Classification.B13DoubleCore
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

/-! The literal central disk with seven shallow sites and two adjacent
deep sites.  Contracting the actual deep edge removes exactly its two
original incident faces.  The remaining seven face triples do not merge:
such a merger would give an actual forbidden four-clique.

This file does not yet assert catalogue completeness. In particular a
seven-face count alone is not used as a substitute for the contracted
complex's boundary and free-edge arguments.
-/
namespace DiskCovering.N23.Lower.Residual.B14DoubleCore

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

structure Data (D : StrictVoronoiCover) where
  rim : D.centralBoundary.size=7
  deep : D.centralDeep.card=2
  x : Fin D.m
  y : Fin D.m
  x_deep : x∈D.centralDeep
  y_deep : y∈D.centralDeep
  adjacent : VoronoiAdjacent D.center x y

namespace Data
variable {D : StrictVoronoiCover} (P : Data D)

theorem deep_pair : D.centralDeep={P.x,P.y} := by
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    rcases (show z=P.x ∨ z=P.y by simpa using hz) with rfl | rfl
    · exact P.x_deep
    · exact P.y_deep
  · rw [P.deep]
    simp [P.adjacent.1]

include P in
theorem central_faces_nine : D.centralFaces.card=9 := by
  have hf:=D.central_face_count'
  have hQ:=D.centralBlock_card
  have hs:=D.centralBoundary_size
  rw [P.rim] at hs
  have hd := P.deep
  omega

theorem shared_faces_two : (D.starFaces P.x∩D.starFaces P.y).card=2 := by
  rw [D.starFaces_inter_card (D.centralDeep_inner P.x_deep) P.adjacent.1,
    ite_eq_left P.adjacent]

def retained : Finset D.Face := D.centralFaces \ (D.starFaces P.x∩D.starFaces P.y)

theorem shared_subset : D.starFaces P.x∩D.starFaces P.y⊆D.centralFaces :=
  Finset.inter_subset_left.trans (D.deep_star_central P.x_deep)

theorem retained_card : P.retained.card=7 := by
  have h:=Finset.card_sdiff_add_card_eq_card P.shared_subset
  rw [P.shared_faces_two,P.central_faces_nine] at h
  change P.retained.card+2=9 at h
  omega

theorem retained_not_both (f : D.Face) (hf : f∈P.retained) : ¬(P.x∈f.val ∧ P.y∈f.val) := by
  rintro ⟨hx,hy⟩
  exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_inter.mpr
    ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) P.x f).mpr hx,((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) P.y f).mpr hy⟩)

def rimIndex (i : Fin 7) : Fin D.centralBoundary.size := Fin.cast P.rim.symm i

theorem deep_ne_rim {z : Fin D.m} (hz : z∈D.centralDeep) (i : Fin 7) :
    z≠D.centralBoundary.vertex (P.rimIndex i) := by
  intro he
  have hm : D.centralBoundary.vertex (P.rimIndex i) ∈ D.centralBlock ∩ shellSites D.center :=
    D.centralBoundary.vertex_mem (P.rimIndex i)
  exact (Finset.mem_sdiff.mp hz).2 (he.symm ▸ (Finset.mem_inter.mp hm).2)

def vertex (i : Fin 9) : Fin D.m :=
  if h : i.val<7 then D.centralBoundary.vertex (P.rimIndex ⟨i.val,h⟩)
  else if i.val=7 then P.x else P.y

theorem vertex_rim (i : Fin 7) : P.vertex ⟨i.val,by omega⟩=
    D.centralBoundary.vertex (P.rimIndex i) := by
  simp only [vertex,dite_eq_left i.isLt]

theorem vertex_x : P.vertex 7=P.x := by norm_num [vertex]
theorem vertex_y : P.vertex 8=P.y := by norm_num [vertex]

theorem vertex_injective : Function.Injective P.vertex := by
  intro a b hab
  by_cases ha : a.val<7
  · by_cases hb : b.val<7
    · simp only [vertex,dite_eq_left ha,dite_eq_left hb] at hab
      have he := D.centralBoundary.vertex.injective hab
      exact Fin.ext (congrArg (fun i : Fin D.centralBoundary.size => i.val) he)
    · have hb' : b=7 ∨ b=8 := by
        have hlt:=b.isLt
        rcases (show b.val=7 ∨ b.val=8 by omega) with he | he
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (Fin.ext he)
      have hvertex := P.vertex_rim ⟨a.val,ha⟩
      change P.vertex a = _ at hvertex
      rw [hvertex] at hab
      rcases hb' with rfl | rfl
      · rw [P.vertex_x] at hab
        exact (P.deep_ne_rim P.x_deep ⟨a.val,ha⟩ hab.symm).elim
      · rw [P.vertex_y] at hab
        exact (P.deep_ne_rim P.y_deep ⟨a.val,ha⟩ hab.symm).elim
  · by_cases hb : b.val<7
    · have ha' : a=7 ∨ a=8 := by
        have hlt:=a.isLt
        rcases (show a.val=7 ∨ a.val=8 by omega) with he | he
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (Fin.ext he)
      have hvertex := P.vertex_rim ⟨b.val,hb⟩
      change P.vertex b = _ at hvertex
      rw [hvertex] at hab
      rcases ha' with rfl | rfl
      · rw [P.vertex_x] at hab
        exact (P.deep_ne_rim P.x_deep ⟨b.val,hb⟩ hab).elim
      · rw [P.vertex_y] at hab
        exact (P.deep_ne_rim P.y_deep ⟨b.val,hb⟩ hab).elim
    · have ha' : a=7 ∨ a=8 := by
        have hlt:=a.isLt
        rcases (show a.val=7 ∨ a.val=8 by omega) with he | he
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (Fin.ext he)
      have hb' : b=7 ∨ b=8 := by
        have hlt:=b.isLt
        rcases (show b.val=7 ∨ b.val=8 by omega) with he | he
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (Fin.ext he)
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · exact (P.adjacent.1 (by simpa only [P.vertex_x,P.vertex_y] using hab)).elim
      · exact (P.adjacent.1 (by simpa only [P.vertex_x,P.vertex_y] using hab.symm)).elim
      · rfl

theorem vertex_mem (i : Fin 9) : P.vertex i∈D.centralBlock := by
  unfold vertex
  split_ifs
  · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
  · exact (Finset.mem_sdiff.mp P.x_deep).1
  · exact (Finset.mem_sdiff.mp P.y_deep).1

theorem vertex_image : Finset.univ.image P.vertex=D.centralBlock := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    exact P.vertex_mem i
  · intro hv
    by_cases hs : v∈shellSites D.center
    · have hm : v∈Finset.univ.image D.centralBoundary.vertex := by
        rw [D.centralBoundary.vertex_image]
        exact Finset.mem_inter.mpr ⟨hv,hs⟩
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hm
      let j : Fin 7:=Fin.cast P.rim i
      exact Finset.mem_image.mpr ⟨⟨j.val,by omega⟩,Finset.mem_univ _,
        (P.vertex_rim j).trans hi⟩
    · have hd : v∈D.centralDeep:=Finset.mem_sdiff.mpr ⟨hv,hs⟩
      rw [P.deep_pair] at hd
      rcases (show v=P.x ∨ v=P.y by simpa using hd) with rfl | rfl
      · exact Finset.mem_image.mpr ⟨7,Finset.mem_univ _,P.vertex_x⟩
      · exact Finset.mem_image.mpr ⟨8,Finset.mem_univ _,P.vertex_y⟩

def vertexEquiv : Fin 9≃↥D.centralBlock:=Equiv.ofBijective
  (fun i=>⟨P.vertex i,P.vertex_mem i⟩)
  ⟨by intro a b h;exact P.vertex_injective (congrArg Subtype.val h),by
    rintro ⟨v,hv⟩
    rw [←P.vertex_image] at hv
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hv
    exact ⟨i,Subtype.ext hi⟩⟩

def index (v : Fin D.m) (hv : v∈D.centralBlock) : Fin 9:=
  P.vertexEquiv.symm ⟨v,hv⟩

theorem vertex_index (v : Fin D.m) (hv : v∈D.centralBlock) : P.vertex (P.index v hv)=v :=
  congrArg Subtype.val (P.vertexEquiv.apply_symm_apply ⟨v,hv⟩)

def faceLabels (f : D.Face) : Finset (Fin 9) := Finset.univ.filter (fun i=>P.vertex i∈f.val)

theorem faceLabels_image (f : D.Face) (hf : f∈D.centralFaces) :
    (P.faceLabels f).image P.vertex=f.val := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  · intro hv
    let i:=P.index v ((D.mem_centralFaces f).mp hf hv)
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      P.vertex_index _ _⟩
    change P.vertex (P.index v _)∈f.val
    rwa [P.vertex_index]

theorem faceLabels_card (f : D.Face) (hf : f∈D.centralFaces) : (P.faceLabels f).card=3 := by
  have h:=congrArg Finset.card (P.faceLabels_image f hf)
  rwa [Finset.card_image_of_injective _ P.vertex_injective,f.card] at h

def collapse (i : Fin 9) : Fin 8 :=
  if h : i.val<7 then ⟨i.val,by omega⟩ else 7

def contractedFace (f : D.Face) : Finset (Fin 8) := (P.faceLabels f).image collapse

private theorem collapse_pair {a b : Fin 9} (h : collapse a=collapse b) :
    a=b ∨ (a=7 ∧ b=8) ∨ (a=8 ∧ b=7) := by
  have hn : ∀ a b : Fin 9,collapse a=collapse b →
      a=b ∨ (a=7 ∧ b=8) ∨ (a=8 ∧ b=7) := by native_decide
  exact hn a b h

theorem contractedFace_card (f : D.Face) (hf : f∈P.retained) : (P.contractedFace f).card=3 := by
  have hinj : Set.InjOn collapse (P.faceLabels f) := by
    intro a ha b hb he
    change a ∈ Finset.univ.filter (fun i => P.vertex i ∈ f.val) at ha
    change b ∈ Finset.univ.filter (fun i => P.vertex i ∈ f.val) at hb
    rcases collapse_pair he with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he
    · exact (P.retained_not_both f hf ⟨by
        simpa only [P.vertex_x] using (Finset.mem_filter.mp ha).2,by
        simpa only [P.vertex_y] using (Finset.mem_filter.mp hb).2⟩).elim
    · exact (P.retained_not_both f hf ⟨by
        simpa only [P.vertex_x] using (Finset.mem_filter.mp hb).2,by
        simpa only [P.vertex_y] using (Finset.mem_filter.mp ha).2⟩).elim
  rw [contractedFace,Finset.card_image_iff.mpr hinj]
  exact P.faceLabels_card f (Finset.mem_sdiff.mp hf).1

attribute [-instance] Classical.propDecidable in
private theorem collapsed_face_overlap :
    ∀ s∈(Finset.univ : Finset (Fin 9)).powersetCard 3,
    ∀ t∈(Finset.univ : Finset (Fin 9)).powersetCard 3,
      ¬(7∈s ∧ 8∈s) → ¬(7∈t ∧ 8∈t) → s.image collapse=t.image collapse →
      s=t ∨ ∃ a b : Fin 7,a≠b ∧
        ((s={7,⟨a.val,by omega⟩,⟨b.val,by omega⟩} ∧
          t={8,⟨a.val,by omega⟩,⟨b.val,by omega⟩}) ∨
         (s={8,⟨a.val,by omega⟩,⟨b.val,by omega⟩} ∧
          t={7,⟨a.val,by omega⟩,⟨b.val,by omega⟩})) := by native_decide

private theorem actual_adjacent (f : D.Face) {a b : Fin D.m}
    (hab : a≠b) (ha : a∈f.val) (hb : b∈f.val) : VoronoiAdjacent D.center a b :=
  ⟨hab,D.witness f,D.witness_nearest f ha,D.witness_nearest f hb⟩

private theorem four_clique_contradiction (f g : D.Face) (a b : Fin 7)
    (hab : a≠b)
    (hf : f.val={P.x,D.centralBoundary.vertex (P.rimIndex a),
      D.centralBoundary.vertex (P.rimIndex b)})
    (hg : g.val={P.y,D.centralBoundary.vertex (P.rimIndex a),
      D.centralBoundary.vertex (P.rimIndex b)}) : False := by
  let u:=D.centralBoundary.vertex (P.rimIndex a)
  let v:=D.centralBoundary.vertex (P.rimIndex b)
  have huv : u≠v := by
    intro he
    apply hab
    have h := D.centralBoundary.vertex.injective he
    exact Fin.ext (congrArg (fun i : Fin D.centralBoundary.size => i.val) h)
  have hxu : P.x≠u:=P.deep_ne_rim P.x_deep a
  have hxv : P.x≠v:=P.deep_ne_rim P.x_deep b
  have hyu : P.y≠u:=P.deep_ne_rim P.y_deep a
  have hyv : P.y≠v:=P.deep_ne_rim P.y_deep b
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover
    D.prepared.private_points P.adjacent
    (actual_adjacent f hxu (by rw [hf];simp) (by rw [hf];simp [u]))
    (actual_adjacent f hxv (by rw [hf];simp) (by rw [hf];simp [v]))
    (actual_adjacent g hyu (by rw [hg];simp) (by rw [hg];simp [u]))
    (actual_adjacent g hyv (by rw [hg];simp) (by rw [hg];simp [v]))
    (actual_adjacent f huv (by rw [hf];simp [u]) (by rw [hf];simp [v]))

/-- The no-four-clique theorem supplies the contraction link condition;
distinct original surviving faces remain distinct after X and Y merge. -/
theorem contractedFace_injective : Set.InjOn P.contractedFace P.retained := by
  intro f hf g hg he
  have hfs:=Finset.mem_sdiff.mp hf
  have hgs:=Finset.mem_sdiff.mp hg
  have hfn : ¬((7 : Fin 9)∈P.faceLabels f ∧ 8∈P.faceLabels f) := by
    simpa only [faceLabels,Finset.mem_filter,Finset.mem_univ,true_and,P.vertex_x,P.vertex_y]
      using P.retained_not_both f hf
  have hgn : ¬((7 : Fin 9)∈P.faceLabels g ∧ 8∈P.faceLabels g) := by
    simpa only [faceLabels,Finset.mem_filter,Finset.mem_univ,true_and,P.vertex_x,P.vertex_y]
      using P.retained_not_both g hg
  rcases collapsed_face_overlap (P.faceLabels f)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,P.faceLabels_card f hfs.1⟩)
    (P.faceLabels g)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,P.faceLabels_card g hgs.1⟩)
    hfn hgn he with heq | ⟨a,b,hab,hh⟩
  · apply Subtype.ext
    rw [←P.faceLabels_image f hfs.1,←P.faceLabels_image g hgs.1,heq]
  · rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply (P.four_clique_contradiction f g a b hab ?_ ?_).elim
      · rw [←P.faceLabels_image f hfs.1,ha]
        simp only [Finset.image_insert,Finset.image_singleton,P.vertex_x,P.vertex_rim]
      · rw [←P.faceLabels_image g hgs.1,hb]
        simp only [Finset.image_insert,Finset.image_singleton,P.vertex_y,P.vertex_rim]
    · apply (P.four_clique_contradiction g f a b hab ?_ ?_).elim
      · rw [←P.faceLabels_image g hgs.1,hb]
        simp only [Finset.image_insert,Finset.image_singleton,P.vertex_x,P.vertex_rim]
      · rw [←P.faceLabels_image f hfs.1,ha]
        simp only [Finset.image_insert,Finset.image_singleton,P.vertex_y,P.vertex_rim]

def contractedFaces : Finset (Finset (Fin 8)):=P.retained.image P.contractedFace

theorem contractedFaces_card : P.contractedFaces.card=7 := by
  rw [contractedFaces,Finset.card_image_iff.mpr P.contractedFace_injective,P.retained_card]

theorem common_shallow : D.commonNeighbors P.x P.y⊆D.centralShell := by
  intro z hz
  obtain ⟨hzx,hzy⟩:=Finset.mem_inter.mp hz
  have hQ:=D.deep_neighbors_central P.x_deep hzx
  refine Finset.mem_inter.mpr ⟨hQ,?_⟩
  by_contra hs
  have hd : z∈D.centralDeep:=Finset.mem_sdiff.mpr ⟨hQ,hs⟩
  rw [P.deep_pair] at hd
  rcases (show z=P.x ∨ z=P.y by simpa using hd) with he | he
  · exact self_not_neighbor D.center P.x (he ▸ hzx)
  · exact self_not_neighbor D.center P.y (he ▸ hzy)

theorem common_card : (D.commonNeighbors P.x P.y).card=2 :=
  D.commonNeighbors_card_two (D.centralDeep_inner P.x_deep) P.adjacent

include P in
theorem deep_shell_neighbors (z w : Fin D.m)
    (hz : z∈D.centralDeep) (hw : w∈D.centralDeep)
    (hzw : VoronoiAdjacent D.center z w) :
    D.deepShellNeighbors z=(neighbors D.center z).erase w := by
  have hpair : D.centralDeep={z,w} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      rcases (show u=z ∨ u=w by simpa using hu) with rfl | rfl <;> assumption
    · rw [P.deep]
      simp [hzw.1]
  ext u
  constructor
  · intro hu
    obtain ⟨hn,hs⟩:=Finset.mem_inter.mp hu
    refine Finset.mem_erase.mpr ⟨?_,hn⟩
    intro he
    exact (Finset.mem_sdiff.mp hw).2 (he ▸ (Finset.mem_inter.mp hs).2)
  · rintro hu
    obtain ⟨hne,hn⟩:=Finset.mem_erase.mp hu
    have hQ:=D.deep_neighbors_central hz hn
    refine Finset.mem_inter.mpr ⟨hn,Finset.mem_inter.mpr ⟨hQ,?_⟩⟩
    by_contra hs
    have hd : u∈D.centralDeep:=Finset.mem_sdiff.mpr ⟨hQ,hs⟩
    rw [hpair] at hd
    rcases (show u=z ∨ u=w by simpa using hd) with he | he
    · exact self_not_neighbor D.center z (he ▸ hn)
    · exact hne he

theorem shallow_union_card :
    (D.deepShellNeighbors P.x∪D.deepShellNeighbors P.y).card+4=D.degree P.x+D.degree P.y := by
  have hx : (D.deepShellNeighbors P.x).card+1=D.degree P.x := by
    rw [P.deep_shell_neighbors P.x P.y P.x_deep P.y_deep P.adjacent]
    exact Finset.card_erase_add_one (mem_neighbors.mpr P.adjacent)
  have hy : (D.deepShellNeighbors P.y).card+1=D.degree P.y := by
    rw [P.deep_shell_neighbors P.y P.x P.y_deep P.x_deep
      (voronoiDualGraph_symmetric D.center P.adjacent)]
    exact Finset.card_erase_add_one
      (mem_neighbors.mpr (voronoiDualGraph_symmetric D.center P.adjacent))
  have he : D.deepShellNeighbors P.x∩D.deepShellNeighbors P.y=D.commonNeighbors P.x P.y := by
    ext z
    constructor
    · rintro h
      obtain ⟨hx,hy⟩:=Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).1⟩
    · intro h
      have hs:=P.common_shallow h
      obtain ⟨hx,hy⟩:=Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx,hs⟩,Finset.mem_inter.mpr ⟨hy,hs⟩⟩
  have hc:=Finset.card_union_add_card_inter (D.deepShellNeighbors P.x) (D.deepShellNeighbors P.y)
  rw [he,P.common_card] at hc
  omega

theorem shallow_union_four : 4≤(D.deepShellNeighbors P.x∪D.deepShellNeighbors P.y).card := by
  have hx:=D.interior_degree_four P.x (D.centralDeep_inner P.x_deep)
  have hy:=D.interior_degree_four P.y (D.centralDeep_inner P.y_deep)
  have hc:=P.shallow_union_card
  change 4 ≤ D.degree P.x at hx
  change 4 ≤ D.degree P.y at hy
  omega

end Data
end
end DiskCovering.N23.Lower.Residual.B14DoubleCore
