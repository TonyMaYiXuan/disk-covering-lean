module

public import DiskCovering.N30.Lower.B17.OneDeep.TwelveStar
public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Nine
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {z : Fin D.m}

abbrev Star (z : Fin D.m) := IncidentFace D.center z
def core := layer D (Q D) 3
def rim := layer D (Q D) 2

theorem mem_core (f : D.Face) : f∈core D ↔ f.val⊆Q D := by
  simp only [core,layer,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro card
    exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [card,f.card]))
  · intro sub
    rw [Finset.inter_eq_left.mpr sub,f.card]

theorem star_inside (dz : z∈deepSites D.center) (f : Star D z) : f.val∈core D := by
  have inner:=Classification.OwnerTriangle.star_central D dz (show f.val∈B16.StarFaceGeometry.star D.center z from (mem_star _ _).mpr f.property)
  have dis:=(Finset.mem_filter.mp inner).2
  exact (mem_core D _).mpr (fun v hv=>mem_interiorSites.mpr (Finset.disjoint_left.mp dis hv))

def Across (f : Star D z) (g : D.Face) : Prop :=
  g≠f.val ∧ other f 0∈g.val ∧ other f 1∈g.val

theorem exists_across (dz : z∈deepSites D.center) (f : Star D z) : ∃ g,Across D f g := by
  have sub:=(mem_core D _).mp (star_inside D dz f)
  exact interior_edge_second_face D.normalizedCover (mem_interiorSites.mp (sub (other_mem f 0)))
    f.val (other_mem f 0) (other_mem f 1) (other_distinct f)

def mate (dz : z∈deepSites D.center) (f : Star D z) : D.Face :=
  if h : ∃ g,Across D f g ∧ g∈core D then h.choose else (exists_across D dz f).choose

theorem across_mate (dz : z∈deepSites D.center) (f : Star D z) : Across D f (mate D dz f) := by
  unfold mate
  split
  next h => exact h.choose_spec.1
  next => exact (exists_across D dz f).choose_spec

theorem prefer_core (dz : z∈deepSites D.center) {f : Star D z}
    (h : ∃ g,Across D f g ∧ g∈core D) : mate D dz f∈core D := by
  rw [mate,dite_eq_left h]
  exact h.choose_spec.2

theorem off_star (dz : z∈deepSites D.center) (f : Star D z) : z∉(mate D dz f).val := by
  intro hz
  obtain ⟨ne,a,b⟩:=across_mate D dz f
  apply ne
  exact Subtype.ext ((face_vertices_of_three D.normalizedCover _ (other_ne f 0).symm (other_ne f 1).symm
    (other_distinct f) hz a b).trans (face_eq f).symm)

theorem mate_domain (dz : z∈deepSites D.center) (f : Star D z) : mate D dz f∈core D ∨ mate D dz f∈rim D := by
  by_cases h : mate D dz f∈core D
  · exact Or.inl h
  let g:=mate D dz f
  obtain ⟨_,a,b⟩:=across_mate D dz f
  have sub:=(mem_core D _).mp (star_inside D dz f)
  have A : other f 0∈g.val∩Q D:=Finset.mem_inter.mpr ⟨a,sub (other_mem f 0)⟩
  have B : other f 1∈g.val∩Q D:=Finset.mem_inter.mpr ⟨b,sub (other_mem f 1)⟩
  have two:=Finset.one_lt_card.mpr ⟨_,A,_,B,other_distinct f⟩
  have top:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=g.val) (s₂:=Q D))).trans g.card.le
  have ne : (g.val∩Q D).card≠3:=fun e=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only [g] at two top ne; omega⟩)

private theorem missing_neighbor (g : D.Face) : ∃ v∈g.val,¬VoronoiAdjacent D.center z v := by
  by_contra! all
  let p:=g.labels
  have leg (a b : Fin 3) (ne : a≠b) : VoronoiAdjacent D.center (p a) (p b):=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover g (g.labels.injective.ne ne) (g.labels_mem a) (g.labels_mem b)
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
    (all _ (g.labels_mem 0)) (all _ (g.labels_mem 1)) (all _ (g.labels_mem 2))
    (leg 0 1 (by decide)) (leg 0 2 (by decide)) (leg 1 2 (by decide))

theorem mate_injective (dz : z∈deepSites D.center) : Function.Injective (mate D dz) := by
  intro f h eq
  let g:=mate D dz f
  obtain ⟨v,vm,na⟩:=missing_neighbor D (z:=z) g
  have ident (t : Star D z) (ag : Across D t g) : t.val.val=insert z (g.val.erase v) := by
    have edge (j : Fin 2) : VoronoiAdjacent D.center z (other t j):=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover t.val (other_ne t j).symm t.property (other_mem t j)
    have a : other t 0≠v:=fun e=>na (e ▸ edge 0)
    have b : other t 1≠v:=fun e=>na (e ▸ edge 1)
    have subset : ({other t 0,other t 1} : Finset _)⊆g.val.erase v:=by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|last
      · exact Finset.mem_erase.mpr ⟨a,ag.2.1⟩
      rw [Finset.mem_singleton.mp last]
      exact Finset.mem_erase.mpr ⟨b,ag.2.2⟩
    have count:=Finset.card_erase_add_one vm
    have pair:=Finset.eq_of_subset_of_card_le subset (by rw [Finset.card_pair (other_distinct t)];have hh:=g.card;omega)
    rw [face_eq,pair]
  apply Subtype.ext
  apply Subtype.ext
  have eq' : mate D dz h=g:=eq.symm
  exact (ident f (across_mate D dz f)).trans (ident h (eq' ▸ across_mate D dz h)).symm

private theorem across_of_no_z (f : Star D z) (g : D.Face) (zg : z∉g.val)
    (a b : Fin D.m) (ne : a≠b) (af : a∈f.val.val) (bf : b∈f.val.val)
    (ag : a∈g.val) (bg : b∈g.val) : Across D f g := by
  have one (v : Fin D.m) (ff : v∈f.val.val) (gg : v∈g.val) : v=other f 0 ∨ v=other f 1 := by
    rw [face_eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ff
    exact ff.resolve_left (fun e=>zg (e ▸ gg))
  refine ⟨fun e=>zg (e.symm ▸ f.property),?_⟩
  rcases one a af ag with a0|a1 <;> rcases one b bf bg with b0|b1
  · exact (ne (a0.trans b0.symm)).elim
  · exact ⟨a0 ▸ ag,b1 ▸ bg⟩
  · exact ⟨b0 ▸ bg,a1 ▸ ag⟩
  · exact (ne (a1.trans b1.symm)).elim

variable {ρ : ℝ} (M : StrictModel ρ)
theorem internal_pair_of_degree {z : Fin M.diagram.m} (dz : z∈deepSites M.diagram.center)
    (full : originalBlock M.root=interiorSites M.diagram.center)
    (count : (core M.diagram).card=12) (lo : 0<(neighbors M.diagram.center z).card)
    (hi : (neighbors M.diagram.center z).card<12) :
    ∃ f : Star M.diagram z,mate M.diagram dz f∈core M.diagram := by
  let D:=M.diagram
  have card := star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1)
  dsimp only [D] at card
  obtain ⟨base,hit⟩:=Finset.card_pos.mp (show 0<(B16.StarFaceGeometry.star D.center z).card by dsimp only [D]; omega)
  let f : Star D z:=⟨base,(mem_star _ _).mp hit⟩
  have deep : deepSites D.center⊆originalBlock M.root:=by rw [full];exact Finset.sdiff_subset
  have sites : 3≤(originalBlock M.root).card:=by
    have sub : f.val.val⊆originalBlock M.root:=by rw [full];exact (mem_core D _).mp (star_inside D dz f)
    simpa only [f.val.card] using Finset.card_le_card sub
  by_contra! none
  have stable : ∀ h : D.Face,h.val⊆originalBlock M.root →
      ∀ k : D.Face,k.val⊆originalBlock M.root → ∀ a b : Fin D.m,a≠b →
        a∈h.val → b∈h.val → a∈k.val → b∈k.val → z∈h.val → z∈k.val := by
      intro h hQ k kQ a b ne ah bh ak bk zh
      by_contra zk
      let t : Star D z:=⟨h,zh⟩
      have hkQ : k.val⊆Q D:=fun v hv=>by change v∈interiorSites M.diagram.center; rw [←full]; exact kQ hv
      exact none t (prefer_core D dz ⟨k,across_of_no_z D t k zk a b ne ah bh ak bk,
        (mem_core D _).mpr hkQ⟩)
  have incl : core D⊆B16.StarFaceGeometry.star D.center z:=by
    intro g hg
    apply (mem_star _ _).mpr
    exact DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation.all_faces D.normalizedCover M.root M.deep deep sites
      (fun h=>z∈h.val) stable base g (full.symm ▸ (mem_core D _).mp (star_inside D dz f))
      (full.symm ▸ (mem_core D _).mp hg) f.property
  have impossible:=Finset.card_le_card incl
  dsimp only [D] at impossible
  omega

end
end DiskCovering.N30.Lower.B17.OneDeep.Nine
