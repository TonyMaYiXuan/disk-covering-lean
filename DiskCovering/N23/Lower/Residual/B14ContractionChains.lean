module

public import DiskCovering.N23.Lower.Residual.DeepEdgeIncidence

@[expose] public section

/-! Original-face binding for the deep-edge chain contraction. All
incidence slots are reconstructed from the actual central faces. The
independence and XY-triangle closure hypotheses of the algebraic kernel
are proved from the original Voronoi free-edge and three-cycle theorems.
-/
namespace DiskCovering.N23.Lower.Residual.B14DoubleCore.Data

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.DeepEdgeContraction
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.B14DoubleCore.Data D)

abbrev OriginalFace (_P : DiskCovering.N23.Lower.Residual.B14DoubleCore.Data D):=↥D.centralFaces

def slot (f : P.OriginalFace) : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Triangle:=
  ⟨P.faceLabels f.val,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,P.faceLabels_card f.val f.property⟩⟩

theorem slot_image (f : P.OriginalFace) : (P.slot f).val.image P.vertex=f.val.val:=
  P.faceLabels_image f.val f.property

theorem slot_injective : Function.Injective P.slot := by
  intro f g h
  have hv:=congrArg (fun t : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Triangle=>t.val.image P.vertex) h
  rw [P.slot_image,P.slot_image] at hv
  exact Subtype.ext (Subtype.ext hv)

def slots : Finset DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Triangle:=Finset.univ.image P.slot

theorem mem_slots (t : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Triangle) :
    t∈P.slots ↔ ∃ f : P.OriginalFace,P.slot f=t := by
  simp only [slots,Finset.mem_image,Finset.mem_univ,true_and]

theorem subset_slot (e : Finset (Fin 9)) (f : P.OriginalFace) :
    e⊆(P.slot f).val ↔ e.image P.vertex⊆f.val.val := by
  constructor
  · intro h v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (h hi)).2
  · intro h i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_image_of_mem _ hi)⟩

theorem slots_free (S : Finset DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Triangle) (hS : S⊆P.slots)
    (hne : S.Nonempty) :
    ∃ e : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Edge,(S.filter (fun t=>e.val⊆t.val)).card=1 := by
  let T : Finset P.OriginalFace:=Finset.univ.filter (fun f=>P.slot f∈S)
  let A : Finset D.Face:=T.image Subtype.val
  have hT : T.Nonempty := by
    obtain ⟨t,ht⟩:=hne
    obtain ⟨f,hf⟩:=(P.mem_slots t).mp (hS ht)
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf.symm ▸ ht⟩⟩
  obtain ⟨e,he⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.free_edge D.normalizedCover A (hT.image _)
  obtain ⟨f,hf⟩:=Finset.card_pos.mp
    (show 0<(A.filter (fun f=>DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e)).card by omega)
  have hfm:=Finset.mem_filter.mp hf
  obtain ⟨f₀,hf₀,rfl⟩:=Finset.mem_image.mp hfm.1
  have hep:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f₀.val e).mp hfm.2
  have haQ: e.src∈D.centralBlock:=(D.mem_centralFaces f₀.val).mp f₀.property hep.1
  have hbQ: e.dst∈D.centralBlock:=(D.mem_centralFaces f₀.val).mp f₀.property hep.2
  let a:=P.index e.src haQ
  let b:=P.index e.dst hbQ
  have hab : a≠b := by
    intro h
    have hh:=congrArg P.vertex h
    exact e.src_ne_dst (by simpa only [a,b,P.vertex_index] using hh)
  let d : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Edge:=⟨{a,b},Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by simp [hab]⟩⟩
  have hdimage : d.val.image P.vertex=e.val := by
    simp only [d,Finset.image_insert,Finset.image_singleton,a,b,P.vertex_index]
    exact e.val_eq.symm
  have hd (g : P.OriginalFace) : d.val⊆(P.slot g).val ↔ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch g.val e := by
    rw [P.subset_slot,hdimage]
    rfl
  have hfilterActual :
      (T.filter (fun g=>d.val⊆(P.slot g).val)).image Subtype.val=
        A.filter (fun g=>DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch g e) := by
    ext g
    simp only [Finset.mem_image,Finset.mem_filter,A,hd]
    aesop
  have hfilterSlots :
      (T.filter (fun g=>d.val⊆(P.slot g).val)).image P.slot=
        S.filter (fun t=>d.val⊆t.val) := by
    ext t
    constructor
    · rintro ht
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp ht
      obtain ⟨hg,hdg⟩:=Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).2,hdg⟩
    · intro ht
      obtain ⟨ht,hdt⟩:=Finset.mem_filter.mp ht
      obtain ⟨g,hg⟩:=(P.mem_slots t).mp (hS ht)
      refine Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg.symm ▸ ht⟩,hg.symm ▸ hdt⟩,hg⟩
  refine ⟨d,?_⟩
  have hca:=congrArg Finset.card hfilterActual
  have hcs:=congrArg Finset.card hfilterSlots
  rw [Finset.card_image_of_injective _ Subtype.val_injective,he] at hca
  rw [Finset.card_image_of_injective _ P.slot_injective,hca] at hcs
  exact hcs.symm

theorem slots_independent : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Independent P.slots:=
  DiskCovering.N23.Lower.Residual.DeepEdgeContraction.independent_of_free P.slots P.slots_free

private theorem hasEdge_adjacent {a b : Fin 9} (hab : a≠b)
    (h : ∃ t∈P.slots,({a,b} : Finset (Fin 9))⊆t.val) :
    VoronoiAdjacent D.center (P.vertex a) (P.vertex b) := by
  obtain ⟨t,ht,ha⟩:=h
  obtain ⟨f,hf⟩:=(P.mem_slots t).mp ht
  have hsub : ({a,b} : Finset (Fin 9)).image P.vertex⊆f.val.val:=
    (P.subset_slot _ f).mp (hf.symm ▸ ha)
  refine ⟨P.vertex_injective.ne hab,D.witness f.val,
    D.witness_nearest f.val (hsub (by simp)),D.witness_nearest f.val (hsub (by simp))⟩

theorem slots_clique (i : Fin 7)
    (hx : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.HasEdge P.slots (rootEdge i))
    (hy : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.HasEdge P.slots (otherEdge i)) : rootTriangle i∈P.slots := by
  have h7 : (7 : Fin 9)≠DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i:=by intro h;have:=congrArg Fin.val h;dsimp [DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim] at this;omega
  have h8 : (8 : Fin 9)≠DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i:=by intro h;have:=congrArg Fin.val h;dsimp [DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim] at this;omega
  have hxz:=P.hasEdge_adjacent h7 hx
  have hyz:=P.hasEdge_adjacent h8 hy
  rw [P.vertex_x] at hxz
  rw [P.vertex_y] at hyz
  obtain ⟨f,hf⟩:=D.three_cycle_is_face P.adjacent hyz
    (voronoiDualGraph_symmetric D.center hxz)
  have hQ : f.val⊆D.centralBlock := by
    rw [hf]
    intro z hz
    rcases (show z=P.x ∨ z=P.y ∨ z=P.vertex (DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i) by simpa using hz) with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp P.x_deep).1
    · exact (Finset.mem_sdiff.mp P.y_deep).1
    · exact P.vertex_mem _
  let g : P.OriginalFace:=⟨f,(D.mem_centralFaces f).mpr hQ⟩
  apply (P.mem_slots _).mpr
  refine ⟨g,Subtype.ext ?_⟩
  apply Finset.image_injective P.vertex_injective
  rw [P.slot_image]
  simp only [rootTriangle,Finset.image_insert,Finset.image_singleton,P.vertex_x,P.vertex_y]
  exact hf

/-- The chain-independence statement for this actual contracted central
disk has no remaining free-edge, no-separating-cycle or catalogue premise. -/
theorem actual_contracted_independent (c : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Triangle→K)
    (hsupport : ∀ t,t∉P.slots → c t=0)
    (hs : ∀ t,¬surviving t → c t=0)
    (hc : ∀ e : SmallEdge,smallBoundary c e.val=0) : ∀ t,c t=0 :=
  DiskCovering.N23.Lower.Residual.DeepEdgeContraction.contracted_independent P.slots P.slots_independent P.slots_clique
    c hsupport hs hc

theorem slots_pair_le_two (e : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Edge) :
    (P.slots.filter (fun t=>e.val⊆t.val)).card≤2 := by
  obtain ⟨a,b,hab,he⟩:=Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2
  let T : Finset P.OriginalFace:=Finset.univ.filter (fun f=>e.val⊆(P.slot f).val)
  have himageSlots : T.image P.slot=P.slots.filter (fun t=>e.val⊆t.val) := by
    ext t
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,T,P.mem_slots]
    aesop
  have himageActual : T.image Subtype.val=
      DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center D.centralBlock (P.vertex a) (P.vertex b) := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
      have hs:=(P.subset_slot e.val g).mp (Finset.mem_filter.mp hg).2
      rw [he,Finset.image_insert,Finset.image_singleton] at hs
      exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
        ⟨(D.mem_centralFaces g.val).mp g.property,hs (by simp),hs (by simp)⟩
    · intro hf
      obtain ⟨hQ,ha,hb⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mp hf
      let g : P.OriginalFace:=⟨f,(D.mem_centralFaces f).mpr hQ⟩
      refine Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      apply (P.subset_slot e.val g).mpr
      rw [he,Finset.image_insert,Finset.image_singleton]
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro ha hb
  have hcS:=congrArg Finset.card himageSlots
  have hcA:=congrArg Finset.card himageActual
  rw [Finset.card_image_of_injective _ P.slot_injective] at hcS
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcA
  rw [←hcS,hcA]
  exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two D.normalizedCover D.centralBlock
    (P.vertex_injective.ne hab)

theorem actual_contracted_free (S : Finset P.OriginalFace)
    (hS : ∀ f∈S,f.val∈P.retained) (hne : S.Nonempty) :
    ∃ e : SmallEdge,
      (S.filter (fun f=>e.val⊆(P.slot f).val.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse)).card=1 := by
  let T:=S.image P.slot
  have hT : T⊆DiskCovering.N23.Lower.Residual.DeepEdgeContraction.retained P.slots := by
    intro t ht
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
    refine Finset.mem_filter.mpr ⟨(P.mem_slots _).mpr ⟨f,rfl⟩,?_⟩
    change ¬((7 : Fin 9)∈P.faceLabels f.val ∧ 8∈P.faceLabels f.val)
    simpa only [faceLabels,Finset.mem_filter,Finset.mem_univ,true_and,P.vertex_x,P.vertex_y]
      using P.retained_not_both f.val (hS f hf)
  obtain ⟨e,he⟩:=DiskCovering.N23.Lower.Residual.DeepEdgeContraction.contracted_free P.slots P.slots_independent
    P.slots_pair_le_two P.slots_clique T hT (hne.image _)
  have him :
      (S.filter (fun f=>e.val⊆(P.slot f).val.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse)).image P.slot=
        T.filter (fun t=>e.val⊆t.val.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse) := by
    ext t
    constructor
    · intro ht
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hfS,hfe⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f,hfS,rfl⟩,hfe⟩
    · intro ht
      obtain ⟨htT,hte⟩ := Finset.mem_filter.mp ht
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp htT
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hte⟩,rfl⟩
  have hc:=congrArg Finset.card him
  rw [Finset.card_image_of_injective _ P.slot_injective,he] at hc
  exact ⟨e,hc⟩

end
end DiskCovering.N23.Lower.Residual.B14DoubleCore.Data
