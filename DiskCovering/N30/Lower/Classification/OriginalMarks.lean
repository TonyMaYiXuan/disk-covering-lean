module

public import DiskCovering.N30.Lower.Classification.OriginalShape
public import DiskCovering.N30.Lower.B18.OriginalEarsTwo
public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Core
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OriginalMarks
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root))

/-- Owners in boundary order, shell in the directed block order, followed by
the deep and exterior labels of the original triangulation. -/
abbrev Role := Fin M.diagram.B ⊕ (Fin P.size ⊕
  (Fin (deepSites M.diagram.center).card ⊕ Fin (DiskCovering.N30.Lower.Classification.ShortCaps.annex M).card))

def site : Role M P → Fin M.diagram.m
  | .inl i => M.diagram.boundary.owner i
  | .inr (.inl i) => P.vertex i
  | .inr (.inr (.inl i)) => ((deepSites M.diagram.center).equivFin.symm i).val
  | .inr (.inr (.inr i)) => ((DiskCovering.N30.Lower.Classification.ShortCaps.annex M).equivFin.symm i).val

theorem bijective (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P) : Function.Bijective (site M P) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro x
    by_cases ho : x∈unitBoundaryCells M.diagram.center
    · obtain ⟨i,hi⟩:=(M.diagram.boundary.owner_range x).mp ho
      exact ⟨.inl i,hi⟩
    have hi:=mem_interiorSites.mpr ho
    by_cases block : x∈originalBlock M.root
    · by_cases shell : x∈shellSites M.diagram.center
      · have hit:=Finset.mem_inter.mpr ⟨block,shell⟩
        rw [←P.vertex_image] at hit
        obtain ⟨i,_,eq⟩:=Finset.mem_image.mp hit
        exact ⟨.inr (.inl i),eq⟩
      · let v : ↥(deepSites M.diagram.center):=⟨x,Finset.mem_sdiff.mpr ⟨hi,shell⟩⟩
        exact ⟨.inr (.inr (.inl ((deepSites M.diagram.center).equivFin v))),
          congrArg Subtype.val ((deepSites M.diagram.center).equivFin.symm_apply_apply v)⟩
    · let v : ↥(DiskCovering.N30.Lower.Classification.ShortCaps.annex M):=⟨x,Finset.mem_sdiff.mpr ⟨hi,block⟩⟩
      exact ⟨.inr (.inr (.inr ((DiskCovering.N30.Lower.Classification.ShortCaps.annex M).equivFin v))),
        congrArg Subtype.val ((DiskCovering.N30.Lower.Classification.ShortCaps.annex M).equivFin.symm_apply_apply v)⟩
  · simp only [Role,Fintype.card_sum,Fintype.card_fin]
    have total:=S.total
    omega

def numbering (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P) : Role M P ≃ Fin M.diagram.m :=
  Equiv.ofBijective _ (bijective M P S)

def mark (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P) (f : M.diagram.Face) : Finset (Role M P) :=
  f.val.image (numbering M P S).symm

theorem decode (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P) (f : M.diagram.Face) :
    (mark M P S f).image (site M P)=f.val := by
  change (f.val.image (numbering M P S).symm).image (numbering M P S)=f.val
  ext x
  simp

theorem no_duplicate_face (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P) : Function.Injective (mark M P S) := by
  intro f g same
  exact Subtype.ext (by rw [←decode M P S f,←decode M P S g,same])

theorem all_faces (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P) :
    (Finset.univ.image (mark M P S)).card+M.diagram.B+2=2*M.diagram.m := by
  rw [Finset.card_image_of_injective _ (no_duplicate_face M P S),Finset.card_univ]
  rw [show Fintype.card M.diagram.Face=M.diagram.faces.card from Fintype.card_coe _]
  exact (diagram_faces M.diagram).2

def ring (i : Fin P.size) : Fin M.diagram.B :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex M.diagram.boundary P i

theorem outside_mark (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P) (i : Fin P.size) :
    mark M P S (P.outsideFace i) =
      {.inr (.inl i),.inr (.inl (finRotate P.size i)),.inl (ring M P i)} := by
  apply Finset.image_injective (bijective M P S).1
  rw [decode,P.outside_vertices]
  simp [site,ring,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]

private theorem leaf_no_ear (hm : M.diagram.m≤30) (hb : M.diagram.B=16)
    (hl : (DiskCovering.N30.Lower.Classification.ShortCaps.annex M).card=1) : ears M.diagram=0 := by
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<(DiskCovering.N30.Lower.Classification.ShortCaps.annex M).card by omega)
  obtain ⟨p,_,L⟩:=(DiskCovering.N30.Lower.Classification.ShortCaps.block_tree_sixteen M hb hm).2 x hx
  have none:=(ShortCaps.LeafEar.sixteen_leaf M.diagram L hb hm
    (M.diagram.rho_lt.trans radius_lt_upperRadius)).2.1
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f inLayer
  exact none f ((pure_iff M.diagram f).mpr inLayer)

/-- The counted mother, complete raw ring and the actual marked triangulation
of each remaining cover all use the same original sites and the same block. -/
structure Marked (P : Data M.diagram.center (originalBlock M.root)) : Prop where
  shape : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P
  annex : (DiskCovering.N30.Lower.Classification.ShortCaps.annex M).card≤1
  owner16 : M.diagram.B=16 → 10≤P.size ∧ P.size≤13 ∧
    ((DiskCovering.N30.Lower.Classification.ShortCaps.annex M).card=1 → P.size≤12 ∧ ears M.diagram=0)
  owner17 : M.diagram.B=17 → 9≤P.size ∧ P.size≤12 ∧
    ((DiskCovering.N30.Lower.Classification.ShortCaps.annex M).card=1 → P.size≤11)
  ear16 : M.diagram.B=16 → ears M.diagram≤1
  ear17 : M.diagram.B=17 → ears M.diagram≤2
  independent18 : M.diagram.B=18 → DiskCovering.N30.Lower.Classification.ShortCaps.MixedSpan M.diagram ∧ B18.OriginalEars.Independent M.diagram
  ear18 : M.diagram.B=18 → ears M.diagram≤2
  labels : Function.Bijective (site M P)
  faces : (Finset.univ.image (mark M P shape)).card+M.diagram.B+2=2*M.diagram.m
  outside : ∀ i : Fin P.size,mark M P shape (P.outsideFace i)=
    {.inr (.inl i),.inr (.inl (finRotate P.size i)),.inl (ring M P i)}

theorem physical (hm : M.diagram.m=30) (hb : 16≤M.diagram.B ∧ M.diagram.B≤18) :
    ∃ P,Marked M P := by
  obtain ⟨P,S⟩:=DiskCovering.N30.Lower.Classification.OriginalShape.exists_shape M hm.le (by omega) hb.2
  obtain ⟨ann,_,_⟩:=DiskCovering.N30.Lower.Classification.ShortCaps.upper_owner_block_tree M hb hm.le
  have pos:=S.deep_pos
  have size:=S.total
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  refine ⟨P,S,ann,?_,?_,fun h=>DiskCovering.N30.Lower.Classification.OriginalEarPrice.sixteen_at_most_one M.diagram M.root hm.le h hU,
    fun h=>DiskCovering.N30.Lower.Classification.OriginalEarPrice.seventeen_at_most_two M.diagram M.root hm.le h hU,
    B18.OriginalEars.independent_only M hm,B18.OriginalEars.at_most_two M hm,bijective M P S,all_faces M P S,outside_mark M P S⟩
  · intro b
    refine ⟨S.small_owners b.le,by omega,fun h=>⟨by omega,leaf_no_ear M hm.le b h⟩⟩
  · intro b
    exact ⟨S.lower,by omega,by intro h;omega⟩

end
end DiskCovering.N30.Lower.Classification.OriginalMarks
