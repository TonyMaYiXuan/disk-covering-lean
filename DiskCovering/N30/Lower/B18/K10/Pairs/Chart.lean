module

public import DiskCovering.N30.Lower.B18.K10.Pairs.Plan

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole

def rename (w : Word) : Site→Site
  | .inl j=>own («prefix» w (j.val+1))
  | .inr v=>.inr v
def actual (v : Site) := I (rename W v)
def layers := layer D (Q D) 3∪layer D (Q D) 2

theorem distinct : Disjoint (layer D (Q D) 3) (layer D (Q D) 2):=by
  apply Finset.disjoint_left.mpr
  intro f l r
  have h:=(Finset.mem_filter.mp l).2
  have k:=(Finset.mem_filter.mp r).2
  omega

theorem chart (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (size : (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.whole C).card=22) :
    ∃e : ↥(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.whole C)≃↥(layers M),∀i,(e i).val.val=i.val.image (actual M T hb):=by
  let J:=actual M T hb
  have center : C.image (Finset.image J)=(layer D (Q D) 3).image Subtype.val:=by
    rw [←Joined.B18Actual.TenJoined.total_center M T hb hm,src]
    apply Finset.image_congr
    intro t ht
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp ht
    rw [Finset.image_image,Finset.image_image]
    rfl
  let e:=((finCongr T.ten.symm).trans (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.rimEquiv M T.P T.whole))
  have rim (i : Fin 10) : (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.rim i).image J=(e i).val.val:=by
    have h:=rim_face M T.P T.ten T.whole (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1 hb T.x T.y i
    change _=(T.P.outsideFace (shellIdx M T.P T.ten i)).val
    rw [←h]
    simp only [DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.rim,rimRow,Finset.image_insert,Finset.image_singleton]
    have ir : i.val%18=i.val:=Nat.mod_eq_of_lt (by omega)
    simp [J,actual,rename,shell,own,ir]
  have rimset : (Finset.univ.image DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.rim).image (Finset.image J)=(layer D (Q D) 2).image Subtype.val:=by
    ext f
    constructor
    · intro h
      obtain ⟨_,hi,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hi
      rw [rim];exact Finset.mem_image_of_mem Subtype.val (e i).property
    · intro h
      obtain ⟨g,z,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨i,eq⟩:=e.surjective ⟨g,z⟩
      have same: (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.rim i).image J=g.val:=(rim i).trans (congrArg (fun u:↥(layer D (Q D) 2)=>u.val.val) eq)
      rw [←same];exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have same : (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.whole C).image (Finset.image J)=(layers M).image Subtype.val:=by
    rw [DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.whole,layers,Finset.image_union,Finset.image_union,center,rimset]
  let F:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.whole C
  let H:=layers M
  have land (i : ↥F) : ∃u:↥H,u.val.val=i.val.image J:=by
    have member:=Finset.mem_image_of_mem (Finset.image J) i.property
    rw [same] at member
    obtain ⟨u,hm,eq⟩:=Finset.mem_image.mp member
    exact ⟨⟨u,hm⟩,eq⟩
  choose g row using land
  have onto : Function.Surjective g:=by
    intro u
    have hit:=Finset.mem_image_of_mem Subtype.val u.property
    rw [←same] at hit
    obtain ⟨t,mem,img⟩:=Finset.mem_image.mp hit
    exact ⟨⟨t,mem⟩,Subtype.ext (Subtype.ext ((row ⟨t,mem⟩).trans img))⟩
  have two : (layer D (Q D) 2).card=10:=by
    have count:=Fintype.card_congr e
    simpa using count.symm
  have three:=(DiskCovering.N30.Lower.B18.TwoEars.ten_faces M T.P hm hb T.whole T.ten)
  have count : Fintype.card (↥F)=Fintype.card (↥H):=by
    simp only [Fintype.card_coe,F,H,layers,Finset.card_union_of_disjoint (distinct M),size,three,two]
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,count⟩),row⟩
end
end DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart
