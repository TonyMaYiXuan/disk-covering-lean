module

public import DiskCovering.N30.Lower.B18.K10.Stars.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCorners
open Root (upperRadius)
open DiskCovering.Geometry.Basic (length length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Radial.RadialNormalization
open B17.FullStars B17.FullStars.FullStarRates DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry
open scoped BigOperators Classical

theorem select_sum (s : Tile) (f : Site→ℝ) :
    (∑i:Interior,if Sum.inr i∈s then f (.inr i) else 0)=∑v∈s,if inside v=true then f v else 0:=by
  have same : (Finset.univ.filter (fun i : Interior=>Sum.inr i∈s)).image (Sum.inr : Interior→Site)=s.filter (fun v => inside v = true):=by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases v with o | i <;> simp [inside]
  rw [←Finset.sum_filter,←Finset.sum_filter,←same,Finset.sum_image (by
    intro i _ j _ eq;exact Sum.inr.inj eq)]

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "sq" => TwoEars.Fan.Zero.sideSq D
variable {S : Finset Tile} (A : Chart M T hb S)

theorem squared_symm (a b : Fin M.diagram.m) : sq a b=sq b a:=by unfold TwoEars.Fan.Zero.sideSq;rw [length_vsub_swap]
def bond (e : Tile) : ℝ:= (∑a∈e,∑b∈e,sq (I a) (I b))/2

theorem bond_pair (a b : Site) (ne : a≠b) : bond M T hb {a,b}=sq (I a) (I b):=by
  have self (v : Fin M.diagram.m) : sq v v=0:=by simp [TwoEars.Fan.Zero.sideSq,vsub,length,sqNorm]
  simp only [bond,Finset.sum_pair ne,self,zero_add,add_zero]
  rw [squared_symm M (I b) (I a)];ring

theorem corner_side (f : M.diagram.Face) (x y z : Fin M.diagram.m) (eq : f.val={x,y,z}) :
    B17.FullStars.FullStarLedger.side D x f=sq z y:=by
  have hit : x∈f.val:=by simp [eq]
  let g : IncidentFace M.diagram.center x:=⟨f,hit⟩
  have ends (i:Fin 2) : other g i=y ∨ other g i=z:=by
    have h:=other_mem g i
    change other g i∈f.val at h
    rw [eq] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton,other_ne g i,false_or] using h
  have base : oppositeLength g=length (vsub (M.diagram.center z) (M.diagram.center y)):=by
    rcases ends 0 with l|l <;> rcases ends 1 with r|r
    · exact ((other_distinct g) (l.trans r.symm)).elim
    · simpa only [oppositeLength,l,r] using length_vsub_swap (M.diagram.center y) (M.diagram.center z)
    · rw [oppositeLength,l,r]
    · exact ((other_distinct g) (l.trans r.symm)).elim
  rw [B17.FullStars.FullStarLedger.side,dite_eq_left hit]
  change (oppositeLength g/upperRadius)^2=(length (vsub (M.diagram.center z) (M.diagram.center y))/upperRadius)^2
  rw [base]

theorem opposite (t : ↥S) (v : Site) (mem : v∈t.val) :
    B17.FullStars.FullStarLedger.side D (I v) (A.face t)=bond M T hb (t.val.erase v):=by
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have card:=(A.face t).card
  rw [A.source,Finset.card_image_of_injective _ inj] at card
  have count : (t.val.erase v).card=2:=by rw [Finset.card_erase_of_mem mem,card]
  obtain ⟨x,y,ne,rest⟩:=Finset.card_eq_two.mp count
  have eq : (A.face t).val={I v,I x,I y}:=by
    rw [A.source,←Finset.insert_erase mem,rest]
    simp
  rw [corner_side M _ _ _ _ eq,rest,bond_pair M T hb x y ne,squared_symm M (I y) (I x)]

theorem turn (t : ↥S) (ret : 2≤rank t.val) (flux : ℝ) :
    B17.FullStars.FullStarAccount.turn M flux (A.face t)= -flux*∑v∈t.val,if inside v=true then 0 else angleAt (I v) (A.face t):=by
  let f:=A.face t
  have rankEq:=actual_rank M T hb A t
  have one : f∉layer D (Q D) 1:=fun h=>by
    have rank1:=(Finset.mem_filter.mp h).2; dsimp only [f] at rank1; omega
  have sec : sector D (Finset.univ\Q D) f=∑v∈t.val,if inside v=true then 0 else angleAt (I v) f:=by
    rw [sector_on]
    have eq : f.val∩(Finset.univ\Q D)=(t.val.filter (fun v=>inside v=false)).image I:=by
      ext x
      constructor
      · intro h
        obtain ⟨on,out⟩:=Finset.mem_inter.mp h
        rw [A.source] at on
        obtain ⟨v,m,rfl⟩:=Finset.mem_image.mp on
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,Bool.eq_false_iff.mpr
          (fun yes=>(Finset.mem_sdiff.mp out).2 ((interior M T hb v).mpr yes))⟩)
      · intro h
        obtain ⟨v,m,rfl⟩:=Finset.mem_image.mp h
        have mo:=Finset.mem_filter.mp m
        exact Finset.mem_inter.mpr ⟨(membership M T hb A t v).mpr mo.1,Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,fun h=>by have q:=(interior M T hb v).mp h;simp [q] at mo⟩⟩
    rw [eq,Finset.sum_image (fun _ _ _ _ e=>Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge e),Finset.sum_filter]
    apply Finset.sum_congr rfl;intro v _;cases inside v <;> simp
  rw [←sec,B17.FullStars.FullStarAccount.turn,ite_eq_right one,zero_sub]
  by_cases h:f∈layer D (Q D) 2
  · rw [ite_eq_left h,neg_mul]
  · have count : (f.val∩Q D).card=3:=by
      have no : (f.val∩Q D).card≠2:=fun x=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x⟩)
      have upper:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
      dsimp only [f] at no upper ⊢; omega
    have full : f.val∩Q D=f.val:=Finset.eq_of_subset_of_card_le (Finset.inter_subset_left) (by rw [count,f.card])
    have empty : f.val∩(Finset.univ\Q D)=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨v,w⟩:=Finset.mem_inter.mp hx
      have on : x∈f.val∩Q D:=full.symm ▸ v
      exact (Finset.mem_sdiff.mp w).2 (Finset.mem_inter.mp on).2
    dsimp only [f] at h
    simp [h,sector_on,empty]
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCorners
