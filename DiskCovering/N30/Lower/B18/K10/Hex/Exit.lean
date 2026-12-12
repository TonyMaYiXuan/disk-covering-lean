module

public import DiskCovering.N30.Lower.B18.K10.Hex.Account

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexExit
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexPlan Separator.B18Actual.TenSeparatorSides
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "H" => Pairs.B18Actual.TenPairChart.layers M
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem bound (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (ok : «matches» C=true) : (∑f∈H,Pairs.B18Actual.TenPairGeometry.cost D (Pairs.B18Actual.TenPairExit.feeAt M T 0 0) f)≤(ceiling C:ℝ):=by
  let F:=Pairs.B18Actual.TenPairPlan.whole C;let R:=DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation.mesh C;let E:=selected C
  let g:=Pairs.B18Actual.TenPairGeometry.cost D (Pairs.B18Actual.TenPairExit.feeAt M T 0 0)
  let A:=faceAt M T hb hm C src
  obtain ⟨parts,_⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨validShape,pure⟩:=Bool.and_eq_true_iff.mp parts
  obtain ⟨base,orientation⟩:=Bool.and_eq_true_iff.mp validShape
  obtain ⟨conf,shape⟩:=Bool.and_eq_true_iff.mp base
  obtain ⟨size,inj,bd,full⟩:=of_decide_eq_true conf
  obtain ⟨e,original⟩:=Pairs.B18Actual.TenPairChart.chart M T hb hm C src size
  have sub:E⊆R:=Finset.filter_subset _ _
  have polygon:=DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation.hex M T hb hm C src R E orientation sub (q C) inj bd
  rw [←DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexAccount.coverage M T hb C ok] at polygon
  let ar (t:Tile):ℝ:=if ht:t∈F then area (e ⟨t,ht⟩).val upperRadius else 0
  have confR:=orientation
  simp only [DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation.valid,Bool.and_eq_true,decide_eq_true_eq,Finset.checkAll_eq_true] at confR
  have rows:=confR.1.2
  have land {u:Tri} (hu:u∈E):labels u∈F:=by
    have him:=Finset.mem_image_of_mem labels hu
    rw [full] at him
    exact (Finset.mem_filter.mp him).1
  have originalCap (u:Tri) (hu:u∈E) : ar (labels u)=area (A u) upperRadius:=by
    have has:labels u∈C:=confR.1.1.1 ▸ Finset.mem_image_of_mem labels (sub hu)
    have actual:=faceAt_eq M T hb hm C src u (Finset.mem_union_left _ has)
    have raw:=original (⟨labels u,land hu⟩:↥F)
    have same:(labels u).image J=(labels u).image I:=by
      apply Finset.image_congr
      intro v hv
      have within:inside v=true:=(Finset.checkAll_eq_true _ _).mp
        ((Finset.checkAll_eq_true _ _).mp pure u hu) v hv
      rcases v with v|v
      · contradiction
      · rfl
    rw [same,←actual] at raw
    have eq:(e ⟨labels u,land hu⟩).val=A u:=Subtype.ext raw
    simp [ar,land hu,eq]
  have unique:Set.InjOn labels E:=fun u hu v hv eq=>(rows u (sub hu)).2 v (sub hv) eq
  have charge:(∑i:↥F,if marked i.val then area (e i).val upperRadius else 0)=∑u∈E,area (A u) upperRadius:=by
    calc _=(∑i:↥F,if marked i.val then ar i.val else 0):=by
            apply Finset.sum_congr rfl;intro i _;simp [ar,i.property]
      _=(∑t∈F,if marked t then ar t else 0):=Finset.sum_coe_sort F (fun t=>if marked t then ar t else 0)
      _=(∑t∈E.image labels,ar t):=by rw [full,Finset.sum_filter]
      _=∑u∈E,area (A u) upperRadius:=by rw [Finset.sum_image unique];exact Finset.sum_congr rfl originalCap
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ : Finset ↥F))=>
    DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexAccount.local_face M T hb C i.val (e i).val (original i) ((Finset.checkAll_eq_true _ _).mp shape i.val i.property))
  have clear:(∑i:↥F,Four.B18Actual.TenFourGeometry.taxes M T hb F (give C F) i.val)=0:=
    (Finset.sum_coe_sort F (Four.B18Actual.TenFourGeometry.taxes M T hb F (give C F))).trans (Four.B18Actual.TenFourGeometry.canceled_for M T hb F (give C F))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,e.sum_comp (fun f=>g f.val),clear,
    add_zero,charge] at sum
  have sq:(∑i:↥F,DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexAccount.expense M T hb C i.val)=∑t∈F,DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexAccount.expense M T hb C t:=
    Finset.sum_coe_sort F (DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexAccount.expense M T hb C)
  rw [sq] at sum
  have cap:(∑i:↥F,(DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs.price (recipe C F i.val):ℝ))=(ceiling C:ℝ):=by
    rw [Finset.sum_coe_sort F (fun t=>(DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs.price (recipe C F t):ℝ))]
    simp only [ceiling,F,Rat.cast_sum]
  rw [cap] at sum
  rw [Finset.sum_coe_sort H g] at sum
  linarith only [sum,polygon]

include hb in
theorem necessary (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (a:T.a=2) (b:T.b=2) (on:c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b) : Degrees.B18Actual.TenDegreeScore.score W<need (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c):=by
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  rw [a,b] at on
  obtain ⟨ok,small⟩:=Bool.and_eq_true_iff.mp ((Finset.checkAll_eq_true _ _).mp complete c on)
  have estimate:=bound M T hb hm C src ok
  rw [Pairs.B18Actual.TenPairExit.account_at] at estimate
  have small' : ceiling C<Four.B18Actual.TenFourPlan.floor+(need C:ℚ)/10000:=of_decide_eq_true small
  have n : (ceiling C:ℝ)<(Four.B18Actual.TenFourPlan.floor:ℝ)+(need C:ℝ)/10000:=by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr small'; push_cast at h; exact h
  have ann:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
  rw [Finset.sum_sub_distrib] at ann
  have score:=Degrees.B18Actual.TenDegreeScore.lower M T.P T.ten T.whole hb T.ears_max
  by_contra! bad
  have hq:(need C:ℝ)≤(Degrees.B18Actual.TenDegreeScore.score W:ℝ):=by exact_mod_cast bad
  norm_num [Four.B18Actual.TenFourPlan.floor] at estimate n
  linarith only [estimate,n,ann,score,hq,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexExit
