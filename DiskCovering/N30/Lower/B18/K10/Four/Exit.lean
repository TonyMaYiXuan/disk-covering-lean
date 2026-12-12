module

public import DiskCovering.N30.Lower.B18.K10.Four.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourExit
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourPlan B17.FullStars.FullStarLedger
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "H" => Pairs.B18Actual.TenPairChart.layers M
local notation "O" => (Finset.univ\Q D)

include hb in
theorem lower (hm : M.diagram.m=30) (a : T.a=1) : (floor:ℝ)≤∑f∈H,DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry.bill M T f:=by
  have dx:T.x∈deepSites M.diagram.center:=by rw [T.pair];simp
  have interior:T.x∈Q D:=(Finset.mem_sdiff.mp dx).1
  have d:(neighbors M.diagram.center T.x).card=B17.FullStars.FullStarPolygon.degree 0:=by rw [T.low_degree,a];rfl
  have star:=B17.FullStars.FullStarLedger.whole D T.x interior 0 d 0 1 (25001/100000) (by norm_num) (by norm_num [B17.FullStars.FullStarPolygon.coefficient])
  let L:=B17.FullStars.FullStarLedger.line D T.x 0 1 (25001/100000)
  have cutoff : (∑f∈H,L f)=∑f:M.diagram.Face,L f:=by
    apply Finset.sum_subset (Finset.subset_univ H)
    intro f _ absent
    have outside:T.x∉f.val:=fun p=>absent (Finset.mem_union_left _ (at_deep D dx p))
    simp [L,B17.FullStars.FullStarLedger.line,outside]
  have noOwner (f : M.diagram.Face) (cf : f∈layer D (Q D) 3) : sector D O f=0:=by
    have count:=(Finset.mem_filter.mp cf).2
    have eq:f.val∩Q D=f.val:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card,count])
    have empty:f.val∩O=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v h
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.inter_eq_left.mp eq (Finset.mem_inter.mp h).1)
    rw [sector_on,empty,Finset.sum_empty]
  have base : (∑f∈H,(area f upperRadius-(1/2)*sector D O f))=(∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-(1/2)*sector D O f):=by
    unfold Pairs.B18Actual.TenPairChart.layers
    rw [Finset.sum_union (Pairs.B18Actual.TenPairChart.distinct M)]
    congr 1
    exact Finset.sum_congr rfl (fun f h=>by rw [noOwner f h];ring)
  simp only [DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry.bill,Finset.sum_add_distrib,base]
  change _≤_+∑f∈H,L f
  rw [cutoff]
  have inside:=K9.Shell.B18Actual.NineAnnulus.inner_lower M T.P T.whole hm hb
  have pos:0≤(ears D:ℝ):=by positivity
  have hf : (floor : ℝ) = 138053491 / 6250000 := by norm_num [floor]
  rw [hf]
  dsimp only [L]
  linarith only [star,inside,pos,Real.pi_gt_d6]

include hb in
theorem excluded (hm : M.diagram.m=30) (a : T.a=1) : False:=by
  obtain ⟨c,on,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a] at on
  have hi:=T.hats
  let b:Fin 8:=⟨T.b,by omega⟩
  have ok:paid (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)=true:=(Finset.checkAll_eq_true _ _).mp (complete b T.upper) c on
  obtain ⟨base,strict⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨size,shapes⟩:=Bool.and_eq_true_iff.mp base
  let F:=Pairs.B18Actual.TenPairPlan.whole (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
  obtain ⟨e,faces⟩:=Pairs.B18Actual.TenPairChart.chart M T hb hm _ src (of_decide_eq_true size)
  have each (i : ↥F) := DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry.original_face M T hb F i.val (e i).val (faces i)
      ((Finset.checkAll_eq_true _ _).mp shapes _ i.property)
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [Finset.sum_add_distrib,e.sum_comp (fun f=>DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry.bill M T f.val)] at sum
  have transfer: (∑i:↥F,DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry.tax M T hb F i.val)=0:=
    (Finset.sum_subtype F (fun _=>Iff.rfl) _).symm.trans (DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry.canceled M T hb F)
  rw [transfer,add_zero,←Finset.sum_subtype H (fun _=>Iff.rfl)] at sum
  have cost : (ceiling F:ℝ)<(floor:ℝ):=by exact_mod_cast of_decide_eq_true strict
  have upper:(∑i:↥F,(DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourTariffs.price (recipe F i.val):ℝ))=(ceiling F:ℝ):=by
    simp only [ceiling,Rat.cast_sum,Finset.sum_subtype F (fun _=>Iff.rfl)]
  rw [upper] at sum
  exact (not_lt_of_ge (lower M T hb hm a)) (sum.trans_lt cost)

end
end DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourExit
