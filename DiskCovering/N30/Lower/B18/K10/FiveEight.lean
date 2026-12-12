module

public import DiskCovering.N30.Lower.B18.K10.FiveEight.Tariffs
public import DiskCovering.N30.Lower.B18.K10.Scalar.Flow
meta import DiskCovering.N30.Lower.B18.K10.FiveEight.Tariffs
meta import DiskCovering.N30.Lower.B18.K10.Scalar.Flow

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFiveEight
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Four.B18Actual.TenFourPlan
open scoped BigOperators

def give (F : Finset Tile) (t : Tile) (x : Site) : Int:=
  if low∈t ∧ high∈t then if x=high then 12000 else 0
  else if x=low then
    let port:=(t.erase x).checkAny (fun v=>decide (({low,high,v}:Tile)∈F))
    if port then -8200 else if direct F t x owner then -11700 else -4800
  else if x=high then (if direct F t x owner then 2400 else 8900) else 0
def margin : ℚ:=(8.09+0.353-0.69)*(2*3.141592)-18*1.5968+0.5636
def paid (C : Finset Tile) :=
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  decide (F.card=22) && F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped && decide (
      (∑t∈F,FiveEight.B18Actual.TenFiveEightTariffs.price (Scalar.B18Actual.TenScalarFlow.weights F (give F) (Scalar.B18Actual.TenScalarFlow.rate 35300 (-69000)) t))<margin)
set_option maxRecDepth 200000 in
theorem complete : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 5).checkAll (fun c=>paid (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))=true:=by native_decide

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B16.StarFaceGeometry
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)

include hb in
theorem excluded (hm : M.diagram.m=30) (one : ears D=1) (a : T.a=2) (b : T.b=5) : False:=by
  obtain ⟨c,on,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a,b] at on
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c;let F:=Pairs.B18Actual.TenPairPlan.whole C
  have yes:paid C=true:=(Finset.checkAll_eq_true _ _).mp complete c on
  obtain ⟨base,strict⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨sz,sh⟩:=Bool.and_eq_true_iff.mp base
  have est:=Scalar.B18Actual.TenScalarFlow.total M T hb C src hm (of_decide_eq_true sz) sh (give F) (Scalar.B18Actual.TenScalarFlow.rate 35300 (-69000))
    (Pairs.B18Actual.TenPairExit.feeAt M T (((35300:ℤ):ℝ)/100000) (((-69000:ℤ):ℝ)/100000))
    (Scalar.B18Actual.TenScalarFlow.named M T hb 35300 (-69000)) FiveEight.B18Actual.TenFiveEightTariffs.price FiveEight.B18Actual.TenFiveEightTariffs.sound
  rw [Pairs.B18Actual.TenPairExit.account_at] at est
  have cap : ((∑t∈F,FiveEight.B18Actual.TenFiveEightTariffs.price (Scalar.B18Actual.TenScalarFlow.weights F (give F) (Scalar.B18Actual.TenScalarFlow.rate 35300 (-69000)) t):ℚ):ℝ)<
      (margin:ℝ):=by exact_mod_cast of_decide_eq_true strict
  have ann:=K9.Shell.B18Actual.NineAnnulus.inner_lower M T.P T.whole hm hb
  rw [one] at ann
  norm_num [margin] at cap ann est
  linarith only [est,cap,ann,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFiveEight
