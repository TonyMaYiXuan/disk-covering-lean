module

public import DiskCovering.N30.Lower.B18.K10.Types.Free

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleStar
open Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarRates

/-- Preserve the original polygon multiplier and charge the side-square
coefficient at the true five- or eight-neighbour star. -/
def reprice (old : Stars.B18Actual.TenStarBudget.Price) (k : B17.FullStars.FullStarPolygon.Key) (angle : Int) : Stars.B18Actual.TenStarBudget.Price:=
  ⟨angle,old.polygon,(old.polygon*B17.FullStars.FullStarPolygon.coefficient k+99999)/100000⟩
def alternate : List (Int×Int) :=
  ([-30000,-18000,-45000,-9000,-60000,-24000,-36000,-12000,-50000,-75000,0]:List Int).flatMap fun h=>
    ([46404,35000,55000]:List Int).map fun l=>(l,h)
def donors : List Layer:=[1,3]
def axis (l : Layer) := ((low l).angle,(high l).angle)::(if l=1 then alternate else [])
def fees (l : Layer) (v : Int×Int) := some (reprice (low l) 1 v.1,reprice (high l) 4 v.2)
def prices (l : Layer) (C : Finset Tile) (w : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Word) (v : Int×Int) (f : Bool) :=
  Grades.B18Actual.TenGradeExit.zero C w (rates l) (fees l v) (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Grades.B18Actual.TenGradeBanks.bank l f) f
def blocked (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) :=
  a==2 && b==5 && r.ear.isNone && donors.any fun l=>(axis l).any fun v=>
    [false,true].any (prices l C (Fans.B18Actual.FanChart.word r) v)

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    blocked T.a T.b C R=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨left,used⟩:=Bool.and_eq_true_iff.mp yes
  have noneH:= (Bool.and_eq_true_iff.mp left).2
  have none:T.tag=none:=by
    cases ht:T.tag with
    | none=>rfl
    | some p=>simp [Planar.B18Actual.MeasuredRing.measured,ht] at noneH
  have ear:=T.tag_ear.mp none
  obtain ⟨l,_,unit⟩:=List.any_eq_true.mp used
  obtain ⟨v,_,branch⟩:=List.any_eq_true.mp unit
  obtain ⟨f,_,hit⟩:=List.any_eq_true.mp branch
  have ok:=Grades.B18Actual.TenGradeExit.free M T hb hm ear C src (rates l) (fees l v) (Stars.B18Actual.TenStarOrdinaryRates.cost l)
    (Grades.B18Actual.TenGradeBanks.bank l f) f (Stars.B18Actual.TenStarOrdinaryRates.checked l)
  rw [T.read] at ok
  change Grades.B18Actual.TenGradeExit.zero C (Fans.B18Actual.FanChart.word R) _ _ _ _ _=true at hit
  rw [ok] at hit
  contradiction

end
end DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleStar
