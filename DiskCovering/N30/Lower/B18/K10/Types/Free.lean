module

public import DiskCovering.N30.Lower.B18.K10.Grades.Banks
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain
public import DiskCovering.N30.Lower.B18.K10.Stars.OrdinaryRates

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedFree
open Stars.B18Actual.TenStarRates Stars.B18Actual.TenStarGeometry

def deepFees (l : Layer) := some (low l,high l)
def check (l : Layer) (C : Finset Tile) (W : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Word) :=
  let r:=rates l;let ds:=deepFees l;let o:=Stars.B18Actual.TenStarOrdinaryRates.cost l
  Stars.B18Actual.TenStarZero.fails C W r ds o ||
  Grades.B18Actual.TenGradeExit.zero C W r ds o (Grades.B18Actual.TenGradeBanks.table0 l) false ||
  Grades.B18Actual.TenGradeExit.zero C W r ds o (Grades.B18Actual.TenGradeBanks.table1 l) true
def hit (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) :=
  r.ear.isNone && (List.finRange 6).any (fun l=>
    Stars.B18Actual.TenStarRates.a l==a && Stars.B18Actual.TenStarRates.b l==b && Stars.B18Actual.TenStarRates.ear l==0 && check l C (Fans.B18Actual.FanChart.word r))

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (id : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    hit T.a T.b C R=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨noneH,used⟩:=Bool.and_eq_true_iff.mp yes
  have none:T.tag=none:=by
    cases ht:T.tag with
    | none=>rfl
    | some p=>simp [Planar.B18Actual.MeasuredRing.measured,ht] at noneH
  have ear:=T.tag_ear.mp none
  obtain ⟨l,_,charge⟩:=List.any_eq_true.mp used
  obtain ⟨_,charge⟩:=Bool.and_eq_true_iff.mp charge
  rw [←T.read] at charge
  have hv:=Stars.B18Actual.TenStarOrdinaryRates.checked l
  have v:=Stars.B18Actual.TenStarZero.physical M T hb hm ear C id (rates l) (deepFees l) (Stars.B18Actual.TenStarOrdinaryRates.cost l) hv
  have x:=Grades.B18Actual.TenGradeExit.free M T hb hm ear C id (rates l) (deepFees l) (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Grades.B18Actual.TenGradeBanks.table0 l) false hv
  have y:=Grades.B18Actual.TenGradeExit.free M T hb hm ear C id (rates l) (deepFees l) (Stars.B18Actual.TenStarOrdinaryRates.cost l) (Grades.B18Actual.TenGradeBanks.table1 l) true hv
  simp only [check,v,x,y,Bool.false_or] at charge
  exact Bool.noConfusion charge
end
end DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedFree
