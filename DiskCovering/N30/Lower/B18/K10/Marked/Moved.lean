module

public import DiskCovering.N30.Lower.B18.K10.Single.Star
public import DiskCovering.N30.Lower.B18.K10.Types.Marked

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMovedMarked
open Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarRates Stars.B18Actual.TenStarMarkedRates

def charges (i : Marked) (a b : Nat) :=
  let l:=layer i
  some (Single.B18Actual.TenSingleStar.reprice (low l) (Fin.ofNat 10 (a-1)) (low l).angle,
    Single.B18Actual.TenSingleStar.reprice (high l) (Fin.ofNat 10 (b-1)) (high l).angle)

def applies (a b : Nat) (i : Marked) (C : Finset Tile) (w : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Word) (e : Fin 18) :=
  let l:=layer i
  [false,true].any fun fine=>Grades.B18Actual.TenGradeExit.one C w e (rates l) (charges i a b) (Stars.B18Actual.TenStarOrdinaryRates.cost l)
    (adjacent i) (double i) (Grades.B18Actual.TenGradeBanks.bank l fine) fine

def hits (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) :=
  r.ear.isSome && (List.finRange 2).any fun i=>applies a b i C (Fans.B18Actual.FanChart.word r) (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r))

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    hits T.a T.b C R=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨tag,priced⟩:=Bool.and_eq_true_iff.mp yes
  have one:ears D=1:=by
    have nz:ears D≠0:=by
      intro h
      change T.tag.isSome=true at tag
      rw [T.tag_ear.mpr h] at tag
      contradiction
    have few:=T.ears_max
    omega
  obtain ⟨i,_,used⟩:=List.any_eq_true.mp priced
  obtain ⟨f,_,actual⟩:=List.any_eq_true.mp used
  let e:=Fin.ofNat 18 (Fans.B18Actual.FanChart.origin R)
  let l:=layer i
  have bill:=Grades.B18Actual.TenGradeExit.marked M T hb hm one e C src (rates l) (charges i T.a T.b) (Stars.B18Actual.TenStarOrdinaryRates.cost l)
    (adjacent i) (double i) (Grades.B18Actual.TenGradeBanks.bank l f) f (Stars.B18Actual.TenStarOrdinaryRates.checked l) (adjacentChecked i) (doubleChecked i)
  rw [T.read] at bill
  rw [bill] at actual
  contradiction

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMovedMarked
