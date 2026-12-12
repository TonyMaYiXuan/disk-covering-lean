module

public import DiskCovering.N30.Lower.B18.K10.Types.Free
public import DiskCovering.N30.Lower.B18.K10.Stars.MarkedRates

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedMarked
open Stars.B18Actual.TenStarRates Stars.B18Actual.TenStarGeometry
open Stars.B18Actual.TenStarMarkedRates

def check (i : Marked) (C : Finset Tile) (w : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Word) (e : Fin 18) :=
  let l:=layer i;let r:=rates l;let ds:=DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedFree.deepFees l
  let o:=Stars.B18Actual.TenStarOrdinaryRates.cost l;let n:=adjacent i;let c:=double i
  Stars.B18Actual.TenStarOne.fails C w e r ds o n c ||
    Grades.B18Actual.TenGradeExit.one C w e r ds o n c (Grades.B18Actual.TenGradeBanks.table0 l) false ||
    Grades.B18Actual.TenGradeExit.one C w e r ds o n c (Grades.B18Actual.TenGradeBanks.table1 l) true

def hit (a b : Nat) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) :=
  r.ear.isSome && (List.finRange 2).any (fun i=>
    Stars.B18Actual.TenStarRates.a (layer i)==a && Stars.B18Actual.TenStarRates.b (layer i)==b &&
      check i C (Fans.B18Actual.FanChart.word r) (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r)))

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (id : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    hit T.a T.b C R=false:=by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨someTag,used⟩:=Bool.and_eq_true_iff.mp h
  have ear:ears D=1:=by
    have nz:ears D≠0:=by
      intro eq
      have no:=T.tag_ear.mpr eq
      change T.tag.isSome=true at someTag
      rw [no] at someTag
      contradiction
    have small:=T.ears_max
    omega
  obtain ⟨i,_,v⟩:=List.any_eq_true.mp used
  obtain ⟨_,paid⟩:=Bool.and_eq_true_iff.mp v
  let l:=Stars.B18Actual.TenStarMarkedRates.layer i
  let o:=Stars.B18Actual.TenStarOrdinaryRates.cost l
  let e:=Fin.ofNat 18 (Fans.B18Actual.FanChart.origin R)
  have ordinary:=Stars.B18Actual.TenStarOrdinaryRates.checked l
  have near:=adjacentChecked i
  have cut:=doubleChecked i
  have a:=Stars.B18Actual.TenStarOne.physical M T hb hm ear e C id (rates l) (DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedFree.deepFees l)
    o (adjacent i) (double i) ordinary near cut
  have b:=Grades.B18Actual.TenGradeExit.marked M T hb hm ear e C id (rates l) (DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedFree.deepFees l)
    o (adjacent i) (double i) (Grades.B18Actual.TenGradeBanks.table0 l) false ordinary near cut
  have c:=Grades.B18Actual.TenGradeExit.marked M T hb hm ear e C id (rates l) (DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedFree.deepFees l)
    o (adjacent i) (double i) (Grades.B18Actual.TenGradeBanks.table1 l) true ordinary near cut
  rw [←T.read] at paid
  change (_ || _ || _)=true at paid
  rw [a,b,c] at paid
  contradiction

end
end DiskCovering.N30.Lower.B18.K10.Types.B18Actual.TenTypedMarked
