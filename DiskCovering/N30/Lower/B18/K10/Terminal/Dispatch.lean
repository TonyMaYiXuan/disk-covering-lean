module

public import DiskCovering.N30.Lower.B18.K10.Terminal.Gate
public import DiskCovering.N30.Lower.B18.K10.Terminal.Banks
public import DiskCovering.N30.Lower.B18.K10.Terminal.Four.Banks
public import DiskCovering.N30.Lower.B18.K10.Stars.Rates

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminals

def blocked (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  (List.finRange 6).any (fun l=>Stars.B18Actual.TenStarRates.a l==a && Stars.B18Actual.TenStarRates.b l==b &&
    Stars.B18Actual.TenStarRates.ear l==(if r.ear.isSome then 1 else 0) &&
    (DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalGate.blocked (DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminal.banks l) c r || DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalGate.blocked (Four.B18Actual.TenTerminal.fourBanks l) c r))

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    blocked T.a T.b c R=false:=by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,_,yes⟩:=List.any_eq_true.mp h
  have used:=(Bool.and_eq_true_iff.mp yes).2
  have first:=DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalGate.original M T hb hm c src (DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminal.banks l)
  have second:=DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalGate.original M T hb hm c src (Four.B18Actual.TenTerminal.fourBanks l)
  simp only [first,second,Bool.false_or] at used
  exact Bool.noConfusion used
end
end DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminals
