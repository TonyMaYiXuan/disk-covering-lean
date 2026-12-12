module

public import DiskCovering.N30.Lower.B18.K10.Marked.Closure
public import DiskCovering.N30.Lower.B18.K10.Marked.ZeroSlots
public import DiskCovering.N30.Lower.B18.Hats.Three
public import DiskCovering.N30.Lower.B18.Hats.Two.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedClosure
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarBudget
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram

include hb in
theorem excluded (hm : M.diagram.m=30) (one : ears D=1) (small : T.a=2) (large : T.b=3 ∨ T.b=4) : False:=by
  let A:=Planar.B18Actual.ActiveCycle.labels M T.P T.ten T.x T.y
  let X:=Planar.Deep.B18Actual.DeepArcs.near M T.P T.ten T.x
  let balanced : Prop:=∃s : Fin 10,(neighbors M.diagram.center (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten s)).card=6 ∧
      ∀i : Fin 10,steps (originalWord M T.P T.ten T.whole) i=(if i=s then 0 else 2)
  have dx : (neighbors M.diagram.center T.x).card=5:=by rw [T.low_degree,small]
  by_cases regular3:T.b=3 ∧ balanced
  · obtain ⟨three,s,degree,read⟩:=regular3
    exact Hats.B18Actual.ThreeHatOriginal.balanced_degree M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge one dx
      (by rw [T.high_degree,three]) s degree read
  by_cases regular2:T.b=4 ∧ DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.shortHat A X ∧ balanced
  · obtain ⟨two,short,s,degree,read⟩:=regular2
    exact Hats.Two.B18Actual.TwoHatOriginal.balanced_degree M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge one dx
      (by rw [T.high_degree,two]) s degree short read
  obtain ⟨U,lo,hi,c,on,src,root,_,_,_⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.from_remaining M T hm hb
  let W:=originalWord M U.P U.ten U.whole
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  have a:U.a=2:=lo.trans small
  have b:U.b=3 ∨ U.b=4:=large.elim (fun v=>Or.inl (hi.trans v)) (fun v=>Or.inr (hi.trans v))
  have four:=Caps.B18Actual.TenCapFourSteps.original M U hb hm a b
  have zero:=Caps.Chain.B18Actual.TenCapChainExit.inactive M U hb hm one a (b.elim Or.inr Or.inl) Ears.B18Actual.TenEarBooks.plain Ears.B18Actual.TenEarBooks.marked ShellGeometry.B18Actual.TenShellBook.all
  have legal (i : Fin 10) (empty : W.width i=0) : 3≤Degrees.B18Actual.TenPrefixDegree.inner C i:=by
    have mid:Degrees.B18Actual.TenPrefixDegree.inner C i≠2:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedZeroSlots.cap M U hb hm one a b c on src i empty
    have bound:=Degrees.B18Actual.TenPrefixDegree.upper C W i
    have possible:=Degrees.B18Actual.TenLocalDegrees.physical M U hb hm C src
    have raw : ∀v : Interior,4≤degree (region C W) v:=of_decide_eq_true (Bool.and_eq_true_iff.mp possible).1
    have minDegree:=raw (.inl i)
    omega
  exact impossible M U hb hm one a b c on src root four zero legal

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedClosure
