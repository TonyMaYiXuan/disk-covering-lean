module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Book
public import DiskCovering.N30.Lower.B18.K10.Caps.FourSteps
public import DiskCovering.N30.Lower.B18.K10.Marked.Fund
public import DiskCovering.N30.Lower.B18.K10.Caps.Double.Mount
public import DiskCovering.N30.Lower.B18.K10.RootChoice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedCases
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped Classical

def active (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (b : Nat) (r : Fans.B18Actual.FanChart.Ring) :=
  let W:=Fans.B18Actual.FanChart.word r
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  decide (∀i,steps W i≠4) && decide ((DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.zeros W).Nonempty) &&
    !Ears.B18Actual.TenEarCenterGate.blocked C W b (Ears.Mixed.B18Actual.TenEarMixedWord.lower W) &&
    !DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.required C W b && !Caps.Double.B18Actual.TenCapDouble.blocked C r

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram

include hb in
theorem original (hm : M.diagram.m=30) (a : T.a=2) (b : T.b=3 ∨ T.b=4) (one : ears D=1) :
    ∃U : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M,U.a=T.a ∧ U.b=T.b ∧
      ∃c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices U.a U.b,
      let W:=originalWord M U.P U.ten U.whole
      let r:=Planar.B18Actual.MeasuredRing.measured W U.tag
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M U.P U.ten U.x U.y ∧ DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)=true ∧
      r.steps∈Scalar.B18Actual.TenScalarDomain.widths 10 18 ∧ U.tag∈Scalar.B18Actual.TenScalarDomain.tags r.steps ∧
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible U.a U.b c r=true ∧ active c U.b r=true:=by
  have regular:=Ears.B18Actual.TenEarBooks.plain
  have cut:=Ears.B18Actual.TenEarBooks.marked
  obtain ⟨U,lo,hi,c,on,src,root,p,t,carry⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.from_remaining M T hm hb
  let W:=originalWord M U.P U.ten U.whole
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let r:=Planar.B18Actual.MeasuredRing.measured W U.tag
  have ab:U.a=2:=lo.trans a
  have bb:U.b=4 ∨ U.b=3:=b.elim (fun h=>Or.inr (hi.trans h)) (fun h=>Or.inl (hi.trans h))
  obtain ⟨s,empty⟩:=Caps.Chain.B18Actual.TenCapChainExit.inactive M U hb hm one ab bb regular cut ShellGeometry.B18Actual.TenShellBook.all
  have z:(DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.zeros W).Nonempty:=⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty⟩⟩
  have four:=Caps.B18Actual.TenCapFourSteps.original M U hb hm ab (bb.elim Or.inr Or.inl)
  have center:=Ears.B18Actual.TenEarCenterGate.physical M U hb hm C src _ (Ears.Mixed.B18Actual.TenEarMixedBook.physical M U.P U.ten U.whole hb one)
  have spare:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.original M U hb hm one C src regular cut
  have two:=Caps.Double.B18Actual.TenCapDouble.physical M U hb hm C src
  refine ⟨U,lo,hi,c,on,src,root,p,t,carry,?_⟩
  dsimp only [active]
  rw [show Fans.B18Actual.FanChart.word r = W from U.read.symm]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨decide_eq_true four, decide_eq_true z⟩, by rw [center]; rfl⟩, by rw [spare]; rfl⟩, by rw [two]; rfl⟩

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedCases
