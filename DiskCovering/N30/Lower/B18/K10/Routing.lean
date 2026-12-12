module

public import DiskCovering.N30.Lower.B18.K10.Ears.CenterGate
public import DiskCovering.N30.Lower.B18.K10.Open
public import DiskCovering.N30.Lower.B18.K10.Marked.Moved
public import DiskCovering.N30.Lower.B18.K10.Marked.Hats
public import DiskCovering.N30.Lower.B18.K10.Force.Fees
public import DiskCovering.N30.Lower.B18.K10.Zero.Exit
public import DiskCovering.N30.Lower.B18.K10.Lens
public import DiskCovering.N30.Lower.B18.K10.FiveEight.Exclusion
public import DiskCovering.N30.Lower.B18.K10.FiveEight
public import DiskCovering.N30.Lower.B18.K10.Single.Star
public import DiskCovering.N30.Lower.B18.K10.Single.Prices
public import DiskCovering.N30.Lower.B18.K10.Four.Exit
public import DiskCovering.N30.Lower.B18.K10.Separator
public import DiskCovering.N30.Lower.B18.K10.Separator.Scan
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain
public import DiskCovering.N30.Lower.B18.K10.Tension
public import DiskCovering.N30.Lower.B18.K10.Terminal.Dispatch
public import DiskCovering.N30.Lower.B18.K10.Empty.Banks
public import DiskCovering.N30.Lower.B18.K10.Pairs.Receivers
public import DiskCovering.N30.Lower.B18.K10.Types.Marked

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical

/-- Every strict diagram supplies the same original central disk and marked outer ring to
the angular, zero-receiver, and four ordered original-rod tests. -/
def possible (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  decide (a≠1 ∧ ¬(a=2 ∧ b=6) ∧ ¬(a=2 ∧ b=2) ∧ ¬(a=2 ∧ b=5 ∧ r.ear.isSome=true)) &&
    decide (a=2 ∧ b=2 → Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word r)<Hex.B18Actual.TenHexPlan.need (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) &&
    decide (r.ear=none → (a=3 ∧ b=4 ∨ a=3 ∧ b=5 ∨ a=4 ∧ b=4) → ∃i,3≤DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps (Fans.B18Actual.FanChart.word r) i) &&
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator.gate (Stars.B18Actual.TenStarBudget.region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r)) &&
    !K8.B18Actual.EightPath.check (Scalar.B18Actual.TenScalarDomain.measuredRows c r) &&
    !Pairs.B18Actual.TenPairReceivers.blocked c (Fans.B18Actual.FanChart.word r) && Scalar.B18Actual.TenScalarDomain.permitted a b c r && !Types.B18Actual.TenTypedFree.hit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r &&
    !Types.B18Actual.TenTypedMarked.hit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r &&
    !Marked.B18Actual.TenMovedMarked.hits a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r && !Empty.B18Actual.TenEmptyBanks.gate a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) &&
    !Separator.B18Actual.TenSeparatorScan.hits (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) (Separator.B18Actual.TenSeparatorScan.rules (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) &&
    !DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r &&
    !Zero.B18Actual.TenZeroPlan.blocked (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) &&
    !Ears.B18Actual.TenEarCenterGate.halfBlocked a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) &&
    !Marked.B18Actual.TenMarkedHats.blocked a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r &&
    !Terminal.B18Actual.TenTerminals.blocked a b c r && !Single.B18Actual.TenSingleStar.blocked a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r && !Single.B18Actual.TenSinglePrices.blocked a b c r && (Finset.univ : Finset (Fin 4)).checkAll (fun i=>
      !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i && !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i) &&
    !(a==3 && b==4 && Force.B18Actual.TenForceRows.blocked (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r Force.B18Actual.TenForceFees.prices)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) :
    ∃c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b,DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∧
      ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps)∈Scalar.B18Actual.TenScalarDomain.widths 10 18 ∧ T.tag∈Scalar.B18Actual.TenScalarDomain.tags ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) ∧
      possible T.a T.b c R=true:=by
  obtain ⟨c,on,src,w,tag,ok⟩:=Scalar.B18Actual.TenScalarDomain.original M T hb hm
  have hex (h:T.a=2 ∧ T.b=2) : Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word R)<Hex.B18Actual.TenHexPlan.need (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c):=by
    rw [←T.read];exact Hex.B18Actual.TenHexExit.necessary M T hb hm c src h.1 h.2 on
  have long (zero:((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).ear)=none) (degree:T.a=3 ∧ T.b=4 ∨ T.a=3 ∧ T.b=5 ∨ T.a=4 ∧ T.b=4) :
      ∃i,3≤DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps (Fans.B18Actual.FanChart.word R) i:=by
    rw [←T.read];exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenOpen.unbalanced M T hm hb (T.tag_ear.mp zero) degree
  have reach:K8.B18Actual.EightPath.check (Scalar.B18Actual.TenScalarDomain.measuredRows c R)=false:=by
    rw [Scalar.B18Actual.TenScalarDomain.source M T c src]
    obtain ⟨A⟩:=Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
    exact Bool.eq_false_iff.mpr (K8.B18Actual.EightPath.excluded A)
  have forces:=Force.B18Actual.TenForceRows.original M T hb hm _ src Force.B18Actual.TenForceFees.prices
  have doubleZero:=Ears.B18Actual.TenEarCenterGate.half_original M T hb hm _ src
  rw [T.read] at doubleZero
  have cells:=Zero.B18Actual.TenZeroExit.original M T hb hm c src
  rw [T.read] at cells
  have lens:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.original M T hb hm c src
  have separator:=Separator.B18Actual.TenSeparatorScan.physical M T hb hm _ src (Separator.B18Actual.TenSeparatorScan.rules (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
  rw [T.read] at separator
  have separated:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator.physical M T hb hm _ src
  rw [T.read] at separated
  have joined:=Pairs.B18Actual.TenPairReceivers.original M T hb hm c src
  rw [T.read] at joined
  have typed:=Types.B18Actual.TenTypedFree.original M T hb hm _ src
  have capped:=Marked.B18Actual.TenMarkedHats.original M T hb hm _ src
  have marked:=Types.B18Actual.TenTypedMarked.original M T hb hm _ src
  have moved:=Marked.B18Actual.TenMovedMarked.original M T hb hm _ src
  have sharedStar:=Single.B18Actual.TenSingleStar.original M T hb hm _ src
  have single:=Single.B18Actual.TenSinglePrices.original M T hb hm c src
  have terminal:=Terminal.B18Actual.TenTerminals.original M T hb hm c src
  have zero:=Empty.B18Actual.TenEmptyBanks.original M T hb hm _ src
  rw [T.read] at zero
  have all : (Finset.univ : Finset (Fin 4)).checkAll (fun i=>
      !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c R i && !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c R i)=true:=by
    apply (Finset.checkAll_eq_true _ _).mpr
    intro i _
    rw [DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.original M T hb hm c src i,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.original M T hb hm c src i]
    rfl
  have four : T.a≠1:=Four.B18Actual.TenFourExit.excluded M T hb hm
  have one (h : ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).ear.isSome)=true) : ears D=1:=by
    have notZero : ears D≠0:=by
      intro z
      have n:=T.tag_ear.mpr z
      change T.tag.isSome=true at h
      rw [n] at h
      exact Bool.noConfusion h
    have few:=T.ears_max
    omega
  have twoSix : ¬(T.a=2 ∧ T.b=6):=fun h=>Joined.B18Actual.TenJoined.excluded M hm hb T h.1 h.2
  have five : ¬(T.a=2 ∧ T.b=2):=fun h=>FiveEight.B18Actual.TenFives.excluded M T hb hm h.1 h.2
  have fiveEight : ¬(T.a=2 ∧ T.b=5 ∧ ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).ear.isSome)=true):=by
    rintro ⟨a,b,h⟩
    exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenFiveEight.excluded M T hb hm (one h) a b
  have long' : decide ((Planar.B18Actual.MeasuredRing.measured W T.tag).ear=none → (T.a=3 ∧ T.b=4 ∨ T.a=3 ∧ T.b=5 ∨ T.a=4 ∧ T.b=4) → ∃i,3≤DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps (Fans.B18Actual.FanChart.word (Planar.B18Actual.MeasuredRing.measured W T.tag)) i)=true:=
    decide_eq_true long
  exact ⟨c,on,src,w,tag,by dsimp only [possible]; rw [long']; simp [four,twoSix,five,fiveEight,separated,separator,reach,lens,cells,doubleZero,ok,joined,typed,marked,capped,terminal,single,moved,sharedStar,zero,all,forces]⟩

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting
