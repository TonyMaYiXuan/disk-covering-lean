module

public import DiskCovering.N30.Lower.B18.K10.SixLayers
public import DiskCovering.N30.Lower.B18.K10.Single.Closure
public import DiskCovering.N30.Lower.B18.K10.FiveEight.Exclusion
public import DiskCovering.N30.Lower.B18.K10.Four.Exit
public import DiskCovering.N30.Lower.B18.K10.Joined.Exit
public import DiskCovering.N30.Lower.B18.K10.Bare.OneCost
public import DiskCovering.N30.Lower.B18.K10.Marked.Exit
public import DiskCovering.N30.Lower.B18.K10.Bare.UnequalZero
public import DiskCovering.N30.Lower.B18.K10.Bare.MarkedExit

public import DiskCovering.N30.Lower.B18.Caps.StratumExit
public import DiskCovering.N30.Lower.B18.K8.Families
public import DiskCovering.N30.Lower.B18.Fans.ZeroReceiver
public import DiskCovering.N30.Lower.B18.Caps.Long
public import DiskCovering.N30.Lower.B18.Tail.Exit
public import DiskCovering.N30.Lower.B18.K10.Directed.Cases
public import DiskCovering.N30.Lower.B18.Planar.Collar.ThreeSteps
public import DiskCovering.N30.Lower.B18.Hats.Two.Mother

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenRemainingShapes
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
local notation "D" => M.diagram

/-- After both marked short fans and the unequal bare one-ear disk are
excluded, the only ten-shell sources are genuine bare fans. -/
theorem remaining (hb : M.diagram.B=18) (hm : M.diagram.m=30) :
    (T.a=3 ∧ T.b=5 ∧ ears D=0) ∨ (T.a=4 ∧ T.b=4 ∧ ears D=0):=by
  let C:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y
  let W:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
  let source:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y
  by_cases long:∃p : Fin 10,p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M T.P T.ten T.x T.y) ∧
      6<DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M T.P T.whole p
  · obtain ⟨p,on,span⟩:=long
    exact False.elim ((not_lt_of_ge (DiskCovering.N30.Lower.B18.Caps.B18Actual.LongCap.span_le_six M T.P T.ten T.whole hm hb T.pair T.edge on)) span)
  by_cases collar:(∀i : Fin 10,DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W i=0 ∨ DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W i=3) ∧
      2≤Planar.Collar.B18Actual.ThreeStepCollar.neighbors (List.ofFn (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W))
  · exact False.elim (Planar.Collar.B18Actual.ThreeStepCollar.excludes M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge T.ears_max collar.1 collar.2)
  by_cases fan:C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core Fans.B18Actual.FanZeroReceiver.fan ∧ W=Fans.B18Actual.FanChart.word Fans.B18Actual.FanZeroReceiver.ring
  · exact False.elim (Fans.B18Actual.FanZeroReceiver.excluded M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge fan.1 fan.2)
  by_cases directed:DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center Directed.B18Actual.TenDirectedCases.three=C ∧ Planar.B18Actual.MeasuredRing.measured W T.tag=Directed.B18Actual.TenDirectedCases.ring
  · exact False.elim (Directed.B18Actual.TenDirectedCases.excludes M T hb hm directed.1 directed.2)
  by_cases oct:∃m : Fin 20,∃j : Fin 9,C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core (K8.B18Actual.EightFamilies.center m) ∧ W=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.word j
  · obtain ⟨m,j,cs,ws⟩:=oct
    exact False.elim (K8.B18Actual.EightFamilies.excluded M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge m j cs ws)
  by_cases two:∃w∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.broad,C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core Hats.Two.B18Actual.TwoHatMother.center ∧ W=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word w
  · obtain ⟨w,ok,cs,ws⟩:=two
    exact False.elim (Hats.Two.B18Actual.TwoHatMother.excluded M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge w ok cs ws)
  by_cases strat:∃i : Fin DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata.bank.val.size,∃w∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata.bank.val.get i).wide,
      (w.steps.count 3=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata.bank.val.get i).triple ∧ DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w w.ear=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata.bank.val.get i).earWidth ∧
        w.offset=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata.bank.val.get i).offset) ∧ C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata.bank.val.get i).center ∧ W=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word w
  · obtain ⟨i,w,valid,tag,cs,ws⟩:=strat
    exact False.elim (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata.excluded M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge i w valid tag cs ws)
  by_cases terminal:∃i : Fin 1122,∃q : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.Frame,∃back : Bool,DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits q (Tail.B18Actual.TailExit.faces i back) source=true
  · obtain ⟨i,q,back,fits⟩:=terminal
    exact False.elim (Tail.B18Actual.TailExit.excluded M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge i q back fits)
  have pos:=T.positive
  have ordered:=T.ordered
  have upper:=T.upper
  have hats:=T.hats
  have few:=T.ears_max
  have four:=Four.B18Actual.TenFourExit.excluded M T hb hm
  have small:=FiveEight.B18Actual.TenFives.excluded M T hb hm
  have single:=Single.B18Actual.TenSingleClosure.excluded M T hb hm
  have joined:=Joined.B18Actual.TenJoined.excluded M hm hb T
  have r0 : T.a=2 → T.b=3 → ears D=0 → False:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers.excluded M T hb hm 0
  have r1 : T.a=2 → T.b=4 → ears D=0 → False:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers.excluded M T hb hm 1
  have r2 : T.a=3 → T.b=3 → ears D=0 → False:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers.excluded M T hb hm 2
  have r3 : T.a=3 → T.b=4 → ears D=0 → False:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers.excluded M T hb hm 3
  have r4 : T.a=3 → T.b=3 → ears D=1 → False:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers.excluded M T hb hm 4
  have r5 : T.a=3 → T.b=4 → ears D=1 → False:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers.excluded M T hb hm 5
  have m3 (a : T.a=2) (b : T.b=3) (e : ears D=1) := Marked.B18Actual.TenMarkedClosure.excluded M T hb hm e a (Or.inl b)
  have m4 (a : T.a=2) (b : T.b=4) (e : ears D=1) := Marked.B18Actual.TenMarkedClosure.excluded M T hb hm e a (Or.inr b)
  have equal:=Bare.B18Actual.TenBareMarkedExit.equal_marked M T hb hm
  have unequal:=Bare.B18Actual.TenBareOne.unequal_single M T hm hb
  have a_vals : T.a=1 ∨ T.a=2 ∨ T.a=3 ∨ T.a=4:=by omega
  have ear_vals : ears D=0 ∨ ears D=1:=by omega
  rcases a_vals with ha|ha|ha|ha
  · exact False.elim (four ha)
  · have b_vals : T.b=2 ∨ T.b=3 ∨ T.b=4 ∨ T.b=5 ∨ T.b=6:=by omega
    rcases b_vals with hb'|hb'|hb'|hb'|hb'
    · exact False.elim (small ha hb')
    · rcases ear_vals with he|he <;> [exact False.elim (r0 ha hb' he); exact False.elim (m3 ha hb' he)]
    · rcases ear_vals with he|he <;> [exact False.elim (r1 ha hb' he); exact False.elim (m4 ha hb' he)]
    · exact False.elim (single ha hb')
    · exact False.elim (joined ha hb')
  · have b_vals : T.b=3 ∨ T.b=4 ∨ T.b=5:=by omega
    rcases b_vals with hb'|hb'|hb'
    · rcases ear_vals with he|he <;> [exact False.elim (r2 ha hb' he); exact False.elim (r4 ha hb' he)]
    · rcases ear_vals with he|he <;> [exact False.elim (r3 ha hb' he); exact False.elim (r5 ha hb' he)]
    · rcases ear_vals with he|he
      · exact Or.inl ⟨ha,hb',he⟩
      · exact False.elim (unequal ha hb' he)
  · have hb' : T.b=4:=by omega
    rcases ear_vals with he|he
    · exact Or.inr ⟨ha,hb',he⟩
    · exact False.elim (equal ha hb' he)

theorem equal_zero (hb : M.diagram.B=18) (hm : M.diagram.m=30) : T.a=4 ∧ T.b=4 ∧ ears D=0:=by
  rcases remaining M T hb hm with ⟨a,b,z⟩|p
  · exact False.elim (Bare.B18Actual.TenBareUnequalZero.excluded M T hb hm a b z)
  · exact p

theorem original (hb : M.diagram.B=18) (hm : M.diagram.m=30) :
    ∃T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M,(T.a=3 ∧ T.b=5 ∧ ears D=0) ∨ (T.a=4 ∧ T.b=4 ∧ ears D=0):=by
  obtain ⟨T⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.original M hm hb
  exact ⟨T,remaining M T hb hm⟩

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenRemainingShapes
