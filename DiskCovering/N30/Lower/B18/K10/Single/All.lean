module

public import DiskCovering.N30.Lower.B18.K10.FareCache
public import DiskCovering.N30.Lower.B18.K10.FastMesh
public import DiskCovering.N30.Lower.B18.K10.ReceiverScan
public import DiskCovering.N30.Lower.B18.K10.FastScan
public import DiskCovering.N30.Lower.B18.K10.FastAngular
meta import DiskCovering.N30.Lower.B18.K10.FareCache
meta import DiskCovering.N30.Lower.B18.K10.FastMesh
meta import DiskCovering.N30.Lower.B18.K10.ReceiverScan
meta import DiskCovering.N30.Lower.B18.K10.FastScan
meta import DiskCovering.N30.Lower.B18.K10.FastAngular

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleAll
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators Classical

def preliminary (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (book : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index) (r : Fans.B18Actual.FanChart.Ring) :=
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let w:=Fans.B18Actual.FanChart.word r
  decide (Degrees.B18Actual.TenDegreeData.limit 2 5≤(Degrees.B18Actual.TenDegreeScore.score w:Int)) || !Degrees.B18Actual.TenLocalDegrees.possible (Stars.B18Actual.TenStarBudget.region C w) ||
    Scalar.B18Actual.TenScalarDomain.commonBlocked c r || Zero.B18Actual.TenZeroPlan.blocked C w || DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit book C r

def last (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r

def killed (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (b : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index) (w : List Nat) :=
  let r:Fans.B18Actual.FanChart.Ring:=⟨w,none⟩
  preliminary c b r || DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleStar.blocked 2 5 (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r || last c r

def test (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (b : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index) (w : List Nat) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Computed (killed c b w)):=do
  let r:Fans.B18Actual.FanChart.Ring:=⟨w,none⟩
  if early:preliminary c b r=true then
    return ⟨true,by unfold killed;dsimp only;rw [early];rfl⟩
  else
    let mid←DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.single (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r
    return ⟨mid.val || last c r,by
      have no:preliminary c b r=false:=Bool.eq_false_iff.mpr early
      unfold killed;dsimp only;rw [no,mid.property];rfl⟩

def run (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :=
  let b:=DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.prepare DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenTerminal.oneCap (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
  let profile:=Degrees.B18Actual.TenPrefixDegree.info (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
  ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.eval (fun r=>killed c b r.steps) (fun r=>test c b r.steps)
    (Degrees.B18Actual.TenPrefixDegree.check profile none) (Degrees.B18Actual.TenDegreeData.limit 2 5) none 10 18 []).run {}).1

def passes (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) := !DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) || (run c).val

def preliminaryFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (groups : List ((Bool × List Nat) × DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Bucket))
    (r : Fans.B18Actual.FanChart.Ring) (m : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.FastMesh) :=
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let w:=Fans.B18Actual.FanChart.word r
  decide (Degrees.B18Actual.TenDegreeData.limit 2 5≤(Degrees.B18Actual.TenDegreeScore.score w:Int)) || !Degrees.B18Actual.TenLocalDegrees.possible (Stars.B18Actual.TenStarBudget.region C w) ||
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.commonBlockedMesh m c r || Zero.B18Actual.TenZeroPlan.blocked C w || DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hitList groups C r

def testFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (b : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index)
    (groups : List ((Bool × List Nat) × DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Bucket))
    (hgroups : groups = b.toList) (w : List Nat) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Computed (killed c b w)):=do
  let r:Fans.B18Actual.FanChart.Ring:=⟨w,none⟩
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let m:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.buildMesh (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word r))
  if early:preliminaryFast c groups r m=true then
    return ⟨true,by
      have hp : preliminary c b r = true := by
        simpa only [preliminary, preliminaryFast, C, m, DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.commonBlockedMesh_eq,
          DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit, hgroups] using early
      unfold killed; dsimp only; rw [hp]; rfl⟩
  else
    let mid←DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.singleMesh C r m rfl
    return ⟨mid.val || last c r,by
      have no:preliminary c b r=false:=by
        have h1 : preliminaryFast c groups r m = false := Bool.eq_false_iff.mpr early
        simpa only [preliminary, preliminaryFast, C, m, DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.commonBlockedMesh_eq,
          DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit, hgroups] using h1
      unfold killed;dsimp only;rw [no,mid.property];rfl⟩

def passesM (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Computed (passes c)) := do
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if hc : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C = false then
    return ⟨true, by simp [passes, C, hc]⟩
  else
    have hc' : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C = true := by
      cases h : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C <;> simp_all
    let b := DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.prepare DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenTerminal.oneCap C
    let groups := b.toList
    let profile := Degrees.B18Actual.TenPrefixDegree.info C
    let res ← DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.eval
      (fun r => killed c b r.steps) (fun r => testFast c b groups rfl r.steps)
      (Degrees.B18Actual.TenPrefixDegree.check profile none) (Degrees.B18Actual.TenDegreeData.limit 2 5) none 10 18 []
    return ⟨res.val, by
      have eq : res.val = (run c).val := res.property.trans (run c).property.symm
      simp only [passes, C, hc', Bool.not_true, Bool.false_or, eq]⟩

def lastFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastAngular.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r

def killedFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (b : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index) (w : List Nat) : Bool :=
  let r : Fans.B18Actual.FanChart.Ring := ⟨w, none⟩
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let fw := Fans.B18Actual.FanChart.word r
  DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit b C r ||
    Zero.B18Actual.TenZeroPlan.blocked C fw ||
    !decide (Degrees.B18Actual.TenLocalDegrees.possible (Stars.B18Actual.TenStarBudget.region C fw)) ||
    Scalar.B18Actual.TenScalarDomain.commonBlocked c r ||
    DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleStar.blocked 2 5 C r ||
    lastFast c r ||
    last c r

def testFast2 (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (b : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index)
    (groups : List ((Bool × List Nat) × DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Bucket))
    (hgroups : groups = b.toList) (w : List Nat) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Computed (killedFast c b w)) := do
  let r : Fans.B18Actual.FanChart.Ring := ⟨w, none⟩
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if hhit : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hitList groups C r = true then
    have hhit' : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit b C r = true := by
      simpa only [DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit, hgroups] using hhit
    return ⟨true, by simp [killedFast, C, r, hhit']⟩
  else
    have hhitF : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit b C r = false := by
      have hf := Bool.eq_false_iff.mpr hhit
      simpa only [DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.hit, hgroups] using hf
    let fw := Fans.B18Actual.FanChart.word r
    if hzp : Zero.B18Actual.TenZeroPlan.blocked C fw = true then
      return ⟨true, by simp [killedFast, C, r, fw, hzp]⟩
    else
      have hzpF : Zero.B18Actual.TenZeroPlan.blocked C fw = false := Bool.eq_false_iff.mpr hzp
      let S := Stars.B18Actual.TenStarBudget.region C fw
      if hdeg : Degrees.B18Actual.TenLocalDegrees.possible S then
        have hdegF : (!decide (Degrees.B18Actual.TenLocalDegrees.possible S)) = false := by
          simp [hdeg]
        let m := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.buildMesh S
        if hcom : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.commonBlockedMesh m c r = true then
          have hc : Scalar.B18Actual.TenScalarDomain.commonBlocked c r = true := by
            simpa only [C, fw, S, m, DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.commonBlockedMesh_eq] using hcom
          return ⟨true, by simp [killedFast, r, hc]⟩
        else
          have hcomF : Scalar.B18Actual.TenScalarDomain.commonBlocked c r = false := by
            have hf := Bool.eq_false_iff.mpr hcom
            simpa only [C, fw, S, m, DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.commonBlockedMesh_eq] using hf
          let mid ← DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh.singleMesh C r m rfl
          if hsm : mid.val = true then
            have hstar : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleStar.blocked 2 5 C r = true :=
              mid.property.symm.trans hsm
            return ⟨true, by simp [killedFast, C, r, hstar]⟩
          else
            have hstarF : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleStar.blocked 2 5 C r = false := by
              rw [← mid.property]; exact Bool.eq_false_iff.mpr hsm
            let fs := Planar.Mesh.B18Actual.RawMesh.rows S
            if hfang : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastAngular.fails fs r = true then
              have hf' : lastFast c r = true := hfang
              return ⟨true, by simp [killedFast, r, hf']⟩
            else
              have hfangF : lastFast c r = false := Bool.eq_false_iff.mpr hfang
              return ⟨last c r, by
                simp only [killedFast, C, r, fw, S, hhitF, hzpF, hdegF, hcomF, hstarF, hfangF, Bool.false_or]⟩
      else
        return ⟨true, by simp [killedFast, C, r, fw, S, hdeg]⟩

def centerFastM (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book Bool := do
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if !DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C then
    return true
  else
    let b := DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.prepare DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenTerminal.oneCap C
    let groups := b.toList
    let cap := Caps.B18Actual.TenCapScore.limit 2 5 C
    let zeros := Caps.B18Actual.TenCapEmpty.book 2 5 C
    let di := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.degInfo C
    let gi := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.gateInfo C
    let si := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.sepInfo C
    let ei := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.emptyInfo zeros
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast
      (fun r => killedFast c b r.steps) (fun r => testFast2 c b groups rfl r.steps)
      di gi si ei true true cap none

def completeFast : Bool :=
  ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM centerFastM
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 2 5)).run {}).1

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (a : T.a=2) (b : T.b=5) (ea : ears D=0)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (book : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index) : killed c book ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=false:=by
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  have tag:=T.tag_ear.mpr ea
  have ring:(⟨((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),none⟩:Fans.B18Actual.FanChart.Ring)=R:=by
    change (⟨List.ofFn (steps W),none⟩:Fans.B18Actual.FanChart.Ring)=⟨List.ofFn (steps W),T.tag⟩
    rw [tag]
  have score:=T.score_ok
  rw [a,b,T.read] at score
  have deg:=Degrees.B18Actual.TenLocalDegrees.physical M T hb hm C src
  rw [T.read] at deg
  have scalar:=Stars.B18Actual.TenStarZero.physical M T hb hm ea C src B17.FullStars.FullStarRates.bare Option.none
    (B17.FullStars.FullStarSwitch.cost false) (B17.FullStars.FullStarSwitch.checked false)
  rw [T.read] at scalar
  have unpaid:Scalar.B18Actual.TenScalarDomain.commonBlocked c R=false:=by
    unfold Scalar.B18Actual.TenScalarDomain.commonBlocked
    change (match T.tag with | none=>_ | some _=>_)=false
    rw [tag]
    simpa only [Planar.B18Actual.MeasuredRing.measured,tag] using scalar
  have cells:=Zero.B18Actual.TenZeroExit.original M T hb hm c src
  rw [T.read] at cells
  have sparse:=DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.physical M T hb hm C src book
  have star:=DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleStar.original M T hb hm C src
  rw [a,b] at star
  have lens:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.original M T hb hm c src
  dsimp only [C] at deg sparse star
  simp only [killed,ring,preliminary,not_le_of_gt score,decide_false,deg,Bool.not_true,unpaid,cells,
    sparse,star,last,lens,Bool.false_or]

include hb in
theorem of_checked (hm : M.diagram.m=30) (a : T.a=2) (b : T.b=5) (ea : ears D=0)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (canon : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)=true) (ok : passes c=true) : False:=by
  have exact_run: (run c).val=true:=by simpa only [passes,canon,Bool.not_true,Bool.false_or] using ok
  let book:=DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.prepare DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenTerminal.oneCap (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
  let declared:=fun (r:Fans.B18Actual.FanChart.Ring)=>killed c book r.steps
  let pf:=Degrees.B18Actual.TenPrefixDegree.check (Degrees.B18Actual.TenPrefixDegree.info (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) none
  have all:DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.walk declared pf (Degrees.B18Actual.TenDegreeData.limit 2 5) none 10 18 []=true:=
    (run c).property.symm.trans exact_run
  have tag:=T.tag_ear.mpr ea
  have same:(⟨((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),none⟩:Fans.B18Actual.FanChart.Ring)=R:=by
    change (⟨List.ofFn (steps W),none⟩:Fans.B18Actual.FanChart.Ring)=⟨List.ofFn (steps W),T.tag⟩
    rw [tag]
  obtain ⟨len,total,small⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have present:=Scalar.B18Actual.TenScalarDomain.widths_complete ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps) small
  rw [len,total] at present
  have full:=T.score_ok
  rw [a,b,T.read,←same] at full
  have degree:=Degrees.B18Actual.TenLocalDegrees.physical M T hb hm (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) src
  rw [T.read,←same] at degree
  have keep (x y:List Nat) (split:[]++((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=x++y):pf x=true:=by
    apply Degrees.B18Actual.TenPrefixDegree.required _ _ x y
    have eq:((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=x++y:=split
    simpa only [eq] using degree
  have sound:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.member declared pf (Degrees.B18Actual.TenDegreeData.limit 2 5) none 10 18 [] ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps) present
    (by simp [Scalar.B18Actual.TenScalarDomain.tags]) full keep all
  have fail:=original M T hb hm a b ea c src book
  change killed c book ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=true at sound
  rw [sound] at fail
  exact Bool.noConfusion fail

include hb in
theorem originalFast (hm : M.diagram.m = 30) (a : T.a = 2) (b : T.b = 5) (ea : ears D = 0)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c = Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (book : DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.Index) :
    killedFast c book ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps) = false := by
  have h := original M T hb hm a b ea c src book
  simp only [killed, preliminary, Bool.or_eq_false_iff] at h
  have tag := T.tag_ear.mpr ea
  have ring : (⟨(Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps, none⟩ : Fans.B18Actual.FanChart.Ring) = R := by
    change (⟨List.ofFn (steps W), none⟩ : Fans.B18Actual.FanChart.Ring) = ⟨List.ofFn (steps W), T.tag⟩
    rw [tag]
  have hfast : lastFast c R = false := by
    rw [lastFast, Scalar.B18Actual.TenScalarDomain.source M T c src]
    obtain ⟨A⟩ := Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
    exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastAngular.fails_false A R
  simp only [killedFast, ring, hfast]
  grind

include hb in
theorem of_checkedFast (hm : M.diagram.m = 30) (a : T.a = 2) (b : T.b = 5) (ea : ears D = 0)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (on : c ∈ DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 5)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c = Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (canon : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) = true)
    (ok : completeFast = true) : False := by
  obtain ⟨bk, hcenter⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem
    centerFastM (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 2 5) {} ok
    c (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.mem_choiceList on)
  unfold centerFastM at hcenter
  dsimp only at hcenter
  rw [canon, Bool.not_true, ite_eq_right (by decide : ¬(false = true))] at hcenter
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let book := DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleIndex.prepare DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenTerminal.oneCap C
  have tag := T.tag_ear.mpr ea
  have same : (⟨((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps), none⟩ : Fans.B18Actual.FanChart.Ring) = R := by
    change (⟨List.ofFn (steps W), none⟩ : Fans.B18Actual.FanChart.Ring) = ⟨List.ofFn (steps W), T.tag⟩
    rw [tag]
  obtain ⟨hlen, hsum, small⟩ := Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have present := Scalar.B18Actual.TenScalarDomain.widths_complete (R).steps small
  rw [hlen, hsum] at present
  have hscore := Caps.B18Actual.TenCapScore.original M T hb hm C src
  rw [a, b, T.read, ← same] at hscore
  have hdeg := Degrees.B18Actual.TenLocalDegrees.physical M T hb hm C src
  rw [T.read, ← same] at hdeg
  have hempty : Caps.B18Actual.TenCapEmpty.check (Caps.B18Actual.TenCapEmpty.book 2 5 C) none (R).steps = true := by
    have he := Caps.B18Actual.TenCapEmpty.required M T hb hm C src (R).steps [] (by simp)
    rwa [a, b, tag] at he
  have hgate := DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator.physical M T hb hm C src
  rw [T.read, ← same] at hgate
  have hsep : ∀ r ∈ Separator.B18Actual.TenSeparatorFast.fastRules C,
      r.a < r.b ∧ r.b < 10 ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word ⟨(R).steps, none⟩) r.b -
        «prefix» (Fans.B18Actual.FanChart.word ⟨(R).steps, none⟩) (r.a + 1)) = false ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word ⟨(R).steps, none⟩) (r.b + 1) -
        «prefix» (Fans.B18Actual.FanChart.word ⟨(R).steps, none⟩) r.a) = false := by
    intro r hr
    have hp := Separator.B18Actual.TenSeparatorFast.fastRules_physical M T hb hm C src r hr
    rwa [T.read, ← same] at hp
  have sound := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast_member
    (fun r => killedFast c book r.steps) (fun r => testFast2 c book book.toList rfl r.steps)
    C (Caps.B18Actual.TenCapEmpty.book 2 5 C) true true
    (Caps.B18Actual.TenCapScore.limit 2 5 C) none
    (R).steps hlen hsum present (by simp [Scalar.B18Actual.TenScalarDomain.tags])
    hscore hdeg hempty (fun _ => hgate) (fun _ => hsep) bk hcenter
  have fail := originalFast M T hb hm a b ea c src book
  change killedFast c book (R).steps = true at sound
  rw [sound] at fail
  exact Bool.noConfusion fail

end
end DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleAll
