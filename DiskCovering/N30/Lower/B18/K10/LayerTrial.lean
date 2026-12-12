module

public import DiskCovering.N30.Lower.B18.K10.ReceiverScan
public import DiskCovering.N30.Lower.B18.K10.Caps.Empty
public import DiskCovering.N30.Lower.B18.K10.FastMesh
public import DiskCovering.N30.Lower.B18.K10.FastScan
public import DiskCovering.N30.Lower.B18.K10.OneEarFast
public import DiskCovering.N30.Lower.B18.K10.FastAngular
meta import DiskCovering.N30.Lower.B18.K10.FastMesh
meta import DiskCovering.N30.Lower.B18.K10.FastScan
meta import DiskCovering.N30.Lower.B18.K10.OneEarFast
meta import DiskCovering.N30.Lower.B18.K10.FastAngular

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan Stars.B18Actual.TenStarRates
open scoped BigOperators Classical

/-- These two sums only use the twelve central faces and the ten shell edges. -/
def quote (C : Finset Tile) (b : Bool) : Option ℚ:=
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  let ts:=Pairs.B18Actual.TenPairPlan.plan C b
  let cover:=ts.flatMap Pairs.B18Actual.TenPairPlan.tiles
  if decide (F.card=22 ∧ cover.Nodup ∧ cover.toFinset=F) && ts.all (Pairs.B18Actual.TenPairPlan.valid b)
  then some ((ts.map (Pairs.B18Actual.TenPairPlan.fare b)).sum) else none

def uses (x : Option ℚ) (y : ℚ) := match x with | none=>false | some q=>decide (q<y)

theorem quote_exact (C : Finset Tile) (b : Bool) (y : ℚ) :
    uses (quote C b) y=Pairs.B18Actual.TenPairPlan.checkAt C b y:=by
  unfold quote Pairs.B18Actual.TenPairPlan.checkAt
  dsimp only
  split <;> simp_all [uses]

structure Shelf where
  low : Option ℚ
  high : Option ℚ
  sides : List Separator.B18Actual.TenSeparatorScan.Rule

def prepare (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) : Shelf:=
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  ⟨quote C false,quote C true,Separator.B18Actual.TenSeparatorScan.rules C⟩

def pair (table : Shelf) (w : Word) :=
  uses table.high (Pairs.B18Actual.TenPairReceivers.budget true w) || uses table.low (Pairs.B18Actual.TenPairReceivers.budget false w)

theorem pair_exact (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (w : Word) :
    pair (prepare c) w=Pairs.B18Actual.TenPairReceivers.blocked c w:=by
  simp [pair,prepare,Pairs.B18Actual.TenPairReceivers.blocked,quote_exact]

def structural (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (table : Shelf) (r : Fans.B18Actual.FanChart.Ring) :=
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let w:=Fans.B18Actual.FanChart.word r
  pair table w || !Degrees.B18Actual.TenLocalDegrees.possible (region C w) ||
    !DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator.gate (region C w) || Separator.B18Actual.TenSeparatorScan.hits C w table.sides ||
    (r.ear.isNone && a==3 && b==4 && decide (∀i,steps w i<3)) ||
    Zero.B18Actual.TenZeroPlan.blocked C w || Scalar.B18Actual.TenScalarDomain.commonBlocked c r

def late (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  let fs:=Scalar.B18Actual.TenScalarDomain.measuredRows c r
  K8.B18Actual.EightPath.check fs || !DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.permitted fs r || Terminal.B18Actual.TenTerminals.blocked a b c r ||
    Marked.B18Actual.TenMarkedHats.blocked a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r ||
    !(Finset.univ : Finset (Fin 4)).checkAll (fun i=>
      !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i && !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i) ||
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.fails fs r ||
    (a==3 && b==4 && Force.B18Actual.TenForceRows.blocked (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r Force.B18Actual.TenForceFees.prices)

def killed (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (table : Shelf) (r : Fans.B18Actual.FanChart.Ring) :=
  structural a b c table r || Empty.B18Actual.TenEmptyBanks.gate a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) ||
    Types.B18Actual.TenTypedFree.hit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r || Marked.B18Actual.TenMovedMarked.hits a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r ||
    late a b c r

theorem physical (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring)
    (good : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible a b c r=true) : killed a b c (prepare c) r=false:=by
  have assumptions:=good
  simp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible,Scalar.B18Actual.TenScalarDomain.permitted,Bool.and_eq_true] at assumptions
  have p:Pairs.B18Actual.TenPairReceivers.blocked c (Fans.B18Actual.FanChart.word r)=false:=by grind
  have d:Degrees.B18Actual.TenLocalDegrees.possible (region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r))=true:=by grind
  have s:DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator.gate (region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r))=true:=by grind
  have cuts:Separator.B18Actual.TenSeparatorScan.hits (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r)
      (Separator.B18Actual.TenSeparatorScan.rules (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))=false:=by grind
  have corners:Zero.B18Actual.TenZeroPlan.blocked (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r)=false:=by grind
  have stars:Scalar.B18Actual.TenScalarDomain.commonBlocked c r=false:=by grind
  have typed:Types.B18Actual.TenTypedFree.hit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r=false:=by grind
  have marked:Marked.B18Actual.TenMovedMarked.hits a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r=false:=by grind
  have empty:Empty.B18Actual.TenEmptyBanks.gate a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r)=false:=by grind
  have room:r.ear=none → (a=3 ∧ b=4 ∨ a=3 ∧ b=5 ∨ a=4 ∧ b=4) → ∃i,3≤steps (Fans.B18Actual.FanChart.word r) i:=by
    apply of_decide_eq_true
    grind
  have notFlat:(r.ear.isNone && a==3 && b==4 && decide (∀i,steps (Fans.B18Actual.FanChart.word r) i<3))=false:=by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨u,small⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨u,bb⟩:=Bool.and_eq_true_iff.mp u
    obtain ⟨tag,aa⟩:=Bool.and_eq_true_iff.mp u
    have free:r.ear=none:=by
      cases e:r.ear with
      | none=>rfl
      | some v=>simp [e] at tag
    obtain ⟨i,large⟩:=room free (Or.inl ⟨eq_of_beq aa,eq_of_beq bb⟩)
    exact (Nat.not_lt_of_ge large) (of_decide_eq_true small i)
  have last:late a b c r=false:=by
    have ang:DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.permitted (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r=true:=by grind
    have l:DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r=false:=by grind
    have far:K8.B18Actual.EightPath.check (Scalar.B18Actual.TenScalarDomain.measuredRows c r)=false:=by grind
    have term:Terminal.B18Actual.TenTerminals.blocked a b c r=false:=by grind
    have hats:Marked.B18Actual.TenMarkedHats.blocked a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r=false:=by grind
    have costs:(Finset.univ : Finset (Fin 4)).checkAll (fun i=>
      !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i && !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i)=true:=by grind
    have strong:(a==3 && b==4 && Force.B18Actual.TenForceRows.blocked (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r Force.B18Actual.TenForceFees.prices)=false:=by grind
    simp only [late,ang,l,far,term,hats,costs,strong,Bool.not_true,Bool.false_or]
  have rules:(prepare c).sides=Separator.B18Actual.TenSeparatorScan.rules (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c):=rfl
  simp only [killed,structural,pair_exact,p,d,s,rules,cuts,corners,stars,empty,last,
    notFlat,typed,marked,Bool.not_true,Bool.or_false]

def structuralMesh (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (table : Shelf) (r : Fans.B18Actual.FanChart.Ring) (m : TenFastMesh.FastMesh) :=
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let w:=Fans.B18Actual.FanChart.word r
  pair table w || !Degrees.B18Actual.TenLocalDegrees.possible (region C w) ||
    !DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator.gate (region C w) || Separator.B18Actual.TenSeparatorScan.hits C w table.sides ||
    (r.ear.isNone && a==3 && b==4 && decide (∀i,steps w i<3)) ||
    Zero.B18Actual.TenZeroPlan.blocked C w || TenFastMesh.commonBlockedMesh m c r

def test (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (table : Shelf) (r : Fans.B18Actual.FanChart.Ring) :
    StateM Book (Computed (killed a b c table r)):=do
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let w:=Fans.B18Actual.FanChart.word r
  let m:=TenFastMesh.buildMesh (region C w)
  if early:structuralMesh a b c table r m=true then
    return ⟨true,by
      have hs : structural a b c table r = true := by
        simpa only [structural, structuralMesh, C, w, m, TenFastMesh.commonBlockedMesh_eq] using early
      simp [killed, hs]⟩
  else
    have no:structural a b c table r=false:=by
      have hf : structuralMesh a b c table r m = false := Bool.eq_false_iff.mpr early
      simpa only [structural, structuralMesh, C, w, m, TenFastMesh.commonBlockedMesh_eq] using hf
    let second←DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerFares.emptyBankMesh a b C w m rfl
    if paid:second.val=true then
      have on : Empty.B18Actual.TenEmptyBanks.gate a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r)=true:=second.property.symm.trans paid
      return ⟨true,by simp only [killed,no,on,Bool.false_or,Bool.true_or]⟩
    else
      have bad : Empty.B18Actual.TenEmptyBanks.gate a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r)=false:=by
        rw [←second.property];exact Bool.eq_false_iff.mpr paid
      let grade←DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerFares.freeMesh a b C r m rfl
      if paid:grade.val=true then
        have on : Types.B18Actual.TenTypedFree.hit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r=true:=grade.property.symm.trans paid
        return ⟨true,by simp only [killed,no,bad,on,Bool.false_or,Bool.true_or]⟩
      else
        have free : Types.B18Actual.TenTypedFree.hit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r=false:=by rw [←grade.property];exact Bool.eq_false_iff.mpr paid
        let marked←DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerFares.movedMesh a b C r m rfl
        have mp : Marked.B18Actual.TenMovedMarked.hits a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r=marked.val:=marked.property.symm
        return ⟨marked.val || late a b c r,by
          simp only [killed,no,bad,free,mp,Bool.false_or]⟩

def rootWith (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (cap : Int) (zeros : List Caps.B18Actual.TenCapEmpty.Cut) (t : Tag) :=
  let table:=prepare c
  let structureAt:=Degrees.B18Actual.TenPrefixDegree.info (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
  let allowed:=fun p=>Degrees.B18Actual.TenPrefixDegree.check structureAt t p && Caps.B18Actual.TenCapEmpty.check zeros t p
  ((eval (killed a b c table) (test a b c table) allowed cap t 10 18 []).run {}).1

def root (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (t : Tag) :=
  rootWith a b c (Caps.B18Actual.TenCapScore.limit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) (Caps.B18Actual.TenCapEmpty.book a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) t

/-- Lightweight shelf without eager `TenSeparatorScan.rules` precomputation. -/
structure FastShelf where
  low : Option ℚ
  high : Option ℚ
  incC : Array Nat
  rowsC : List (List Nat)

def prepareFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) : FastShelf :=
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  ⟨quote C false, quote C true, TenFastAngular.fastIncidence C, Planar.Mesh.B18Actual.RawMesh.rows C⟩

def pairFast (table : FastShelf) (w : Word) :=
  uses table.high (Pairs.B18Actual.TenPairReceivers.budget true w) || uses table.low (Pairs.B18Actual.TenPairReceivers.budget false w)

theorem pairFast_eq (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (w : Word) :
    pairFast (prepareFast c) w = Pairs.B18Actual.TenPairReceivers.blocked c w := by
  simp [pairFast, prepareFast, Pairs.B18Actual.TenPairReceivers.blocked, quote_exact]

def pairBound (b : Bool) (x : Option ℚ) : Option Int :=
  match x with
  | none => none
  | some q =>
    let base : ℚ := (8.09 + 2 * Pairs.B18Actual.TenPairAxis.q b) * (2 * 3.141592) - 18 * 1.5968
    some (⌊10000 * (q - base)⌋ + 1)

def capWithPair (cap : Int) (table : FastShelf) : Int :=
  let c1 := match pairBound true table.high with | some m => min cap m | none => cap
  match pairBound false table.low with | some m => min c1 m | none => c1

theorem score_lt_capWithPair (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (w : Word) (cap : Int) (hcap : (Degrees.B18Actual.TenDegreeScore.score w : Int) < cap)
    (hpair : Pairs.B18Actual.TenPairReceivers.blocked c w = false) :
    (Degrees.B18Actual.TenDegreeScore.score w : Int) < capWithPair cap (prepareFast c) := by
  have hp : pairFast (prepareFast c) w = false := by rw [pairFast_eq]; exact hpair
  simp only [pairFast, Bool.or_eq_false_iff] at hp
  have hbound (b : Bool) (x : Option ℚ) (huse : uses x (Pairs.B18Actual.TenPairReceivers.budget b w) = false)
      (m : Int) (hm : pairBound b x = some m) :
      (Degrees.B18Actual.TenDegreeScore.score w : Int) < m := by
    cases x with
    | none => simp [pairBound] at hm
    | some q =>
      simp only [pairBound, Option.some.injEq] at hm
      subst hm
      simp only [uses, decide_eq_false_iff_not] at huse
      have hle : (Degrees.B18Actual.TenDegreeScore.score w : ℚ) ≤
          10000 * (q - ((8.09 + 2 * Pairs.B18Actual.TenPairAxis.q b) * (2 * 3.141592) - 18 * 1.5968)) := by
        unfold Pairs.B18Actual.TenPairReceivers.budget at huse
        linarith
      have hfl : (Degrees.B18Actual.TenDegreeScore.score w : Int) ≤
          ⌊10000 * (q - ((8.09 + 2 * Pairs.B18Actual.TenPairAxis.q b) * (2 * 3.141592) - 18 * 1.5968))⌋ :=
        Int.le_floor.mpr (by exact_mod_cast hle)
      omega
  unfold capWithPair
  cases h1 : pairBound true (prepareFast c).high with
  | none =>
    cases h2 : pairBound false (prepareFast c).low with
    | none => exact hcap
    | some m2 => exact lt_min hcap (hbound false _ hp.2 m2 h2)
  | some m1 =>
    have hc1 : (Degrees.B18Actual.TenDegreeScore.score w : Int) < min cap m1 :=
      lt_min hcap (hbound true _ hp.1 m1 h1)
    cases h2 : pairBound false (prepareFast c).low with
    | none => exact hc1
    | some m2 => exact lt_min hc1 (hbound false _ hp.2 m2 h2)

def earlyCheap (a b : Nat) (table : FastShelf) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let w := Fans.B18Actual.FanChart.word r
  pairFast table w || (r.ear.isNone && a == 3 && b == 4 && decide (∀ i, steps w i < 3))

/-- Hoisted `TenDirected.test` taking precomputed window matrices `M1` and `M2`. -/
def testDirectedM (M1 M2 : Planar.Phases.B18Actual.PhaseBounds.Matrix)
    (fs : List (List Nat)) (ws : List Nat) : Bool :=
  let es := Planar.Phases.B18Actual.PhaseRods.original fs ws
  let tbl := Planar.Phases.B18Actual.PhaseRods.conductTable es
  let g : Planar.Phases.B18Actual.PhaseBounds.Chord → Nat := fun a => tbl.getD a.val 0
  decide (ws.length = 156 ∧ K9.Shell.Unequal.B18Actual.NineUnequal.coeff es ≤ Planar.Phases.B18Actual.PhaseRods.unit) &&
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.attempt M1 g ||
     DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.attempt M2 g)

/-- Hoisted `TenForceRows.blocked`: computes `fs`, `M1`, `M2`, `fsWires` once per leaf and
`target`/`ids`/`mappedWires` once per mount rather than repeating for every weight book entry. -/
def blockedForceFast (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (book : List (List Nat)) : Bool :=
  let fs := Directed.B18Actual.TenDirectedRoles.rows C r
  if !(r.ear.isNone && DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits
      (Directed.B18Actual.TenDirectedRoles.frame r) fs (region C (Fans.B18Actual.FanChart.word r))) then
    false
  else
    let fsWires := K9.Shell.B18Actual.NineSource.wireRows fs
    let M1 := Lenses.B18Actual.LensWindows.closed fs
    let M2 := DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r
    (Terminal.B18Actual.TenTerminalGate.mounts r).any fun m =>
      let target := Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word r)
      let targetWires := K9.Shell.B18Actual.NineSource.wireRows target
      let ids := (fs.map (fun f => 48 + target.findIdx (fun t => t.toFinset == (f.map (Force.B18Actual.TenForceRows.move m)).toFinset))).toArray
      let map := fun x => if x < 48 then Force.B18Actual.TenForceRows.move m x else ids.getD (x - 48) 88
      let mappedWires := fsWires.map (fun e => (map e.1, map e.2))
      book.any fun w =>
        let bk := Std.HashMap.ofList (targetWires.zip w)
        let ws := mappedWires.map (fun e => bk.getD e 0)
        testDirectedM M1 M2 fs ws

theorem blockedForceFast_eq (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (book : List (List Nat)) :
    blockedForceFast C r book = Force.B18Actual.TenForceRows.blocked C r book := by
  unfold blockedForceFast Force.B18Actual.TenForceRows.blocked
  dsimp only
  cases hg : (r.ear.isNone && DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits
      (Directed.B18Actual.TenDirectedRoles.frame r) (Directed.B18Actual.TenDirectedRoles.rows C r)
      (region C (Fans.B18Actual.FanChart.word r)))
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have hmatch (m : Terminal.B18Actual.TenTerminalGate.Mount) (w : List Nat) :
        let fs := Directed.B18Actual.TenDirectedRoles.rows C r
        let target := Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word r)
        let targetWires := K9.Shell.B18Actual.NineSource.wireRows target
        let ids := (fs.map (fun f => 48 + target.findIdx (fun t => t.toFinset == (f.map (Force.B18Actual.TenForceRows.move m)).toFinset))).toArray
        let map := fun x => if x < 48 then Force.B18Actual.TenForceRows.move m x else ids.getD (x - 48) 88
        let bk := Std.HashMap.ofList (targetWires.zip w)
        testDirectedM (Lenses.B18Actual.LensWindows.closed fs) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r) fs
          (((K9.Shell.B18Actual.NineSource.wireRows fs).map (fun e => (map e.1, map e.2))).map (fun e => bk.getD e 0)) =
        Force.B18Actual.TenForceRows.«matches» C r w m := by
      dsimp only
      have hws : (((K9.Shell.B18Actual.NineSource.wireRows (Directed.B18Actual.TenDirectedRoles.rows C r)).map
          (fun e =>
            let fs := Directed.B18Actual.TenDirectedRoles.rows C r
            let target := Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word r)
            let ids := (fs.map (fun f => 48 + target.findIdx (fun t => t.toFinset == (f.map (Force.B18Actual.TenForceRows.move m)).toFinset))).toArray
            let map := fun x => if x < 48 then Force.B18Actual.TenForceRows.move m x else ids.getD (x - 48) 88
            (map e.1, map e.2))).map
          (fun e => (Std.HashMap.ofList ((K9.Shell.B18Actual.NineSource.wireRows (Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word r))).zip w)).getD e 0)) =
          Force.B18Actual.TenForceRows.weights C r m (Directed.B18Actual.TenDirectedRoles.rows C r) w := by
        rw [List.map_map]
        rfl
      rw [hws]
      rfl
    constructor
    · rintro ⟨m, hm, w, hw, hok⟩
      exact ⟨w, hw, m, hm, (hmatch m w).symm.trans hok⟩
    · rintro ⟨w, hw, m, hm, hok⟩
      exact ⟨m, hm, w, hw, (hmatch m w).trans hok⟩

/-- Combined `TenDirected.attempt` and `TenTension.passes` on precomputed `M1`, `M2`, and Schur table. -/
def testDirectedPairM (M1 M2 : Planar.Phases.B18Actual.PhaseBounds.Matrix)
    (fs : List (List Nat)) (ws : List Nat) : Bool :=
  let es := Planar.Phases.B18Actual.PhaseRods.original fs ws
  if decide (ws.length = 156 ∧ K9.Shell.Unequal.B18Actual.NineUnequal.coeff es ≤ Planar.Phases.B18Actual.PhaseRods.unit) then
    let tbl := Planar.Phases.B18Actual.PhaseRods.conductTable es
    let g : Planar.Phases.B18Actual.PhaseBounds.Chord → Nat := fun a => tbl.getD a.val 0
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.attempt M1 g ||
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.attempt M2 g ||
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes M1 g ||
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes M2 g
  else false

private theorem testDirectedPairM_eq (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) (ws : List Nat) :
    testDirectedPairM (Lenses.B18Actual.LensWindows.closed fs)
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r) fs ws =
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.testWith
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.attempt fs r ws ||
     DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.testWith
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes fs r ws) := by
  unfold testDirectedPairM DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.testWith
  dsimp only
  cases decide (ws.length = 156 ∧ K9.Shell.Unequal.B18Actual.NineUnequal.coeff
      (Planar.Phases.B18Actual.PhaseRods.original fs ws) ≤ Planar.Phases.B18Actual.PhaseRods.unit) <;>
    simp [Bool.or_assoc]

def anyWeights (p : List Nat → Bool) (w1 w2 w3 w4 : List Nat) : Bool :=
  p w1 ||
  (if w2 == w1 then false else p w2) ||
  (if w3 == w1 || w3 == w2 then false else p w3) ||
  (if w4 == w1 || w4 == w2 || w4 == w3 then false else p w4)

private theorem anyWeights_eq (p : List Nat → Bool) (w1 w2 w3 w4 : List Nat) :
    anyWeights p w1 w2 w3 w4 = (p w1 || p w2 || p w3 || p w4) := by
  unfold anyWeights
  cases h1 : p w1
  · simp only [Bool.false_or]
    cases h21 : (w2 == w1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : p w2
      · simp only [Bool.false_or]
        cases h31 : (w3 == w1)
        · cases h32 : (w3 == w2)
          · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            cases h3 : p w3
            · simp only [Bool.false_or]
              cases h41 : (w4 == w1)
              · cases h42 : (w4 == w2)
                · cases h43 : (w4 == w3)
                  · simp
                  · have h : w4 = w3 := beq_iff_eq.mp h43; simp [h, h3]
                · have h : w4 = w2 := beq_iff_eq.mp h42; simp [h, h2]
              · have h : w4 = w1 := beq_iff_eq.mp h41; simp [h, h1]
            · simp
          · have h : w3 = w2 := beq_iff_eq.mp h32
            simp only [Bool.false_or, ↓reduceIte, h, h2, Bool.false_or]
            cases h41 : (w4 == w1)
            · cases h42 : (w4 == w2)
              · simp
              · have h' : w4 = w2 := beq_iff_eq.mp h42; simp [h', h2]
            · have h' : w4 = w1 := beq_iff_eq.mp h41; simp [h', h1]
        · have h : w3 = w1 := beq_iff_eq.mp h31
          simp only [Bool.true_or, ↓reduceIte, h, h1, Bool.false_or]
          cases h41 : (w4 == w1)
          · cases h42 : (w4 == w2)
            · simp
            · have h' : w4 = w2 := beq_iff_eq.mp h42; simp [h', h2]
          · have h' : w4 = w1 := beq_iff_eq.mp h41; simp [h', h1]
      · simp
    · have h : w2 = w1 := beq_iff_eq.mp h21
      simp only [↓reduceIte, h, h1, Bool.false_or]
      cases h31 : (w3 == w1)
      · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        cases h3 : p w3
        · simp only [Bool.false_or]
          cases h41 : (w4 == w1)
          · cases h43 : (w4 == w3)
            · simp
            · have h' : w4 = w3 := beq_iff_eq.mp h43; simp [h', h3]
          · have h' : w4 = w1 := beq_iff_eq.mp h41; simp [h', h1]
        · simp
      · have h3e : w3 = w1 := beq_iff_eq.mp h31
        simp only [Bool.or_self, ↓reduceIte, h3e, h1, Bool.false_or]
        cases h41 : (w4 == w1)
        · simp
        · have h' : w4 = w1 := beq_iff_eq.mp h41; simp [h', h1]
  · simp

/-- Fast primary four-bank directed and tension check using only direct `weights`. -/
def directedBaseFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let fs := Directed.B18Actual.TenDirectedRoles.rows C r
  if !DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits
      (Directed.B18Actual.TenDirectedRoles.frame r) fs (region C (Fans.B18Actual.FanChart.word r)) then
    false
  else
    let M1 := Lenses.B18Actual.LensWindows.closed fs
    let M2 := DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r
    (List.finRange 4).any fun i =>
      let bk := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank i
      testDirectedPairM M1 M2 fs (Directed.B18Actual.TenDirectedRoles.weights bk C r)

/-- Lazy fallback four-bank directed check for reflected/swapped weight symmetries, only run if all primary checks fail. -/
def directedExtraFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let fs := Directed.B18Actual.TenDirectedRoles.rows C r
  if !DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits
      (Directed.B18Actual.TenDirectedRoles.frame r) fs (region C (Fans.B18Actual.FanChart.word r)) then
    false
  else
    let M1 := Lenses.B18Actual.LensWindows.closed fs
    let M2 := DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r
    (List.finRange 4).any fun i =>
      let bk := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank i
      let w1 := Directed.B18Actual.TenDirectedRoles.weights bk C r
      let w2 := Directed.B18Actual.TenDirectedRoles.weightsMirror bk C r
      if w2 != w1 && testDirectedPairM M1 M2 fs w2 then true
      else
        let w3 := Directed.B18Actual.TenDirectedRoles.weightsSwap bk C r
        if w3 != w1 && w3 != w2 && testDirectedPairM M1 M2 fs w3 then true
        else
          let w4 := Directed.B18Actual.TenDirectedRoles.weightsMirrorSwap bk C r
          w4 != w1 && w4 != w2 && w4 != w3 && testDirectedPairM M1 M2 fs w4

/-- Hoisted four-bank directed and tension check sharing `fs`, `fits`, `M1`, `M2`, and Schur tables. -/
def directedAllFast (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let fs := Directed.B18Actual.TenDirectedRoles.rows C r
  if !DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits
      (Directed.B18Actual.TenDirectedRoles.frame r) fs (region C (Fans.B18Actual.FanChart.word r)) then
    false
  else
    let M1 := Lenses.B18Actual.LensWindows.closed fs
    let M2 := DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r
    (List.finRange 4).any fun i =>
      let bk := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank i
      anyWeights (testDirectedPairM M1 M2 fs)
        (Directed.B18Actual.TenDirectedRoles.weights bk C r)
        (Directed.B18Actual.TenDirectedRoles.weightsMirror bk C r)
        (Directed.B18Actual.TenDirectedRoles.weightsSwap bk C r)
        (Directed.B18Actual.TenDirectedRoles.weightsMirrorSwap bk C r)

private theorem directedBase_or_extra (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (r : Fans.B18Actual.FanChart.Ring) :
    (directedBaseFast c r || directedExtraFast c r) = directedAllFast c r := by
  unfold directedBaseFast directedExtraFast directedAllFast
  dsimp only
  set C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  set fs := Directed.B18Actual.TenDirectedRoles.rows C r
  cases hfit : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits
      (Directed.B18Actual.TenDirectedRoles.frame r) fs (region C (Fans.B18Actual.FanChart.word r))
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, anyWeights]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, hi, by simp [h]⟩
      · exact ⟨i, hi, by grind⟩
    · rintro ⟨i, hi, h⟩
      by_cases h1 : testDirectedPairM (Lenses.B18Actual.LensWindows.closed fs)
          (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r) fs
          (Directed.B18Actual.TenDirectedRoles.weights (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank i) C r) = true
      · exact Or.inl ⟨i, hi, h1⟩
      · exact Or.inr ⟨i, hi, by grind⟩

private theorem directedAllFast_eq (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (r : Fans.B18Actual.FanChart.Ring) :
    directedAllFast c r =
    !(Finset.univ : Finset (Fin 4)).checkAll (fun i =>
      !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i &&
      !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i) := by
  unfold directedAllFast
  dsimp only
  set C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  set fs := Directed.B18Actual.TenDirectedRoles.rows C r
  cases hfit : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits
      (Directed.B18Actual.TenDirectedRoles.frame r) fs (region C (Fans.B18Actual.FanChart.word r))
  · simp only [Bool.not_false, ↓reduceIte]
    symm
    rw [Bool.not_eq_false']
    apply (Finset.checkAll_eq_true _ _).mpr
    intro i _
    simp [DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks,
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith, C, fs, hfit]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    have hstep (i : Fin 4) :
        (let bk := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank i
         let M1 := Lenses.B18Actual.LensWindows.closed fs
         let M2 := DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.matrix fs r
         anyWeights (testDirectedPairM M1 M2 fs)
           (Directed.B18Actual.TenDirectedRoles.weights bk C r)
           (Directed.B18Actual.TenDirectedRoles.weightsMirror bk C r)
           (Directed.B18Actual.TenDirectedRoles.weightsSwap bk C r)
           (Directed.B18Actual.TenDirectedRoles.weightsMirrorSwap bk C r)) =
        (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i ||
         DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i) := by
      dsimp only
      set bk := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank i
      set ws1 := Directed.B18Actual.TenDirectedRoles.weights bk C r
      set ws2 := Directed.B18Actual.TenDirectedRoles.weightsMirror bk C r
      set ws3 := Directed.B18Actual.TenDirectedRoles.weightsSwap bk C r
      set ws4 := Directed.B18Actual.TenDirectedRoles.weightsMirrorSwap bk C r
      rw [anyWeights_eq, testDirectedPairM_eq, testDirectedPairM_eq, testDirectedPairM_eq, testDirectedPairM_eq]
      simp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks,
        DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith, C, fs, bk, ws1, ws2, ws3, ws4, hfit, Bool.true_and]
      grind
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
      rw [hstep i] at hi
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hall
      have hi' := (Finset.checkAll_eq_true _ _).mp hall i (Finset.mem_univ i)
      cases h1 : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i <;>
        cases h2 : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith
          DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i <;>
        simp [h1, h2] at hi hi'
    · intro h
      rw [Bool.not_eq_true'] at h
      have hne : ¬ (∀ i ∈ (Finset.univ : Finset (Fin 4)),
          (!DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i &&
           !DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith
            DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i) = true) := by
        intro hall
        have ht := (Finset.checkAll_eq_true _ _).mpr hall
        rw [ht] at h; exact Bool.noConfusion h
      push Not at hne
      obtain ⟨i, _, hi⟩ := hne
      apply List.any_eq_true.mpr
      refine ⟨i, List.mem_finRange i, ?_⟩
      rw [hstep i]
      cases h1 : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocks c r i <;>
        cases h2 : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith
          DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension.passes c r i <;>
        simp [h1, h2] at hi ⊢

/-- Reordered `late` check running fast killers (`TenAngular`, `TenLens`, `TenMarkedHats`) first
and hoisted `directedBaseFast` and `blockedForceFast` last; secondary reflected/swapped directed checks run lazily in `lateSlow`. -/
def lateFast (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let fs := Scalar.B18Actual.TenScalarDomain.measuredRows c r
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  Marked.B18Actual.TenMarkedHats.blocked a b C r ||
    Terminal.B18Actual.TenTerminals.blocked a b c r ||
    !DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.permitted fs r ||
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens.fails fs r ||
    K8.B18Actual.EightPath.check fs ||
    directedBaseFast c r ||
    (a == 3 && b == 4 && blockedForceFast C r Force.B18Actual.TenForceFees.prices)

private theorem or8_perm : ∀ a b c d e1 e2 f g : Bool,
    (d || c || b || f || a || e1 || g || e2) = (a || b || c || d || (e1 || e2) || f || g) := by decide

theorem lateFast_or_extra_eq (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :
    (lateFast a b c r || directedExtraFast c r) = late a b c r := by
  unfold lateFast late
  dsimp only
  rw [blockedForceFast_eq, ← directedAllFast_eq, ← directedBase_or_extra]
  exact or8_perm _ _ _ _ _ _ _ _

def lateSlow (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let w := Fans.B18Actual.FanChart.word r
  Zero.B18Actual.TenZeroPlan.blocked C w ||
    lateFast a b c r ||
    directedExtraFast c r

def killedFast (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (table : FastShelf) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  earlyCheap a b table r ||
    Marked.B18Actual.TenMarkedHats.blocked a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r ||
    Scalar.B18Actual.TenScalarDomain.commonBlocked c r ||
    TenFastAngular.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r ||
    Types.B18Actual.TenTypedFree.hit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r ||
    Marked.B18Actual.TenMovedMarked.hits a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r ||
    TenFastAngular.fastDirectedWith (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) table.incC table.rowsC r ||
    Empty.B18Actual.TenEmptyBanks.gate a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) ||
    TenFastAngular.fastDirectedRestWith (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) table.incC table.rowsC r ||
    lateSlow a b c r

theorem physicalFast (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring)
    (good : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible a b c r = true)
    (hfast : TenFastAngular.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r = false)
    (hdir : TenFastAngular.fastDirectedWith (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
      (prepareFast c).incC (prepareFast c).rowsC r = false)
    (hdirRest : TenFastAngular.fastDirectedRestWith (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
      (prepareFast c).incC (prepareFast c).rowsC r = false) :
    killedFast a b c (prepareFast c) r = false := by
  have h := physical a b c r good
  simp only [killed, structural, Bool.or_eq_false_iff] at h
  have hpf : pairFast (prepareFast c) (Fans.B18Actual.FanChart.word r) = false := h.1.1.1.1.1.1.1.1.1.1
  have hlate : (lateFast a b c r || directedExtraFast c r) = false := by
    rw [lateFast_or_extra_eq]; grind
  simp only [Bool.or_eq_false_iff] at hlate
  have hhats : Marked.B18Actual.TenMarkedHats.blocked a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r = false := by
    have hlf := hlate.1
    simp only [lateFast, Bool.or_eq_false_iff] at hlf
    exact hlf.1.1.1.1.1.1
  simp only [killedFast, earlyCheap, lateSlow, hpf, hlate.1, hlate.2, hhats, hfast, hdir, hdirRest, Bool.false_or]
  grind

def testFast (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (table : FastShelf) (r : Fans.B18Actual.FanChart.Ring) :
    StateM Book (Computed (killedFast a b c table r)) := do
  if hcheap : earlyCheap a b table r = true then
    return ⟨true, by simp [killedFast, hcheap]⟩
  else
    have hcheapF : earlyCheap a b table r = false := Bool.eq_false_iff.mpr hcheap
    let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
    let w := Fans.B18Actual.FanChart.word r
    if hhats : Marked.B18Actual.TenMarkedHats.blocked a b C r = true then
      return ⟨true, by simp [killedFast, C, hhats]⟩
    else
      have hhatsF : Marked.B18Actual.TenMarkedHats.blocked a b C r = false := Bool.eq_false_iff.mpr hhats
      let S := region C w
      let m := TenFastMesh.buildMesh S
      if hcom : DiskCovering.N30.Lower.B18.K10.OneEarFast.commonBlockedFast m c r = true then
        have hc : Scalar.B18Actual.TenScalarDomain.commonBlocked c r = true := by
          simpa only [C, w, S, m, DiskCovering.N30.Lower.B18.K10.OneEarFast.commonBlockedFast_eq] using hcom
        return ⟨true, by simp [killedFast, hcheapF, hc]⟩
      else
        have hcomF : Scalar.B18Actual.TenScalarDomain.commonBlocked c r = false := by
          have hf := Bool.eq_false_iff.mpr hcom
          simpa only [C, w, S, m, DiskCovering.N30.Lower.B18.K10.OneEarFast.commonBlockedFast_eq] using hf
        let fs := Planar.Mesh.B18Actual.RawMesh.rows S
        if hfang : TenFastAngular.fails fs r = true then
          have hf' : TenFastAngular.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r = true := hfang
          return ⟨true, by simp [killedFast, hf']⟩
        else
          have hfangF : TenFastAngular.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c r) r = false :=
            Bool.eq_false_iff.mpr hfang
          let grade ← DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerFares.freeMesh a b C r m rfl
          if paid : grade.val = true then
            have on : Types.B18Actual.TenTypedFree.hit a b C r = true := grade.property.symm.trans paid
            return ⟨true, by simp only [killedFast, hcheapF, hhatsF, hcomF, hfangF, C, on, Bool.false_or, Bool.true_or]⟩
          else
            have free : Types.B18Actual.TenTypedFree.hit a b C r = false := by
              rw [← grade.property]; exact Bool.eq_false_iff.mpr paid
            let marked ← DiskCovering.N30.Lower.B18.K10.OneEarFast.movedMeshFast a b C r m rfl
            if paid : marked.val = true then
              have on : Marked.B18Actual.TenMovedMarked.hits a b C r = true := marked.property.symm.trans paid
              return ⟨true, by simp only [killedFast, hcheapF, hhatsF, hcomF, hfangF, C, free, on, Bool.false_or, Bool.true_or]⟩
            else
              have badM : Marked.B18Actual.TenMovedMarked.hits a b C r = false := by
                rw [← marked.property]; exact Bool.eq_false_iff.mpr paid
              if hfdir : TenFastAngular.fastDirectedWith C table.incC table.rowsC r = true then
                return ⟨true, by simp [killedFast, C, hfdir]⟩
              else
                have hfdirF : TenFastAngular.fastDirectedWith C table.incC table.rowsC r = false :=
                  Bool.eq_false_iff.mpr hfdir
                let second ← DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerFares.emptyBankMesh a b C w m rfl
                have ep : Empty.B18Actual.TenEmptyBanks.gate a b C w = second.val := second.property.symm
                if hemp : second.val = true then
                  return ⟨true, by simp [killedFast, C, w, ep, hemp]⟩
                else
                  have hempF : Empty.B18Actual.TenEmptyBanks.gate a b C w = false := ep.trans (Bool.eq_false_iff.mpr hemp)
                  if hfdir2 : TenFastAngular.fastDirectedRestWith C table.incC table.rowsC r = true then
                    return ⟨true, by simp [killedFast, C, hfdir2]⟩
                  else
                    have hfdir2F : TenFastAngular.fastDirectedRestWith C table.incC table.rowsC r = false :=
                      Bool.eq_false_iff.mpr hfdir2
                    return ⟨lateSlow a b c r, by
                      simp only [killedFast, hcheapF, hhatsF, hcomF, hfangF, C, w, free, badM, hfdirF, hempF, hfdir2F, Bool.false_or]⟩

noncomputable section
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "R" => Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag

theorem closed_at (hm : M.diagram.m=30) (hb : M.diagram.B=18) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (w : ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)∈Scalar.B18Actual.TenScalarDomain.widths 10 18)
    (tag : T.tag∈Scalar.B18Actual.TenScalarDomain.tags ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)) (legal : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible T.a T.b c R=true)
    (paid : (root T.a T.b c T.tag).val=true) : False:=by
  let table:=prepare c
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let f:=fun p=>Degrees.B18Actual.TenPrefixDegree.check (Degrees.B18Actual.TenPrefixDegree.info C) T.tag p && Caps.B18Actual.TenCapEmpty.check (Caps.B18Actual.TenCapEmpty.book T.a T.b C) T.tag p
  let run:=root T.a T.b c T.tag
  let cap:=Caps.B18Actual.TenCapScore.limit T.a T.b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
  have all:walk (killed T.a T.b c table) f cap T.tag 10 18 []=true:=run.property.symm.trans paid
  have limit:=Caps.B18Actual.TenCapScore.original M T hb hm (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) src
  rw [T.read] at limit
  have deg:Degrees.B18Actual.TenLocalDegrees.possible (region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word R))=true:=by
    simp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible,Scalar.B18Actual.TenScalarDomain.permitted,Bool.and_eq_true] at legal
    grind
  have kept (x y : List Nat) (eq : []++((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=x++y):f x=true:=by
    have size:((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=x++y:=eq
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Degrees.B18Actual.TenPrefixDegree.required _ _ x y
      change Degrees.B18Actual.TenLocalDegrees.possible (region _ (Fans.B18Actual.FanChart.word ⟨((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),T.tag⟩))=true at deg
      simpa only [size] using deg
    · exact Caps.B18Actual.TenCapEmpty.required M T hb hm C src x y size
  have contradiction:=member (killed T.a T.b c table) f cap T.tag 10 18 [] ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps) w tag limit kept all
  have impossible:=physical T.a T.b c R legal
  change killed T.a T.b c table R=true at contradiction
  rw [impossible] at contradiction
  exact Bool.noConfusion contradiction

theorem closed_of_killedFast (hm : M.diagram.m = 30) (hb : M.diagram.B = 18)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c = DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (legal : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible T.a T.b c R = true)
    (contradiction : killedFast T.a T.b c (prepareFast c) R = true) :
    False := by
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  have hfast : TenFastAngular.fails (Scalar.B18Actual.TenScalarDomain.measuredRows c R) R = false := by
    rw [Scalar.B18Actual.TenScalarDomain.source M T c src]
    obtain ⟨A⟩ := Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
    exact TenFastAngular.fails_false A R
  have hdir : TenFastAngular.fastDirectedWith C (prepareFast c).incC (prepareFast c).rowsC R = false :=
    TenFastAngular.fastDirectedWith_original M T hb hm c src (prepareFast c).incC (prepareFast c).rowsC
      (fun i => by simp [prepareFast, TenFastAngular.fastIncidence, Array.getD, i.isLt]) rfl
  have hdirRest : TenFastAngular.fastDirectedRestWith C (prepareFast c).incC (prepareFast c).rowsC R = false :=
    TenFastAngular.fastDirectedRestWith_original M T hb hm c src (prepareFast c).incC (prepareFast c).rowsC
      (fun i => by simp [prepareFast, TenFastAngular.fastIncidence, Array.getD, i.isLt]) rfl
  have impossible := physicalFast T.a T.b c R legal hfast hdir hdirRest
  rw [impossible] at contradiction
  exact Bool.noConfusion contradiction

theorem closed_at_fast_with (hm : M.diagram.m = 30) (hb : M.diagram.B = 18)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c = DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (w : ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps) ∈ Scalar.B18Actual.TenScalarDomain.widths 10 18)
    (tag : T.tag ∈ Scalar.B18Actual.TenScalarDomain.tags ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps))
    (legal : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible T.a T.b c R = true)
    (buy : Fans.B18Actual.FanChart.Ring → Bool)
    (testLeaf : (r : Fans.B18Actual.FanChart.Ring) → StateM Book (Computed (buy r)))
    (himpl : buy R = true → killedFast T.a T.b c (prepareFast c) R = true)
    (book : Book)
    (paid : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast
      buy testLeaf
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.degInfo (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.gateInfo (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.sepInfo (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.emptyInfo (Caps.B18Actual.TenCapEmpty.book T.a T.b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)))
      true true (capWithPair (Caps.B18Actual.TenCapScore.limit T.a T.b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) (prepareFast c)) T.tag |>.run book).1 = true) :
    False := by
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  obtain ⟨hlen, hsum, _⟩ := Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have hscore0 := Caps.B18Actual.TenCapScore.original M T hb hm C src
  rw [T.read] at hscore0
  have hpair : Pairs.B18Actual.TenPairReceivers.blocked c (Fans.B18Actual.FanChart.word R) = false := by
    simp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible, Bool.and_eq_true] at legal
    grind
  have hscore := score_lt_capWithPair c (Fans.B18Actual.FanChart.word R) (Caps.B18Actual.TenCapScore.limit T.a T.b C) hscore0 hpair
  have hdeg : Degrees.B18Actual.TenLocalDegrees.possible (region C (Fans.B18Actual.FanChart.word R)) = true := by
    simp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible, Scalar.B18Actual.TenScalarDomain.permitted, Bool.and_eq_true] at legal
    grind
  have hgate : DiskCovering.N30.Lower.B18.K10.B18Actual.TenSeparator.gate (region C (Fans.B18Actual.FanChart.word R)) = true := by
    simp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible, Bool.and_eq_true] at legal
    grind
  have hempty : Caps.B18Actual.TenCapEmpty.check (Caps.B18Actual.TenCapEmpty.book T.a T.b C) T.tag (R).steps = true :=
    Caps.B18Actual.TenCapEmpty.required M T hb hm C src (R).steps [] (by simp)
  have hsep : ∀ r ∈ Separator.B18Actual.TenSeparatorFast.fastRules C,
      r.a < r.b ∧ r.b < 10 ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word R) r.b -
        «prefix» (Fans.B18Actual.FanChart.word R) (r.a + 1)) = false ∧
      r.mask.testBit («prefix» (Fans.B18Actual.FanChart.word R) (r.b + 1) -
        «prefix» (Fans.B18Actual.FanChart.word R) r.a) = false := by
    intro r hr
    have hp := Separator.B18Actual.TenSeparatorFast.fastRules_physical M T hb hm C src r hr
    rwa [T.read] at hp
  have contradiction := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast_member
    buy testLeaf
    C (Caps.B18Actual.TenCapEmpty.book T.a T.b C) true true
    (capWithPair (Caps.B18Actual.TenCapScore.limit T.a T.b C) (prepareFast c)) T.tag
    (R).steps hlen hsum w tag hscore hdeg hempty (fun _ => hgate) (fun _ => hsep) book paid
  exact closed_of_killedFast M T hm hb c src legal (himpl contradiction)

theorem closed_at_fast (hm : M.diagram.m = 30) (hb : M.diagram.B = 18)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c = DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (w : ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps) ∈ Scalar.B18Actual.TenScalarDomain.widths 10 18)
    (tag : T.tag ∈ Scalar.B18Actual.TenScalarDomain.tags ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps))
    (legal : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible T.a T.b c R = true)
    (book : Book)
    (paid : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast
      (killedFast T.a T.b c (prepareFast c)) (testFast T.a T.b c (prepareFast c))
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.degInfo (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.gateInfo (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.sepInfo (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.emptyInfo (Caps.B18Actual.TenCapEmpty.book T.a T.b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)))
      true true (capWithPair (Caps.B18Actual.TenCapScore.limit T.a T.b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) (prepareFast c)) T.tag |>.run book).1 = true) :
    False :=
  closed_at_fast_with M T hm hb c src w tag legal
    (killedFast T.a T.b c (prepareFast c)) (testFast T.a T.b c (prepareFast c)) (fun h => h) book paid

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial
