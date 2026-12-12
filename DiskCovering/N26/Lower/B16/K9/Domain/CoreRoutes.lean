module

public import DiskCovering.N26.Lower.B16.K9.Domain.RoleTable
public import DiskCovering.N26.Lower.B16.K9.Front.Selectors

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine Linked.Residual.B16NineLinked Linked.Blocks.Residual.B16NineLinked Winding.Residual.B16NineWinding Winding.Blocks.Residual.B16NineWinding Bare.Residual.B16Bare Exact.Certificate.CompactStream
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Ring.Residual.B16Ring

def coreRule (w : List Nat) (c q : Nat) := q==0 || Front.Residual.B16NineFront.stoppedAt w c ((q-1)%6) ((q-1)/6)

def checkRows (w : List Nat) : List Nat → List Nat → Bool
  | [],[] => true
  | c::cs,q::qs => coreRule w c q && checkRows w cs qs
  | _,_ => false

/-- Each word has one bare support matrix. All fillings are checked against its
same original angle coordinates and their own exact sector constraints. -/
def preparedRule (w : List Nat) (bare : Front.Residual.B16NineFront.CostMatrix) (c q : Nat) :=
  q==0 || if (q-1)%6=1 then !Front.Residual.B16NineFront.angularWith bare w c
    else Front.Residual.B16NineFront.stoppedAt w c ((q-1)%6) ((q-1)/6)

def preparedRows (w : List Nat) (bare : Front.Residual.B16NineFront.CostMatrix) : List Nat → List Nat → Bool
  | [],[] => true
  | c::cs,q::qs => preparedRule w bare c q && preparedRows w bare cs qs
  | _,_ => false

private theorem preparedRule_eq (w : List Nat) (c q : Nat) :
    preparedRule w (Front.Residual.B16NineFront.bareMatrix w) c q=coreRule w c q := by
  by_cases h : (q-1)%6=1
  · simp only [preparedRule,coreRule,h,ite_true,Front.Residual.B16NineFront.stoppedAt,Front.Residual.B16NineFront.angular]
  · simp only [preparedRule,coreRule,ite_eq_right h]

private theorem preparedRows_eq (w : List Nat) (cs qs : List Nat) :
    preparedRows w (Front.Residual.B16NineFront.bareMatrix w) cs qs=checkRows w cs qs := by
  induction cs generalizing qs with
  | nil => cases qs <;> rfl
  | cons c cs ih => cases qs <;> simp only [preparedRows,checkRows,preparedRule_eq,ih]

def unpaid : List Nat → List Nat → List Nat
  | c::cs,q::qs => if q=0 then c::unpaid cs qs else unpaid cs qs
  | _,_ => []

theorem uncharged {c : Nat} {w : List Nat} (no : ∀k i,Front.Residual.B16NineFront.stoppedAt w c k i≠true)
    {cs qs : List Nat} (mem : c∈cs) (ok : checkRows w cs qs=true) : c∈unpaid cs qs := by
  induction cs generalizing qs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons x xs ih =>
    cases qs with
    | nil => simp [checkRows] at ok
    | cons q qs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|hm
      · rcases Bool.or_eq_true_iff.mp head with free|paid
        · have zero : q=0 := beq_iff_eq.mp free
          simp [unpaid,zero]
        · exact False.elim (no _ _ paid)
      · have inside := ih hm tail
        cases q <;> simp [unpaid,inside]

structure CorePlan where
  w : List Nat
  roleIndex : Nat
  runs : List (Nat × Nat)

def CorePlan.actions (p : CorePlan) := p.runs.flatMap fun u => List.replicate u.1 u.2
def CorePlan.table (p : CorePlan) := sheets.toArray[p.roleIndex]?
def sources (t : RoleBook) := t.live.flatMap cores
def CorePlan.valid (p : CorePlan) := p.table.any (fun s =>
  (s.sig==signature (address p.w)) && preparedRows p.w (Front.Residual.B16NineFront.bareMatrix p.w) (sources s) p.actions)
def CorePlan.next (p : CorePlan) := (p.table.map (fun s => unpaid (sources s) p.actions)).getD []

theorem CorePlan.needs (p : CorePlan) (pass : p.valid=true) {m : Fin 512} {c : Nat}
    (top : c∈cores m) (geo : properties p.w m)
    (wind : ∀q∈packets,roleMatches m (address p.w) q.role≠true)
    (no : ∀k i,Front.Residual.B16NineFront.stoppedAt p.w c k i≠true) : c∈p.next := by
  cases h : p.table with
  | none => simp [CorePlan.valid,h] at pass
  | some s =>
    have here : s∈sheets := List.mem_of_getElem? (by simpa only [CorePlan.table,List.getElem?_toArray] using h)
    obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp here
    have full := List.all_eq_true.mp b.property s mem
    unfold CorePlan.valid at pass
    rw [h,Option.any_some] at pass
    obtain ⟨signatureOK,check⟩ := Bool.and_eq_true_iff.mp pass
    rw [preparedRows_eq] at check
    have active := s.contains full (beq_iff_eq.mp signatureOK) geo wind
    have source : c∈sources s := List.mem_flatMap.mpr ⟨m,active,top⟩
    have liveCore : c∈unpaid (sources s) p.actions :=
      uncharged (c:=c) (w:=p.w) (cs:=sources s) (qs:=p.actions) no source check
    rw [CorePlan.next,h,Option.map_some,Option.getD_some]
    exact liveCore

def readRun : Reader (Nat × Nat) := fun s => do
  let (a,s) ← readNat s
  let (b,s) ← readNat s
  return ((a,b),s)

def readPlan : Reader CorePlan := fun s => do
  let (word,s) ← readNat s
  let (ix,s) ← readNat s
  let (rs,s) ← readList readRun s
  return (⟨unpack 9 word,ix,rs⟩,s)

def plansOf (p : Payload) := (parse p (readList readPlan)).getD []
def corePass (p : Payload) : Bool :=
  match parse p (readList readPlan) with | none => false | some es => !es.isEmpty && es.all CorePlan.valid



open DiskCovering.N26.Lower.Candidate (Anchor)
open Candidate.Response (relative)
open DiskCovering.Exact.Root.IntegerDifferenceClosure (matrixGet matrixOfFn relax closeFrom)
open Front.Residual.B16NineFront (CostMatrix)

private def diagonalOK (matrix : CostMatrix) : Bool :=
  (List.finRange 16).all fun i => decide (0 ≤ matrixGet Ring.Residual.B16Ring.Metric.D0 matrix i i)

/-- A failed diagonal cannot recover under any subsequent relaxation. -/
private def closeWhileNonnegative : List Anchor → CostMatrix → Bool
  | [], matrix => diagonalOK matrix
  | k::ks, matrix => diagonalOK matrix && closeWhileNonnegative ks (relax Ring.Residual.B16Ring.Metric.D0 matrix k)

private theorem final_diag_le (ks : List Anchor) (M : CostMatrix) (i : Anchor) :
    matrixGet Ring.Residual.B16Ring.Metric.D0 (ks.foldl (relax Ring.Residual.B16Ring.Metric.D0) M) i i ≤ matrixGet Ring.Residual.B16Ring.Metric.D0 M i i := by
  induction ks generalizing M with
  | nil => exact le_rfl
  | cons k ks ih =>
    change matrixGet Ring.Residual.B16Ring.Metric.D0 (ks.foldl (relax Ring.Residual.B16Ring.Metric.D0) (relax Ring.Residual.B16Ring.Metric.D0 M k)) i i ≤ _
    refine (ih (relax Ring.Residual.B16Ring.Metric.D0 M k)).trans ?_
    rw [relax, DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
    exact min_le_left _ _

private theorem close_while_eq (ks : List Anchor) (M : CostMatrix) :
    closeWhileNonnegative ks M = diagonalOK (ks.foldl (relax Ring.Residual.B16Ring.Metric.D0) M) := by
  induction ks generalizing M with
  | nil => rfl
  | cons k ks ih =>
    simp only [closeWhileNonnegative, List.foldl_cons, ih]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    apply List.all_eq_true.mpr
    intro i hi
    exact decide_eq_true ((of_decide_eq_true (List.all_eq_true.mp h i hi)).trans
      (final_diag_le (k::ks) M i))

private def shellPins (g : Shell → Finset Anchor) : Vector (List Shell) 16 :=
  Vector.ofFn fun a => (List.finRange 9).filter fun i => decide (a ∈ g i)

private def sameGroup (pins : Vector (List Shell) 16) (a b : Anchor) : Bool :=
  (pins.get a).any fun i => (pins.get b).contains i

private def adjacentGroups (pins : Vector (List Shell) 16) (c : Nat) (a b : Anchor) : Bool :=
  (pins.get a).any fun i => (pins.get b).any fun j => decide (i≠j) && shellEdge c i j

private theorem same_group_eq (g : Shell → Finset Anchor) (a b : Anchor) :
    sameGroup (shellPins g) a b = samePinGroup g a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameGroup, samePinGroup, shellPins, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, List.any_eq_true,
    List.contains_iff_mem, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem adjacent_groups_eq (g : Shell → Finset Anchor) (c : Nat) (a b : Anchor) :
    adjacentGroups (shellPins g) c a b = adjacentPinGroups g c a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [adjacentGroups, adjacentPinGroups, shellPins, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
    List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, ha, j, hb, ne, edge⟩
    exact ⟨i, j, ⟨ne, ha, hb⟩, edge⟩
  · rintro ⟨i, j, ⟨ne, ha, hb⟩, edge⟩
    exact ⟨i, ha, j, hb, ne, edge⟩

private def sparseArc (pins : Vector (List Shell) 16) (c : Nat) (a b : Anchor) : Nat :=
  let k := (relative a b).val
  let d := min Ring.Residual.B16Ring.Metric.D0 (k*Ring.Residual.B16Ring.Metric.fee 0)
  if k≤8 then
    let six := if sameGroup pins a b then min d (Ring.Residual.B16Ring.Metric.fee 2) else d
    if adjacentGroups pins c a b then min six (Ring.Residual.B16Ring.Metric.fee 3) else six
  else d

private theorem sparse_arc_eq (g : Shell → Finset Anchor) (c : Nat) (a b : Anchor) :
    sparseArc (shellPins g) c a b = arcLimit g c a b := by
  simp only [sparseArc, arcLimit, same_group_eq, adjacent_groups_eq]

private def jointFast (bare : CostMatrix) (pins : Vector (List Shell) 16) (c : Nat) :=
  matrixOfFn (B:=16) fun a b => min (matrixGet Ring.Residual.B16Ring.Metric.D0 bare a b)
    ((sparseArc pins c a b:ℤ)-(if b<a then Ring.Residual.B16Ring.Metric.D0 else 0))

private theorem joint_fast_eq (bare : CostMatrix) (w : List Nat) (c : Nat) :
    jointFast bare (shellPins (Front.Residual.B16NineFront.sectors w)) c = Front.Residual.B16NineFront.jointWith bare w c := by
  unfold jointFast Front.Residual.B16NineFront.jointWith
  apply congrArg (matrixOfFn (B:=16))
  funext a b
  rw [sparse_arc_eq, windowMatrix, DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]


private def candidateArc (pins : Vector (List Shell) 16) (adjacent : Bool)
    (a b : Anchor) : Nat :=
  let k := (relative a b).val
  let d := min Ring.Residual.B16Ring.Metric.D0 (k*Ring.Residual.B16Ring.Metric.fee 0)
  if k≤8 then
    let same := if sameGroup pins a b then min d (Ring.Residual.B16Ring.Metric.fee 2) else d
    if adjacent then min same (Ring.Residual.B16Ring.Metric.fee 3) else same
  else d

private def cutFrom (bare : CostMatrix) (pins : Vector (List Shell) 16) (adjacent : Bool)
    (a b : Anchor) : ℤ :=
  min (matrixGet Ring.Residual.B16Ring.Metric.D0 bare a b)
    ((candidateArc pins adjacent a b:ℤ)-(if b<a then Ring.Residual.B16Ring.Metric.D0 else 0))

@[noinline] private def angularTemplate (bare : CostMatrix) (pins : Vector (List Shell) 16) :=
  DiskCovering.Exact.Certificate.FiniteTable.materialize fun (a b : Anchor) => (cutFrom bare pins false a b, cutFrom bare pins true a b)

private def chooseCut (costs : ℤ × ℤ) (adjacent : Unit → Bool) : ℤ :=
  if costs.1=costs.2 then costs.1 else if adjacent () then costs.2 else costs.1

private theorem choose_cut_eq (costs : ℤ × ℤ) (adjacent : Unit → Bool) :
    chooseCut costs adjacent = if adjacent () then costs.2 else costs.1 := by
  by_cases eq : costs.1=costs.2 <;> simp [chooseCut,eq]

private abbrev AngularTemplate := DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix (ℤ × ℤ) 16 16

private def loadJoint (template : AngularTemplate) (pins : Vector (List Shell) 16) (c : Nat) :=
  matrixOfFn (B:=16) fun a b =>
    chooseCut (template.get a b) (fun () => adjacentGroups pins c a b)

private theorem load_joint_eq (bare : CostMatrix) (pins : Vector (List Shell) 16) (c : Nat) :
    loadJoint (angularTemplate bare pins) pins c = jointFast bare pins c := by
  unfold loadJoint jointFast
  apply congrArg (matrixOfFn (B:=16))
  funext a b
  simp only [choose_cut_eq, angularTemplate, DiskCovering.Exact.Certificate.FiniteTable.materialize_get]
  cases h : adjacentGroups pins c a b <;> simp [cutFrom, candidateArc, sparseArc, h]

private def angularEarly (template : AngularTemplate) (pins : Vector (List Shell) 16) (c : Nat) : Bool :=
  closeWhileNonnegative (List.finRange 16) (loadJoint template pins c)

private theorem angular_early_eq (bare : CostMatrix) (w : List Nat) (c : Nat) :
    angularEarly (angularTemplate bare (shellPins (Front.Residual.B16NineFront.sectors w))) (shellPins (Front.Residual.B16NineFront.sectors w)) c = Front.Residual.B16NineFront.angularWith bare w c := by
  simp only [angularEarly, close_while_eq, load_joint_eq, joint_fast_eq, diagonalOK, Front.Residual.B16NineFront.angularWith, closeFrom]
  rfl


private def opposite (a : Anchor) : Anchor := ⟨(a.val+8)%16, by omega⟩

private theorem relative_eq_eight (a b : Anchor) :
    (relative a b).val=8 ↔ opposite a=b := by
  have ha := a.isLt
  have hb := b.isLt
  change (b.val+16-a.val)%16=8 ↔ _
  rw [Fin.ext_iff]
  dsimp [opposite]
  omega

private def pinLists (g : Shell → Finset Anchor) : Vector (List Anchor) 9 :=
  Vector.ofFn fun i => (List.finRange 16).filter fun a => decide (a ∈ g i)

private def ownPinsOK (pins : Vector (List Anchor) 9) (i : Shell) : Bool :=
  (pins.get i).all fun a => (pins.get i).all fun b => decide (¬long a b)

private theorem own_pins_eq (g : Shell → Finset Anchor) (i : Shell) :
    ownPinsOK (pinLists g) i =
      (List.finRange 16).all (fun a => (List.finRange 16).all fun b =>
        decide (a∈g i → b∈g i → ¬long a b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ownPinsOK, pinLists, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, List.all_eq_true, List.mem_filter,
    List.mem_finRange, true_and, true_implies, decide_eq_true_eq]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

private def separatePins (pins : Vector (List Anchor) 9) (i j : Shell) : Bool :=
  (pins.get i).all fun a => !(pins.get j).contains (opposite a)

private theorem separate_pins_eq (g : Shell → Finset Anchor) (i j : Shell) :
    separatePins (pinLists g) i j =
      (List.finRange 16).all (fun a => (List.finRange 16).all fun b =>
        decide (a∈g i → b∈g j → (relative a b).val≠8)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [separatePins, pinLists, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, List.all_eq_true,
    List.mem_filter, List.mem_finRange, true_and, true_implies, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, relative_eq_eight]
  constructor
  · rintro h a b ha hb rfl
    exact h a ha hb
  · intro h a ha hb
    exact h a (opposite a) ha hb rfl

private def guarded (w : List Nat) (i j : Shell) : Bool :=
  (List.finRange 16).all fun a => decide (a∈guards (address w) i →
    a∈guards (address w) j → finRotate 9 i=j ∨ finRotate 9 j=i)

private structure TopologyData where
  own : Bool
  pair : DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix Bool 9 9

@[noinline] private def prepareTopology (w : List Nat) (pins : Vector (List Anchor) 9) :
    TopologyData :=
  ⟨(List.finRange 9).all (ownPinsOK pins),
    DiskCovering.Exact.Certificate.FiniteTable.materialize fun i j => guarded w i j && separatePins pins i j⟩

private def topologyWith (data : TopologyData) (c : Nat) : Bool :=
  data.own && (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
    if i≠j ∧ shellEdge c i j=true then data.pair.get i j else true

private theorem topology_with_eq (w : List Nat) (c : Nat) :
    topologyWith (prepareTopology w (pinLists (Front.Residual.B16NineFront.sectors w))) c =
      Front.Residual.B16NineFront.topology w c := by
  apply Bool.eq_iff_iff.mpr
  simp only [topologyWith, prepareTopology, DiskCovering.Exact.Certificate.FiniteTable.materialize_get, own_pins_eq,
    separate_pins_eq, guarded, Front.Residual.B16NineFront.topology, Bool.and_eq_true_iff, List.all_eq_true,
    List.mem_finRange, true_implies]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private def ruleFast (w : List Nat) (template : AngularTemplate) (pins : Vector (List Shell) 16)
    (top : TopologyData) (c q : Nat) : Bool :=
  q==0 || if (q-1)%6=1 then !angularEarly template pins c
    else if (q-1)%6=0 then !topologyWith top c
    else Front.Residual.B16NineFront.stoppedAt w c ((q-1)%6) ((q-1)/6)

private theorem rule_fast_eq (w : List Nat) (bare : CostMatrix) (c q : Nat) :
    ruleFast w (angularTemplate bare (shellPins (Front.Residual.B16NineFront.sectors w))) (shellPins (Front.Residual.B16NineFront.sectors w))
      (prepareTopology w (pinLists (Front.Residual.B16NineFront.sectors w))) c q = preparedRule w bare c q := by
  by_cases one : (q-1)%6=1
  · simp [ruleFast, preparedRule, one, angular_early_eq]
  · by_cases zero : (q-1)%6=0
    · simp [ruleFast, preparedRule, zero, topology_with_eq, Front.Residual.B16NineFront.stoppedAt]
    · simp [ruleFast, preparedRule, one, zero]

private def rowsFast (w : List Nat) (template : AngularTemplate) (pins : Vector (List Shell) 16)
    (top : TopologyData) :
    List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, q::qs => ruleFast w template pins top c q && rowsFast w template pins top cs qs
  | _,_ => false

private theorem rows_fast_eq (w : List Nat) (bare : CostMatrix) (cs qs : List Nat) :
    rowsFast w (angularTemplate bare (shellPins (Front.Residual.B16NineFront.sectors w))) (shellPins (Front.Residual.B16NineFront.sectors w))
      (prepareTopology w (pinLists (Front.Residual.B16NineFront.sectors w))) cs qs = preparedRows w bare cs qs := by
  induction cs generalizing qs with
  | nil => cases qs <;> rfl
  | cons c cs ih =>
    cases qs <;> simp only [rowsFast, preparedRows, rule_fast_eq, ih]

private def roleArray := sheets.toArray

@[noinline] private def checkCorePlan (roles : Array RoleBook) (families : Vector (List Nat) 512)
    (p : CorePlan) : Bool :=
  roles[p.roleIndex]?.any fun r =>
    let pins := shellPins (Front.Residual.B16NineFront.sectors p.w)
    (r.sig==signature (address p.w)) &&
      rowsFast p.w (angularTemplate (Front.Residual.B16NineFront.bareMatrix p.w) pins) pins
        (prepareTopology p.w (pinLists (Front.Residual.B16NineFront.sectors p.w))) (r.live.flatMap families.get) p.actions

private theorem corePlan_eq (p : CorePlan) :
    checkCorePlan roleArray DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.family p = p.valid := by
  simp only [checkCorePlan, roleArray, DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.family, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
    CorePlan.valid, CorePlan.table, sources, rows_fast_eq]

@[noinline] private def checkCorePlans (roles : Array RoleBook) (families : Vector (List Nat) 512)
    (parsed : Option (List CorePlan)) : Bool :=
  match parsed with
  | none => false
  | some ps => !ps.isEmpty && ps.all (checkCorePlan roles families)

@[no_expose] def corePassFast (p : Payload) : Bool :=
  checkCorePlans roleArray DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.family (parse p (readList readPlan))

@[csimp] theorem corePass_eq_fast : corePass = corePassFast := by
  funext p
  have rule : checkCorePlan roleArray DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.family = CorePlan.valid := funext corePlan_eq
  simp only [corePass, corePassFast, checkCorePlans, rule]


/-- The role directory and the original filling families are shared across tapes. -/
@[noinline] private def checkCoreTapes (roles : Array RoleBook)
    (families : Vector (List Nat) 512) (ts : List Payload) : Bool :=
  ts.all fun p => checkCorePlans roles families (parse p (readList readPlan))

@[no_expose] def coreBatch (ts : List Payload) : Bool :=
  checkCoreTapes roleArray DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.family ts

theorem core_batch_spec (ts : List Payload) : coreBatch ts = ts.all corePass := by
  simp only [coreBatch, checkCoreTapes, corePass_eq_fast]
  rfl

structure CoreBlock where
  data : Payload
  ok : corePass data=true

theorem CoreBlock.paid (b : CoreBlock) {p : CorePlan} (mem : p∈plansOf b.data) : p.valid=true := by
  have ok := b.ok
  cases h : parse b.data (readList readPlan) with
  | none => simp [corePass,h] at ok
  | some es =>
    have pos : es.all CorePlan.valid=true := (Bool.and_eq_true_iff.mp (by simpa only [corePass,h] using ok)).2
    exact List.all_eq_true.mp pos _ (by simpa [plansOf,h] using mem)

end DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
