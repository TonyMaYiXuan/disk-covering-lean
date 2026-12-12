module

public import DiskCovering.N26.Lower.B15.K10.Core.Lookup

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Lookup.Residual.B15TenLookup
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Basic (length)
open Core.Residual.B15TenCore.Lookup Exact.Certificate.CompactStream
open K9.Dispatch.Residual.B15NineDispatch (Fan oriented)

structure Body where
  fan : Fan
  bad : Nat
  locators : List K9.Core.Residual.B15NineCore.Locator
  choices : List Nat
  deriving Inhabited

def readBody : Reader Body := fun c => do
  let (f,c) ← readList (readList readNat) c
  let (b,c) ← readNat c
  let (h,c) ← readList K9.Core.Residual.B15NineCore.readLocator c
  let (cs,c) ← readList readNat c
  return (⟨f,b,h,cs⟩,c)

structure Group where
  index : Nat
  bodies : List Body

def readGroup (p : Payload) : Option Group := parse p (fun c => do
  let (i,c) ← readNat c
  let (bs,c) ← readList readBody c
  return (⟨i,bs⟩,c))

def Group.fan (g : Group) := Domain.Residual.B15TenDomain.lastFans.getD g.index []
def Body.sheet (b : Body) : Sheet := ⟨b.fan,b.bad,b.locators,b.choices⟩
def Group.names (g : Group) := g.bodies.map Body.fan
def Group.row (g : Group) (i : Fin 20) : Sheet := (g.bodies.getD i.val default).sheet

def Group.check (g : Group) := decide (g.index<Domain.Residual.B15TenDomain.lastFans.length ∧ g.bodies.length=20 ∧ g.fan.length=10) &&
  g.bodies.all (fun b => Core.Residual.B15TenCore.Lookup.Sheet.check pool b.sheet)

def numeric (p : Payload) (f : Fan) (names : List Fan) := (readGroup p).any fun g =>
  decide (g.fan=f ∧ g.names=names) && g.check


open DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Residual.FanTopology
open K9.Core.Residual.B15NineCore (Locator CheckedQuery checkChoices removedAt)

private def tenCodes := (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.codes 10).mergeSort

@[noinline] private def gradeCodes (codes : List Nat) (ear : Bool) : List Nat :=
  codes.filter (Core.Residual.B15TenCore.degreeOK ear)


private def orders := Vector.ofFn Minimality.CoreOrientation.choices

private def orientWith (table : Vector (List Minimality.CoreOrientation.Order) 165) (n : Nat) : Faces :=
  (Minimality.CoreOrientation.waves 10
    (((List.finRange 165).filter (fun f => n.testBit f.val)).flatMap table.get) 11).map
    Minimality.CoreOrientation.Order.row

private theorem orient_with_eq (n : Nat) :
    orientWith orders n = Minimality.CoreOrientation.positive 10 (Minimality.SignedFan.decode n) := by
  simp only [orientWith, orders, Minimality.CoreOrientation.positive, Minimality.CoreOrientation.candidates,
    Minimality.SignedFan.decode, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.decide_eq_true]

private def preparedSource (book : Vector (List Minimality.CoreOrientation.Order) 165) (codes : List Nat)
    (ear : Bool) : List (Nat × Faces) :=
  (gradeCodes codes ear).map fun n => (n,orientWith book n)

private theorem prepared_source_eq (ear : Bool) :
    preparedSource orders tenCodes ear = source ear := by
  simp only [preparedSource, gradeCodes, tenCodes, orient_with_eq, source]


private def faceVertices : Vector (List DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Label) 165 :=
  Vector.ofFn fun f => (List.finRange 11).filter fun v => decide (v ∈ DiskCovering.N26.Lower.B15.Core.Residual.B15Core.triple f)

private def contacts (front : Faces) : Vector (List Macro.Residual.B15Macro.Pin) 11 :=
  Vector.ofFn fun v => (List.finRange 15).filter fun a => DiskCovering.N26.Lower.B15.Core.Residual.B15Core.touches 10 front a v

private theorem vertices_mem (f : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Face) (v : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Label) :
    v ∈ faceVertices.get f ↔ v ∈ DiskCovering.N26.Lower.B15.Core.Residual.B15Core.triple f := by
  simp only [faceVertices, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]

private theorem contacts_mem (front : Faces) (v : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Label) (a : Macro.Residual.B15Macro.Pin) :
    a ∈ (contacts front).get v ↔ DiskCovering.N26.Lower.B15.Core.Residual.B15Core.touches 10 front a v = true := by
  simp only [contacts, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, List.mem_filter, List.mem_finRange, true_and]

private theorem union_contacts (front : Faces) (f : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Face) (a : Macro.Residual.B15Macro.Pin) :
    a ∈ (faceVertices.get f).flatMap (contacts front).get ↔ a ∈ DiskCovering.N26.Lower.B15.Core.Residual.B15Core.nearby 10 front f := by
  simp only [List.mem_flatMap, vertices_mem, contacts_mem, DiskCovering.N26.Lower.B15.Core.Residual.B15Core.nearby,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.checkAny_eq_true]

private def withinWindow (near : List Macro.Residual.B15Macro.Pin) : Bool :=
  (List.finRange 15).any fun start =>
    near.all fun a => decide ((Macro.Residual.B15Macro.Angles.relative start a).val<6)

private theorem window_eq (front : Faces) (f : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Face) :
    withinWindow ((faceVertices.get f).flatMap (contacts front).get) =
      DiskCovering.N26.Lower.B15.Core.Residual.B15Core.fitsWindow (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.nearby 10 front f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [withinWindow, DiskCovering.N26.Lower.B15.Core.Residual.B15Core.fitsWindow, List.any_eq_true, List.mem_finRange, true_and,
    List.all_eq_true, Finset.checkAll_eq_true, union_contacts]

private def noShared (left right : List Macro.Residual.B15Macro.Pin) : Bool :=
  left.all fun a => !right.contains a

private theorem no_shared_eq (front : Faces) (i j : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Label) :
    noShared ((contacts front).get i) ((contacts front).get j) =
      (List.finRange 15).all (fun a =>
        !(DiskCovering.N26.Lower.B15.Core.Residual.B15Core.touches 10 front a i && DiskCovering.N26.Lower.B15.Core.Residual.B15Core.touches 10 front a j)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [noShared, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
    List.contains_eq_mem, contacts_mem, ← Bool.not_eq_true, Bool.and_eq_true_iff]
  tauto

private def listPermission (seen : Vector (List Macro.Residual.B15Macro.Pin) 11)
    (labels : List DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Label) : Bool :=
  withinWindow (labels.flatMap seen.get) &&
  labels.all fun i => labels.all fun j =>
    decide (i=j) || DiskCovering.N26.Lower.B15.Core.Residual.B15Core.nextShell 10 i j || noShared (seen.get i) (seen.get j)

private theorem list_permission_eq (front : Faces) (f : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Face) :
    listPermission (contacts front) (faceVertices.get f) =
      K9.Core.Residual.B15NineCore.permittedAt 10 front f := by
  apply Bool.eq_iff_iff.mpr
  simp only [listPermission, window_eq, K9.Core.Residual.B15NineCore.permittedAt, Bool.and_eq_true_iff,
    List.all_eq_true, Finset.checkAll_eq_true, vertices_mem, no_shared_eq]

@[noinline] private def removedWith (vs : Vector (List DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Label) 165)
    (tables : List (Vector (List Macro.Residual.B15Macro.Pin) 11)) : Nat :=
  DiskCovering.N26.Lower.B15.Core.Residual.B15Core.faceCode (Finset.univ.filter fun f => tables.all fun t => !listPermission t (vs.get f))

private def removedFast (fan : Fan) : Nat :=
  removedWith faceVertices ((List.finRange 15).map fun o => contacts (K9.Dispatch.Residual.B15NineDispatch.fixedRows 10 fan o))

private theorem removed_fast_eq (fan : Fan) : removedFast fan = removedAt 10 fan := by
  simp only [removedFast, removedWith, removedAt, K9.Core.Residual.B15NineCore.forbiddenAt, List.all_map, Function.comp_def,
    list_permission_eq]

private def queryWith (pool : Array Faces) (surface : Faces) (k : Nat) (h : Locator) : CheckedQuery :=
  match pool[h.id]? with
  | none => ⟨false, []⟩
  | some q =>
    let placed := q.map (Minimality.CoreChart.placed h.p h.flip k (11-k))
    ⟨Minimality.FoldChart.checked (15+k+(11-k)) placed,
      placed.filter fun t => !Minimality.PhysicalFans.covered surface t⟩

@[noinline] private def checkSheet (pool : Array Faces) (plain ear : List (Nat × Faces)) (s : Sheet) : Bool :=
  let k := s.fan.length
  let surface := (Minimality.FanAddress.outside s.fan).filter fun t => decide (t.a<15+k ∧ t.b<15+k ∧ t.c<15+k)
  let plans := s.locators.map (queryWith pool surface k)
  plans.any (fun q => q.paid []) ||
    (decide (s.fan.length=10 ∧ s.bad=removedFast s.fan) &&
      checkChoices plans.toArray ((if Domain.Residual.B15TenDomain.hasEar s.fan then ear else plain).filter
        (fun cn => cn.1 &&& s.bad == 0)) s.choices)

private theorem check_sheet_eq (ps : List Faces) (s : Sheet) :
    checkSheet ps.toArray (preparedSource orders tenCodes false) (preparedSource orders tenCodes true) s =
      Core.Residual.B15TenCore.Lookup.Sheet.check ps s := by
  have code_eq : (if Domain.Residual.B15TenDomain.hasEar s.fan then preparedSource orders tenCodes true
        else preparedSource orders tenCodes false) = preparedSource orders tenCodes (Domain.Residual.B15TenDomain.hasEar s.fan) := by
    cases Domain.Residual.B15TenDomain.hasEar s.fan <;> rfl
  unfold checkSheet
  dsimp only
  rw [code_eq]
  simp only [Core.Residual.B15TenCore.Lookup.Sheet.check, Core.Residual.B15TenCore.Lookup.Sheet.whole, prepared_source_eq, removed_fast_eq, originals, List.any_map]
  rfl

private def facePool := pool.toArray

@[noinline] private def checkNumeric (pool : Array Faces) (plain ear : List (Nat × Faces))
    (p : Payload) (f : Fan) (names : List Fan) : Bool :=
  (readGroup p).any fun g =>
    decide (g.fan=f ∧ g.names=names) &&
      (decide (g.index<Domain.Residual.B15TenDomain.lastFans.length ∧ g.bodies.length=20 ∧ g.fan.length=10) &&
        g.bodies.all (fun b => checkSheet pool plain ear b.sheet))

@[no_expose] def numericFast (p : Payload) (f : Fan) (names : List Fan) : Bool :=
  checkNumeric facePool (preparedSource orders tenCodes false) (preparedSource orders tenCodes true) p f names

@[csimp] theorem numeric_eq_fast : numeric = numericFast := by
  funext p f names
  simp only [numeric, numericFast, checkNumeric, Group.check, facePool, check_sheet_eq]


/-- A block shares one graded catalogue and one materialized face pool. -/
@[noinline] private def checkReceipts (pool : Array Faces) (plain ear : List (Nat × Faces))
    (receipts : List (Payload × Fan × List Fan)) : Bool :=
  receipts.all fun r => checkNumeric pool plain ear r.1 r.2.1 r.2.2

@[no_expose] def numericBatch (receipts : List (Payload × Fan × List Fan)) : Bool :=
  checkReceipts facePool (preparedSource orders tenCodes false) (preparedSource orders tenCodes true) receipts

theorem numeric_batch_spec (receipts : List (Payload × Fan × List Fan)) :
    numericBatch receipts = receipts.all (fun r => numeric r.1 r.2.1 r.2.2) := by
  simp only [numericBatch, checkReceipts, numeric_eq_fast, numericFast]

def aligned (f : Fan) (names : List Fan) := (List.finRange 20).all fun i =>
  decide (names.getD i.val []=(oriented f (decide (10 ≤ i.val))).rotate (i.val%10))

def Ready (p : Payload) : Prop :=
  ∀g, readGroup p=some g → g.check=true ∧ aligned g.fan g.names=true

theorem ready_of_receipts {p : Payload} {f : Fan} {names : List Fan}
    (rows : numeric p f names=true) (actions : aligned f names=true) : Ready p := by
  intro g read
  have v : (decide (g.fan=f ∧ g.names=names) && g.check)=true := by
    simpa only [numeric,read,Option.any_some] using rows
  obtain ⟨a,checked⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨hf,hn⟩ := of_decide_eq_true a
  exact ⟨checked,by simpa only [hf,hn] using actions⟩

theorem Group.oriented_row (g : Group) (ok : g.check=true) (directions : aligned g.fan g.names=true)
    (r : Bool) (j : Nat) :
    ∃ i : Fin 20, (g.row i).fan=(oriented g.fan r).rotate j ∧ Core.Residual.B15TenCore.Lookup.Sheet.check pool (g.row i)=true := by
  obtain ⟨attrs,paid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,count,sz⟩ := of_decide_eq_true attrs
  let i : Fin 20 := ⟨(if r then 10 else 0)+j%10,by cases r <;> simp <;> omega⟩
  have inRange : i.val<g.bodies.length := count.symm ▸ i.isLt
  have lookup : g.bodies.getD i.val default=g.bodies[i.val] := by simp [List.getD,inRange]
  have verifiedRow : Core.Residual.B15TenCore.Lookup.Sheet.check pool (g.row i)=true := by
    rw [Group.row,lookup]
    exact List.all_eq_true.mp paid _ (List.getElem_mem inRange)
  refine ⟨i,?_,verifiedRow⟩
  have side : decide (10 ≤ i.val)=r := by
    cases r
    · simp [i]
      omega
    · simp [i]
  have pos : i.val%10=j%10 := by cases r <;> simp [i]
  have len : (oriented g.fan r).length=10 := by cases r <;> simp [oriented,sz]
  have named := of_decide_eq_true (List.all_eq_true.mp directions i (List.mem_finRange _))
  have value : g.names.getD i.val []=(g.row i).fan := by
    simp [Group.names,Group.row,Body.sheet,List.getD,inRange]
  rw [value,side,pos,←len,List.rotate_mod] at named
  exact named

end DiskCovering.N26.Lower.B15.K10.Lookup.Residual.B15TenLookup
