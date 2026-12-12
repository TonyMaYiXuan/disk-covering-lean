module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Degrees
public import Std.Data.HashMap

import DiskCovering.N28.Lower.Classification.PatchDense
import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.LocalPort Exact.Certificate.CompactData
open scoped BigOperators

structure Action where
  debt : Nat
  blockIdx : Nat
  rowIdx : Nat
  key : Nat

def readAction : Reader Action:=fun c=>do
  let (debt,c)←readNat c
  let (b,c)←readNat c
  let (r,c)←readNat c
  let key := (DiskCovering.N28.Lower.B16.LowDegree.Marked11.keyGroups[b]?.bind (fun group=>group[r]?)).getD 0
  return (⟨debt,b,r,key⟩,c)
/-- Moving from one patch to the next only toggles a few triangle bits.
Decode the exact symmetric difference before looking up the physical action. -/
def rebuild (routes : List (List Nat × Nat)) : List (Nat × Nat) :=
  let (_, out) := routes.foldl (fun (state : Nat × List (Nat × Nat)) entry =>
    let changes := entry.1.foldl (fun (bits : Nat) i => bits ||| ((1:Nat) <<< i)) 0
    let code := state.1 ^^^ changes
    (code, (code,entry.2)::state.2)) (0,[])
  out.reverse

def readChanges : Reader (List Nat × Nat) := fun c=>do
  let (xs,c) ← readList readNat c
  let (a,c) ← readNat c
  return ((xs,a),c)

structure Spec where
  word : List Nat
  ports : List (Port 11)
  steps : Array Action
  route : Std.HashMap Nat Nat

def readSpec : Reader Spec:=fun c=>do
  let (word,c)←readList readNat c
  let (ids,c)←readList readNat c
  let (acts,c)←readArray readAction c
  let (changes,c)←readList readChanges c
  let routes:=rebuild changes
  let ports:=ids.map fun j=>(⟨Fin.ofNat 11 (j/3),Fin.ofNat 3 (j%3)⟩:Port 11)
  return (⟨word,ports,acts,Std.HashMap.ofList routes⟩,c)

def decode (data : Payload):= (Exact.Certificate.CompactData.parse data (readList readSpec)).getD []
def number (X : Finset Face) := ∑ t∈X,DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.bit t

structure Price where
  tag : Action
  additional : Option (List Charge)
  paid : Bool

def price (w : List Nat) (paid : List (List Nat×Nat)) (a : Action) : Price :=
  ⟨a,do
    if a.debt != 0 then none else
    let b←DiskCovering.N28.Lower.B16.LowDegree.Marked11.blocks[a.blockIdx]?
    let r←b.2.rows[a.rowIdx]?
    if a.key != r.key then none else
      return r.charges.filter (fun q=>!MarkedRing.allowed w q),
    decide ((w,a.debt)∈paid)⟩

def succeeds (w : List Nat) (X : Finset Face) (p : Price) :=
  if p.tag.debt=0 then p.additional.any (fun q=>q.all (DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment.extra X))
  else p.paid && decide (p.tag.debt≤DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.amount (degree w X 11))

def lookup (s : Spec) (actions : Array Price) (X : Finset Face) := do
  let id←s.route[number X]?
  actions[id]?

def finish (s : Spec) (actions : Array Price) (X : Finset Face) :=
  let g:=space s.ports
  !g.closed X || !final s.word X || (lookup s actions X).any (succeeds s.word X)

def checked (s : Spec) :=
  let g:=space s.ports
  let P:=DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build g
  let paid:=DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors
  let actions:=s.steps.map (price s.word paid)
  DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots s.word && s.ports.all (fun p=>(DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 11).contains (s.word,p)) &&
    DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.run g P (finish s actions) 11 ∅ ⟨P.waiting,P.free⟩

private def portKey (wp : List Nat × Port 11) : List Nat × Nat × Nat :=
  (wp.1, wp.2.start.val, wp.2.kind.val)

private theorem portKey_inj {a b : List Nat × Port 11} (h : portKey a = portKey b) : a = b := by
  rcases a with ⟨wa, ⟨sa, ka⟩⟩
  rcases b with ⟨wb, ⟨sb, kb⟩⟩
  simp only [portKey, Prod.mk.injEq] at h
  rcases h with ⟨rfl, hs, hk⟩
  cases Fin.ext hs
  cases Fin.ext hk
  rfl

private def anchorMap : Std.HashMap (List Nat × Nat × Nat) Unit :=
  Std.HashMap.ofList ((DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 11).map fun x => (portKey x, ()))

private theorem anchorMap_contains (w : List Nat) (p : Port 11) :
    anchorMap.contains (portKey (w, p)) = (DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 11).contains (w, p) := by
  rw [Bool.eq_iff_iff, Std.HashMap.contains_iff_mem, anchorMap, Std.HashMap.mem_ofList,
    List.contains_iff_mem, List.contains_iff_mem]
  simp only [List.map_map, Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact portKey_inj heq ▸ ha
  · intro h
    exact ⟨(w, p), h, rfl⟩

private def singlePaidMap : Std.HashMap (List Nat × Nat) Unit :=
  Std.HashMap.ofList (DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors.map fun x => (x, ()))

private theorem singlePaidMap_contains (x : List Nat × Nat) :
    singlePaidMap.contains x = decide (x ∈ DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors) := by
  rw [Bool.eq_iff_iff, Std.HashMap.contains_iff_mem, singlePaidMap, Std.HashMap.mem_ofList,
    List.contains_iff_mem, decide_eq_true_eq]
  simp only [List.map_map, Function.comp_def, List.mem_map]
  exact ⟨fun ⟨_, h, heq⟩ => heq ▸ h, fun h => ⟨x, h, rfl⟩⟩

private def priceCached (w : List Nat) (a : Action) : Price :=
  ⟨a, do
    if a.debt != 0 then none else
    let b ← DiskCovering.N28.Lower.B16.LowDegree.Marked11.getBlock a.blockIdx
    let r ← b.2.rows[a.rowIdx]?
    if a.key != r.key then none else
      return r.charges.filter (fun q => !MarkedRing.allowed w q),
    singlePaidMap.contains (w, a.debt)⟩

private theorem priceCached_eq (w : List Nat) (a : Action) :
    priceCached w a = price w DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors a := by
  unfold priceCached price
  rw [DiskCovering.N28.Lower.B16.LowDegree.Marked11.getBlock_eq, singlePaidMap_contains]

private theorem allowed_mono (s : Spec) {X Y : Finset Face} (sub : Y ⊆ X)
    (allowed : (DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace s.ports).allowed X = true) :
    (DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace s.ports).allowed Y = true := by
  rw [DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace_eq] at allowed ⊢
  change DiskCovering.N28.Lower.B16.LowDegree.WideCore.noFan s.ports X = true at allowed
  change DiskCovering.N28.Lower.B16.LowDegree.WideCore.noFan s.ports Y = true
  simp only [DiskCovering.N28.Lower.B16.LowDegree.WideCore.noFan, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff] at allowed ⊢
  intro p hp
  rcases allowed p hp with same | nofan
  · exact Or.inl same
  · refine Or.inr (fun allY => nofan ?_)
    rw [List.all_eq_true] at allY ⊢
    intro j hj
    exact decide_eq_true (sub (of_decide_eq_true (allY j hj)))

private theorem subsets_mem {size : Nat} {l : List (Fin size)} :
    ∀ s ∈ DiskCovering.N28.Lower.Classification.OneDeepPatch.subsets l, ∀ x ∈ s, x ∈ l := by
  induction l with
  | nil =>
    intro s hs x hx
    simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.subsets, List.mem_singleton] at hs
    subst hs
    simp at hx
  | cons a rest ih =>
    intro s hs x hx
    simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.subsets, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨s', hs', rfl⟩
    · exact List.mem_cons_of_mem a (ih s hs x hx)
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih s' hs' x hx')

private theorem map_nodup_of_inj_on {α β : Type*} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hnd : rest.Nodup := hl.of_cons
    have ha : a ∉ rest := (List.nodup_cons.mp hl).1
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
    intro hmem
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hmem
    have hba := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self eq
    exact ha (hba ▸ hb)

theorem allSubsets_nodup : DiskCovering.N28.Lower.B16.LowDegree.WideCore.allSubsets.Nodup := by
  have hsub : ∀ {size : Nat} {l : List (Fin size)}, l.Nodup → (DiskCovering.N28.Lower.Classification.OneDeepPatch.subsets l).Nodup := by
    intro size l hl
    induction l with
    | nil => simp [DiskCovering.N28.Lower.Classification.OneDeepPatch.subsets]
    | cons a rest ih =>
      have hnd : rest.Nodup := hl.of_cons
      have ha : a ∉ rest := (List.nodup_cons.mp hl).1
      have hnotin : ∀ s ∈ DiskCovering.N28.Lower.Classification.OneDeepPatch.subsets rest, a ∉ s := fun s hs has =>
        ha (subsets_mem s hs a has)
      unfold DiskCovering.N28.Lower.Classification.OneDeepPatch.subsets
      rw [List.nodup_append]
      refine ⟨ih hnd, ?_, ?_⟩
      · refine map_nodup_of_inj_on (ih hnd) fun s₁ hs₁ s₂ hs₂ eq => ?_
        have e1 : (insert a s₁).erase a = s₁ := Finset.erase_insert (hnotin s₁ hs₁)
        have e2 : (insert a s₂).erase a = s₂ := Finset.erase_insert (hnotin s₂ hs₂)
        rw [← e1, ← e2, eq]
      · intro s hs₁ hs₂ hms₂ rfl
        rw [List.mem_map] at hms₂
        obtain ⟨s', _, heq⟩ := hms₂
        exact hnotin s hs₁ (heq ▸ Finset.mem_insert_self a s')
  exact hsub (List.nodup_finRange 12)

def indexOfAux (f : Face) (i : Nat) : List Face → Option Nat
  | [] => none
  | x :: xs => if x == f then some i else indexOfAux f (i + 1) xs

private theorem indexOfAux_eq_some {f : Face} {i : Nat} {l : List Face} {k : Nat}
    (h : indexOfAux f i l = some k) : i ≤ k ∧ k - i < l.length ∧ l[k - i]? = some f := by
  induction l generalizing i with
  | nil => simp [indexOfAux] at h
  | cons x xs ih =>
    unfold indexOfAux at h
    by_cases hx : (x == f) = true
    · rw [ite_eq_left hx, Option.some.injEq] at h
      subst h
      simp [beq_iff_eq.mp hx]
    · rw [ite_eq_right hx] at h
      obtain ⟨hle, hlt, hget⟩ := ih h
      have heq : k - i = (k - (i + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [heq, List.getElem?_cons_succ]
      exact hget

private theorem indexOfAux_eq_none {f : Face} {i : Nat} {l : List Face}
    (h : indexOfAux f i l = none) : f ∉ l := by
  induction l generalizing i with
  | nil => exact List.not_mem_nil
  | cons x xs ih =>
    unfold indexOfAux at h
    by_cases hx : (x == f) = true
    · rw [ite_eq_left hx] at h; cases h
    · rw [ite_eq_right hx] at h
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hx (beq_self_eq_true _)
      · exact ih h hm'

def collectFanIdxs (faces : List Face) : List Face → Option (List Nat)
  | [] => some []
  | f :: fs => do
    let idx ← indexOfAux f 0 faces
    let rest ← collectFanIdxs faces fs
    return idx :: rest

private theorem collectFanIdxs_eq_some {faces fs : List Face} {idxs : List Nat}
    (h : collectFanIdxs faces fs = some idxs) :
    (∀ f ∈ fs, ∃ k ∈ idxs, k < faces.length ∧ faces[k]? = some f) ∧
    (∀ k ∈ idxs, ∃ f ∈ fs, k < faces.length ∧ faces[k]? = some f) := by
  induction fs generalizing idxs with
  | nil =>
    simp only [collectFanIdxs, Option.some.injEq] at h
    subst h
    simp
  | cons f rest ih =>
    unfold collectFanIdxs at h
    cases hi : indexOfAux f 0 faces with
    | none => simp [hi] at h
    | some idx =>
      rw [hi] at h
      dsimp only [bind, Option.bind] at h
      cases hr : collectFanIdxs faces rest with
      | none => simp [hr] at h
      | some rs =>
        rw [hr] at h
        dsimp only [pure] at h
        rw [Option.some.injEq] at h
        subst h
        obtain ⟨_, hlt, hget⟩ := indexOfAux_eq_some hi
        simp only [Nat.sub_zero] at hlt hget
        obtain ⟨hf, hk⟩ := ih hr
        constructor
        · intro f' hf'
          rcases List.mem_cons.mp hf' with rfl | hf''
          · exact ⟨idx, List.mem_cons_self, hlt, hget⟩
          · obtain ⟨k, hkr, hklt, hkget⟩ := hf f' hf''
            exact ⟨k, List.mem_cons_of_mem idx hkr, hklt, hkget⟩
        · intro k hk'
          rcases List.mem_cons.mp hk' with rfl | hk''
          · exact ⟨f, List.mem_cons_self, hlt, hget⟩
          · obtain ⟨f', hfr, hflt, hfget⟩ := hk k hk''
            exact ⟨f', List.mem_cons_of_mem f hfr, hflt, hfget⟩

private theorem collectFanIdxs_eq_none {faces fs : List Face}
    (h : collectFanIdxs faces fs = none) : ∃ f ∈ fs, f ∉ faces := by
  induction fs with
  | nil => simp [collectFanIdxs] at h
  | cons f rest ih =>
    unfold collectFanIdxs at h
    cases hi : indexOfAux f 0 faces with
    | none => exact ⟨f, List.mem_cons_self, indexOfAux_eq_none hi⟩
    | some idx =>
      rw [hi] at h
      dsimp only [bind, Option.bind] at h
      cases hr : collectFanIdxs faces rest with
      | none =>
        obtain ⟨f', hf', hno⟩ := ih hr
        exact ⟨f', List.mem_cons_of_mem f hf', hno⟩
      | some rs => simp [hr] at h

private theorem foldl_or_testBit (l : List Nat) (acc k : Nat) :
    (l.foldl (fun m i => m ||| (1 <<< i)) acc).testBit k = (acc.testBit k || decide (k ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, List.mem_cons]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    tauto

private theorem filterMap_all {α β : Type*} (l : List α) (f : α → Option β) (p : β → Bool) :
    (l.filterMap f).all p = l.all (fun a => match f a with | some b => p b | none => true) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.all_cons]
    cases f a
    · simp only [ih, Bool.true_and]
    · simp only [List.all_cons, ih]

def fanMask (faces : List Face) (fs : List Face) : Option Nat :=
  (collectFanIdxs faces fs).map (·.foldl (fun m i => m ||| (1 <<< i)) 0)

def buildFanMasks (faces : List Face) (fans : List (List Face)) : Array Nat :=
  (fans.filterMap (fanMask faces)).toArray

theorem buildFanMasks_all_eq (faces : List Face) (hnodup : faces.Nodup) (fans : List (List Face))
    (xs : List Nat) (hxs : ∀ i ∈ xs, i < faces.length) :
    ((buildFanMasks faces fans).all fun fm =>
        (xs.foldl (fun m i => m ||| (1 <<< i)) 0 &&& fm) != fm) =
      fans.all (fun fs => !(fs.all fun f => decide (f ∈ (xs.map fun i => faces.getD i default).toFinset))) := by
  let xm := xs.foldl (fun m i => m ||| (1 <<< i)) 0
  let X := (xs.map fun i => faces.getD i default).toFinset
  unfold buildFanMasks
  rw [List.all_toArray, filterMap_all]
  congr 1
  funext fs
  cases hc : collectFanIdxs faces fs with
  | none =>
    simp only [fanMask, hc, Option.map_none]
    obtain ⟨f, hffs, hfno⟩ := collectFanIdxs_eq_none hc
    have hnotX : f ∉ X := by
      intro hfX
      rw [List.mem_toFinset, List.mem_map] at hfX
      obtain ⟨i, hi, rfl⟩ := hfX
      have hilt := hxs i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some] at hfno
      exact hfno (List.getElem_mem hilt)
    have hfa : fs.all (fun f => decide (f ∈ X)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hall
      exact hnotX (of_decide_eq_true (List.all_eq_true.mp hall f hffs))
    rw [hfa]; rfl
  | some idxs =>
    simp only [fanMask, hc, Option.map_some]
    change (xm &&& idxs.foldl (fun m i => m ||| (1 <<< i)) 0 !=
      idxs.foldl (fun m i => m ||| (1 <<< i)) 0) = !(fs.all fun f => decide (f ∈ X))
    rw [Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff]
    simp only [ne_eq, List.all_eq_true]
    set fm := idxs.foldl (fun m i => m ||| (1 <<< i)) 0
    have hbit : xm &&& fm = fm ↔ ∀ k ∈ idxs, k ∈ xs := by
      constructor
      · intro heq k hk
        have htb : (xm &&& fm).testBit k = fm.testBit k := congrArg (fun n => n.testBit k) heq
        have hfm : fm.testBit k = true := by
          simp only [fm, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, decide_eq_true_eq]
          exact hk
        rw [Nat.testBit_and, hfm, Bool.and_true] at htb
        simpa only [xm, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] using htb
      · intro hall
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Nat.testBit_and]
        cases hfb : fm.testBit b
        · simp
        · simp only [fm, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hfb
          have hxm : xm.testBit b = true := by
            simp only [xm, foldl_or_testBit, Nat.zero_testBit, Bool.false_or, decide_eq_true_eq]
            exact hall b hfb
          simp [hxm]
    rw [hbit]
    obtain ⟨hf_to_k, hk_to_f⟩ := collectFanIdxs_eq_some hc
    refine not_congr ?_
    constructor
    · intro hidxs f hf
      apply decide_eq_true
      obtain ⟨k, hk, hklt, hkget⟩ := hf_to_k f hf
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨k, hidxs k hk, ?_⟩
      rw [List.getD_eq_getElem?_getD, hkget, Option.getD_some]
    · intro hfs k hk
      obtain ⟨f, hf, hklt, hkget⟩ := hk_to_f k hk
      have hfX := of_decide_eq_true (hfs f hf)
      rw [List.mem_toFinset, List.mem_map] at hfX
      obtain ⟨j, hj, hjdef⟩ := hfX
      have hjlt := hxs j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some] at hjdef
      have hfk : faces[k] = f := by
        have := hkget
        rw [List.getElem?_eq_getElem hklt, Option.some.injEq] at this
        exact this
      have hjk : j = k := (hnodup.getElem_inj_iff (i := j) (j := k)).mp (hjdef.trans hfk.symm)
      exact hjk ▸ hj

private def lookupNum (s : Spec) (actions : Array Price) (pnum : Nat) : Option Price := do
  let id ← s.route[pnum]?
  actions[id]?

private theorem lookup_eq_lookupNum (s : Spec) (prices : Array Price) (X : Finset Face) :
    lookup s prices X = lookupNum s prices (∑ t ∈ X, DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.bit t) := by
  unfold lookup lookupNum
  rw [show number X = ∑ t ∈ X, DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.bit t from rfl]

private def runRoute (s : Spec) (prices : Array Price) : Bool :=
  let sp := DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace s.ports
  let fanMasks := buildFanMasks sp.faces
    ((s.ports.filter (fun p => p.kind != 0)).map (fun p => p.steps.map DiskCovering.N28.Lower.B16.LowDegree.WideCore.fanFace))
  let shellAdd : Array Nat := Array.ofFn fun v : Fin 12 =>
    if v.val < 11 then s.word.getD v.val 0 + 1 else 0
  DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runDensePatch12 sp fanMasks shellAdd (1 <<< 11)
    (fun pnum X => (lookupNum s prices pnum).any (succeeds s.word X))
    (fun X => !WideCore.finalCached s.word X || (lookup s prices X).any (succeeds s.word X)) 11

private theorem runRoute_eq (s : Spec) (prices : Array Price) :
    runRoute s prices = DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.run (space s.ports) (DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build (space s.ports))
      (finish s prices) 11 ∅ ⟨(DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build (space s.ports)).waiting,
        (DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build (space s.ports)).free⟩ := by
  unfold runRoute
  dsimp only
  rw [DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runDensePatch12_eq _ _ _ _ _ _ 11 ?_ ?_,
    DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runDense_eq _ _ 11 (allowed_mono s) (by omega),
    DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace_eq, DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runClosedCached_eq]
  · congr 1
    funext X
    unfold finish
    rw [DiskCovering.N28.Lower.B16.LowDegree.WideCore.finalCached_eq, Bool.or_assoc]
  · intro xs hxs
    dsimp only
    have hnodup : (DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace s.ports).faces.Nodup := by
      rw [DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace_eq]
      unfold DiskCovering.N28.Lower.B16.LowDegree.WideCore.space
      dsimp only
      exact allSubsets_nodup.filter _
    rw [buildFanMasks_all_eq _ hnodup _ xs hxs, DiskCovering.N28.Lower.B16.LowDegree.WideCore.cachedSpace_eq]
    have hnoFan : ∀ (ports : List (Port 11)) (X : Finset Face),
        ((ports.filter (fun p => p.kind != 0)).map (fun p => p.steps.map DiskCovering.N28.Lower.B16.LowDegree.WideCore.fanFace)).all
          (fun fs => !(fs.all fun f => decide (f ∈ X))) = DiskCovering.N28.Lower.B16.LowDegree.WideCore.noFan ports X := by
      intro ports X
      induction ports with
      | nil => rfl
      | cons p rest ih =>
        by_cases hk : (p.kind == 0) = true
        · have hne : (p.kind != 0) = false := by
            rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp hk
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          change _ = ((p.kind == 0 || !p.steps.all fun j => decide (DiskCovering.N28.Lower.B16.LowDegree.WideCore.fanFace j ∈ X)) && DiskCovering.N28.Lower.B16.LowDegree.WideCore.noFan rest X)
          rw [ih, hk, Bool.true_or, Bool.true_and]
        · have hne : (p.kind != 0) = true := by
            rw [bne_iff_ne]; exact fun eq => hk (beq_iff_eq.mpr eq)
          simp only [List.filter_cons, hne, ↓reduceIte, List.map_cons, List.all_cons]
          change _ = ((p.kind == 0 || !p.steps.all fun j => decide (DiskCovering.N28.Lower.B16.LowDegree.WideCore.fanFace j ∈ X)) && DiskCovering.N28.Lower.B16.LowDegree.WideCore.noFan rest X)
          rw [ih, Bool.eq_false_iff.mpr hk, Bool.false_or, List.all_map]
          rfl
    exact hnoFan s.ports _
  · intro X
    dsimp only
    have hdeg (v : Fin 12) :
        (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
          (Array.ofFn fun v : Fin 12 => if v.val < 11 then s.word.getD v.val 0 + 1 else 0).getD v.val 0 =
        DiskCovering.N28.Lower.B16.LowDegree.WideCore.degree s.word X v := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left v.isLt, Option.getD_some]
      rfl
    have hfin : DiskCovering.N28.Lower.B16.LowDegree.WideCore.final s.word X = decide (
        (∀ v : Fin 12, 4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
          (Array.ofFn fun v : Fin 12 => if v.val < 11 then s.word.getD v.val 0 + 1 else 0).getD v.val 0) ∧
        (∀ v : Fin 12, (1 <<< 11 : Nat).testBit v.val = true →
          (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
            (Array.ofFn fun v : Fin 12 => if v.val < 11 then s.word.getD v.val 0 + 1 else 0).getD v.val 0 ≤ 10) ∧
        (∃ v : Fin 12, (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
          (Array.ofFn fun v : Fin 12 => if v.val < 11 then s.word.getD v.val 0 + 1 else 0).getD v.val 0 < 6) ∧
        (∀ i j l : Fin 12, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.Tile 12) ∈ X)) := by
      simp_rw [hdeg]
      unfold DiskCovering.N28.Lower.B16.LowDegree.WideCore.final
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, fun v hv => ?_, h3, h4⟩
        have hv11 : v = 11 := by fin_cases v <;> first | exact absurd hv (by decide) | rfl
        exact hv11 ▸ h2
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2 11 (by decide), h3, h4⟩
    rw [DiskCovering.N28.Lower.B16.LowDegree.WideCore.finalCached_eq, hfin, lookup_eq_lookupNum]

@[no_expose] def checkedCached (s : Spec) : Bool :=
  let actions := s.steps.map (priceCached s.word)
  DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots s.word &&
    s.ports.all (fun p => anchorMap.contains (portKey (s.word, p))) &&
    runRoute s actions

theorem checkedCached_eq (s : Spec) : checkedCached s = checked s := by
  have hact : s.steps.map (priceCached s.word) = s.steps.map (price s.word DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors) := by
    congr 1
    funext a
    exact priceCached_eq s.word a
  have hports : (fun p => anchorMap.contains (portKey (s.word, p))) =
      (fun p => (DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 11).contains (s.word, p)) := by
    funext p
    exact anchorMap_contains s.word p
  simp only [checkedCached, checked, hact, hports, runRoute_eq]

@[csimp] theorem checked_eq_cached : checked = checkedCached :=
  funext fun s => (checkedCached_eq s).symm

noncomputable section
open scoped Classical BigOperators
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

theorem excludes (s : Spec) (ok : checked s=true)
    {rev : Bool} (S : Reading 11 A.rim.size rev) {z : Fin 28} (D : deepSites d={z}) (word : s.word=DiskCovering.N28.Lower.Classification.AnnularReading.word A S)
    (h16 : C.count=16) (h11 : A.rim.size=11) (Q : originalBlock A.root=Geometry.Rod.TwoLayerBoundaryCount.interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (hp : PrivateWitnesses d σ) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) : False := by
  let T:=DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D
  let G:=space s.ports
  let prices:=s.steps.map (price s.word DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors)
  obtain ⟨head,run⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨slots,ports⟩:=Bool.and_eq_true_iff.mp head
  have R:=represents S D h11 hu hn s.ports (fun p hm=>DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.excludes S p h16 (by decide) Q ho hn hu.le hp hx hd
    (word ▸ List.contains_iff_mem.mp (List.all_eq_true.mp ports p hm)))
  have size : T.patch.card=11:=by have c:=count16 T h16 Q; omega
  have accepted : DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.run G (DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build G) (finish s prices) 11 ∅
      ⟨(DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build G).waiting, (DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build G).free⟩ = true := run
  rw [← size] at accepted
  have result := DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.sound G R (finish s prices) accepted
  have positive : final s.word T.patch=true:=word.symm ▸ final_true S D h16 Q ho hn hp hx hd
  change !G.closed T.patch || !final s.word T.patch || (lookup s prices T.patch).any (succeeds s.word T.patch)=true at result
  rw [G.closed_of_represents R,positive] at result
  simp only [Bool.not_true,Bool.false_or] at result
  obtain ⟨p,read,pass⟩:=(Option.any_eq_true _ _).mp result
  have act : ∃ a,p=price s.word DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors a := by
    cases code : s.route[number T.patch]? with
    | none => simp [lookup,code] at read
    | some j =>
      have located : prices[j]?=some p:=by simpa [lookup,code] using read
      exact (Array.mem_map.mp (Array.mem_of_getElem? located)).imp (fun _ h=>h.2.symm)
  obtain ⟨a,rfl⟩:=act
  by_cases row : a.debt=0
  · have more : (price s.word DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors a).additional.any (fun l=>l.all (DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment.extra T.patch))=true:=by
      simpa only [succeeds,price,row,ite_eq_left] using pass
    cases bkey : DiskCovering.N28.Lower.B16.LowDegree.Marked11.blocks[a.blockIdx]? with
    | none => simp [price,row,bkey] at more
    | some b =>
      cases rkey : b.2.rows[a.rowIdx]? with
      | none => simp [price,row,bkey,rkey] at more
      | some r =>
        by_cases eq : a.key=r.key
        · have proper : (r.charges.filter (fun q=>!MarkedRing.allowed s.word q)).all (DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment.extra T.patch)=true:=by
            simpa [price,row,bkey,rkey,eq] using more
          apply DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment.excludes S D h16 h11 Q ho hn hu.le hx hd (word ▸ slots) b r (List.mem_of_getElem? rkey)
          apply List.all_eq_true.mpr
          intro q hq
          cases base : DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed s.word q with
          | true => simp only [←word,base,Bool.true_or]
          | false =>
            have mem : q ∈ r.charges.filter (fun q => !MarkedRing.allowed s.word q) := List.mem_filter.mpr ⟨hq,show (!MarkedRing.allowed s.word q) = true by rw [base]; rfl⟩
            simp only [←word,base,Bool.false_or]
            exact List.all_eq_true.mp proper q mem
        · simp [price,row,bkey,rkey,eq] at more
  · have pair : (s.word,a.debt)∈DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors ∧ a.debt≤DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.amount (degree s.word T.patch 11) := by
      change (if a.debt = 0 then _ else
        decide ((s.word,a.debt) ∈ DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.anchors) &&
          decide (a.debt ≤ DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.amount (degree s.word T.patch 11))) = true at pass
      rw [ite_eq_right row, Bool.and_eq_true] at pass
      exact ⟨of_decide_eq_true pass.1, of_decide_eq_true pass.2⟩
    have dep : z∈deepSites d:=by simp [D]
    rw [word,exact_degree S D Q,show (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node 11=z by simp [DiskCovering.N28.Lower.Classification.OneDeepPatch.chart]] at pair
    exact DiskCovering.N28.Lower.B16.LowDegree.SinglePaid.banned S h16 Q ho hn hu.le hp hx hd dep a.debt pair.2 pair.1

end
end DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router
