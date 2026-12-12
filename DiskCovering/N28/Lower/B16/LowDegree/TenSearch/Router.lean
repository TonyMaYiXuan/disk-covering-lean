module

public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Payment

import DiskCovering.N28.Lower.Classification.PatchDense
import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Router
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.LocalPort Exact.Certificate.CompactData DiskCovering.N28.Lower.B16.LowDegree.WideCore
open scoped BigOperators

structure Action where
  blockIdx : Nat
  rowIdx : Nat
  flip : Bool
  fee : ℚ
  key : Nat

def readAction : Reader Action:=fun c=>do
  let (b,c)←readNat c
  let (r,c)←readNat c
  let (flip,c)←readNat c
  let (num,c)←readNat c
  let (den,c)←readNat c
  let key := (DiskCovering.N28.Lower.B16.LowDegree.Marked10.keyGroups[b]?.bind (fun group=>group[r]?)).getD 0
  if flip>1 ∨ den=0 then none else return (⟨b,r,flip==1,(num:ℚ)/den,key⟩,c)

structure Spec where
  word : List Nat
  ports : List (Port 10)
  steps : Array Action
  route : Std.HashMap Nat Nat

def readSpec : Reader Spec:=fun c=>do
  let (word,c)←readList readNat c
  let (ids,c)←readList readNat c
  let (acts,c)←readArray readAction c
  let (changes,c)←readList WideCore.Router.readChanges c
  let routes:=WideCore.Router.rebuild changes
  let ports:=ids.map fun j=>(⟨Fin.ofNat 10 (j/3),Fin.ofNat 3 (j%3)⟩:Port 10)
  return (⟨word,ports,acts,Std.HashMap.ofList routes⟩,c)

def decode (data : Payload):= (Exact.Certificate.CompactData.parse data (readList readSpec)).getD []

structure Price where
  tag : Action
  additional : Option (List Charge)

def price (w : List Nat) (a : Action) : Price :=
  ⟨a,do
    let b←DiskCovering.N28.Lower.B16.LowDegree.Marked10.blocks[a.blockIdx]?
    let r←b.2.rows[a.rowIdx]?
    if a.key != r.key then none else return r.charges.filter (fun q=>!Payment.base w a.fee q)⟩

def succeeds (w : List Nat) (X : Finset Face) (p : Price) :=
  let Y:=relabel p.tag.flip X
  DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt.canPay w Y p.tag.fee && p.additional.any (fun l=>l.all (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Payment.extra Y))

def lookup (s : Spec) (actions : Array Price) (X : Finset Face) := do
  let id←s.route[WideCore.Router.number X]?
  actions[id]?

def finish (s : Spec) (actions : Array Price) (X : Finset Face) :=
  let g:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space s.ports
  !g.closed X || !TenSearch.final s.word X || (lookup s actions X).any (succeeds s.word X)

def checked (s : Spec) :=
  let g:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space s.ports
  let P:=DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build g
  let prices:=s.steps.map (price s.word)
  DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots s.word && s.ports.all (fun p=>(DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 10).contains (s.word,p)) &&
    DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.run g P (finish s prices) 12 ∅ ⟨P.waiting,P.free⟩

private theorem allowed_mono (s : Spec) {X Y : Finset Face} (sub : Y ⊆ X)
    (allowed : (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace s.ports).allowed X = true) :
    (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace s.ports).allowed Y = true := by
  rw [DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace_eq] at allowed ⊢
  change DiskCovering.N28.Lower.B16.LowDegree.TenSearch.noFan s.ports X = true at allowed
  change DiskCovering.N28.Lower.B16.LowDegree.TenSearch.noFan s.ports Y = true
  simp only [DiskCovering.N28.Lower.B16.LowDegree.TenSearch.noFan, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at allowed ⊢
  intro p hp
  rcases allowed p hp with same | fans
  · exact Or.inl same
  · refine Or.inr (fun z => ?_)
    have no := fans z
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at no ⊢
    exact fun allY => no (fun j hj => sub (allY j hj))

private def lookupNum (s : Spec) (actions : Array Price) (pnum : Nat) : Option Price := do
  let id ← s.route[pnum]?
  actions[id]?

private theorem lookup_eq_lookupNum (s : Spec) (prices : Array Price) (X : Finset Face) :
    lookup s prices X = lookupNum s prices (∑ t ∈ X, DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.bit t) := by
  unfold lookup lookupNum
  rw [show WideCore.Router.number X = ∑ t ∈ X, DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.bit t from rfl]

private def runRoute (s : Spec) (prices : Array Price) : Bool :=
  let sp := DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace s.ports
  let fanMasks := WideCore.Router.buildFanMasks sp.faces
    ((s.ports.filter (fun p => p.kind != 0)).flatMap fun p =>
      (List.finRange 2).map fun z => p.steps.map (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.fanFace z))
  let shellAdd : Array Nat := Array.ofFn fun v : Fin 12 =>
    if v.val < 10 then s.word.getD v.val 0 + 1 else 0
  DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runDensePatch12 sp fanMasks shellAdd ((1 <<< 10) ||| (1 <<< 11))
    (fun pnum X => (lookupNum s prices pnum).any (succeeds s.word X))
    (fun X => !TenSearch.finalCached s.word X || (lookup s prices X).any (succeeds s.word X)) 12

private theorem runRoute_eq (s : Spec) (prices : Array Price) :
    runRoute s prices = DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.run (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space s.ports) (DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space s.ports))
      (finish s prices) 12 ∅ ⟨(DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space s.ports)).waiting,
        (DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.build (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space s.ports)).free⟩ := by
  unfold runRoute
  dsimp only
  rw [DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runDensePatch12_eq _ _ _ _ _ _ 12 ?_ ?_,
    DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runDense_eq _ _ 12 (allowed_mono s) (by omega),
    DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace_eq, DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.runClosedCached_eq]
  · congr 1
    funext X
    unfold finish
    rw [DiskCovering.N28.Lower.B16.LowDegree.TenSearch.finalCached_eq, Bool.or_assoc]
  · intro xs hxs
    dsimp only
    have hnodup : (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace s.ports).faces.Nodup := by
      rw [DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace_eq]
      unfold DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space
      dsimp only
      exact WideCore.Router.allSubsets_nodup.filter _
    rw [WideCore.Router.buildFanMasks_all_eq _ hnodup _ xs hxs, DiskCovering.N28.Lower.B16.LowDegree.TenSearch.cachedSpace_eq]
    have hnoFan : ∀ (ports : List (Port 10)) (X : Finset Face),
        (((ports.filter (fun p => p.kind != 0)).flatMap fun p =>
            (List.finRange 2).map fun z => p.steps.map (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.fanFace z)).all
          (fun fs => !(fs.all fun f => decide (f ∈ X)))) = DiskCovering.N28.Lower.B16.LowDegree.TenSearch.noFan ports X := by
      intro ports X
      induction ports with
      | nil => rfl
      | cons p rest ih =>
        by_cases hk : (p.kind == 0) = true
        · have hne : (p.kind != 0) = false := by
            rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp hk
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          change _ = ((p.kind == 0 || decide (∀ z : Fin 2,
            !(p.steps.all fun j => decide (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.fanFace z j ∈ X)) = true)) && DiskCovering.N28.Lower.B16.LowDegree.TenSearch.noFan rest X)
          rw [ih, hk, Bool.true_or, Bool.true_and]
        · have hne : (p.kind != 0) = true := by
            rw [bne_iff_ne]; exact fun eq => hk (beq_iff_eq.mpr eq)
          simp only [List.filter_cons, hne, ↓reduceIte, List.flatMap_cons, List.all_append,
            List.all_map]
          change _ = ((p.kind == 0 || decide (∀ z : Fin 2,
            !(p.steps.all fun j => decide (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.fanFace z j ∈ X)) = true)) && DiskCovering.N28.Lower.B16.LowDegree.TenSearch.noFan rest X)
          rw [ih, Bool.eq_false_iff.mpr hk, Bool.false_or]
          refine congrArg (· && DiskCovering.N28.Lower.B16.LowDegree.TenSearch.noFan rest X) ?_
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Function.comp_def,
            List.all_map, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
    exact hnoFan s.ports _
  · intro X
    dsimp only
    have hdeg (v : Fin 12) :
        (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
          (Array.ofFn fun v : Fin 12 => if v.val < 10 then s.word.getD v.val 0 + 1 else 0).getD v.val 0 =
        DiskCovering.N28.Lower.B16.LowDegree.TenSearch.degree s.word X v := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left v.isLt, Option.getD_some]
      rfl
    have hfin : DiskCovering.N28.Lower.B16.LowDegree.TenSearch.final s.word X = decide (
        (∀ v : Fin 12, 4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
          (Array.ofFn fun v : Fin 12 => if v.val < 10 then s.word.getD v.val 0 + 1 else 0).getD v.val 0) ∧
        (∀ v : Fin 12, (((1 <<< 10) ||| (1 <<< 11) : Nat).testBit v.val = true) →
          (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
            (Array.ofFn fun v : Fin 12 => if v.val < 10 then s.word.getD v.val 0 + 1 else 0).getD v.val 0 ≤ 10) ∧
        (∃ v : Fin 12, (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card +
          (Array.ofFn fun v : Fin 12 => if v.val < 10 then s.word.getD v.val 0 + 1 else 0).getD v.val 0 < 6) ∧
        (∀ i j l : Fin 12, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.Tile 12) ∈ X)) := by
      simp_rw [hdeg]
      unfold DiskCovering.N28.Lower.B16.LowDegree.TenSearch.final
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, fun v hv => ?_, h3, h4⟩
        have hv' : v = DiskCovering.N28.Lower.B16.LowDegree.TenSearch.deep 0 ∨ v = DiskCovering.N28.Lower.B16.LowDegree.TenSearch.deep 1 := by
          fin_cases v <;> first
            | exact absurd hv (by decide)
            | exact Or.inl (by decide)
            | exact Or.inr (by decide)
        rcases hv' with rfl | rfl
        · exact h2 0
        · exact h2 1
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun j => h2 (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.deep j) (by fin_cases j <;> decide), h3, h4⟩
    rw [DiskCovering.N28.Lower.B16.LowDegree.TenSearch.finalCached_eq, hfin, lookup_eq_lookupNum]

private def portKey (wp : List Nat × Port 10) : List Nat × Nat × Nat :=
  (wp.1, wp.2.start.val, wp.2.kind.val)

private theorem portKey_inj {a b : List Nat × Port 10} (h : portKey a = portKey b) : a = b := by
  rcases a with ⟨wa, ⟨sa, ka⟩⟩
  rcases b with ⟨wb, ⟨sb, kb⟩⟩
  simp only [portKey, Prod.mk.injEq] at h
  rcases h with ⟨rfl, hs, hk⟩
  cases Fin.ext hs
  cases Fin.ext hk
  rfl

private def anchorMap : Std.HashMap (List Nat × Nat × Nat) Unit :=
  Std.HashMap.ofList ((DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 10).map fun x => (portKey x, ()))

private theorem anchorMap_contains (w : List Nat) (p : Port 10) :
    anchorMap.contains (portKey (w, p)) = (DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 10).contains (w, p) := by
  rw [Bool.eq_iff_iff, Std.HashMap.contains_iff_mem, anchorMap, Std.HashMap.mem_ofList,
    List.contains_iff_mem, List.contains_iff_mem]
  simp only [List.map_map, Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact portKey_inj heq ▸ ha
  · intro h
    exact ⟨(w, p), h, rfl⟩

private def priceCached (w : List Nat) (a : Action) : Price :=
  ⟨a, do
    let b ← DiskCovering.N28.Lower.B16.LowDegree.Marked10.getBlock a.blockIdx
    let r ← b.2.rows[a.rowIdx]?
    if a.key != r.key then none else return r.charges.filter (fun q => !Payment.base w a.fee q)⟩

private theorem priceCached_eq (w : List Nat) (a : Action) : priceCached w a = price w a := by
  unfold priceCached price
  rw [DiskCovering.N28.Lower.B16.LowDegree.Marked10.getBlock_eq]

@[no_expose] def checkedCached (s : Spec) : Bool :=
  let prices := s.steps.map (priceCached s.word)
  DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots s.word &&
    s.ports.all (fun p => anchorMap.contains (portKey (s.word, p))) &&
    runRoute s prices

theorem checkedCached_eq (s : Spec) : checkedCached s = checked s := by
  have hp : s.steps.map (priceCached s.word) = s.steps.map (price s.word) := by
    congr 1
    funext a
    exact priceCached_eq s.word a
  have ha : (fun p => anchorMap.contains (portKey (s.word, p))) =
      (fun p => (DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 10).contains (s.word, p)) := by
    funext p
    exact anchorMap_contains s.word p
  simp only [checkedCached, checked, hp, ha, runRoute_eq]

@[csimp] theorem checked_eq_cached : checked = checkedCached :=
  funext fun s => (checkedCached_eq s).symm

noncomputable section
open scoped Classical BigOperators
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

theorem excludes (s : Spec) (ok : checked s=true)
    {rev : Bool} (S : Reading 10 A.rim.size rev) (word : s.word=DiskCovering.N28.Lower.Classification.AnnularReading.word A S)
    (h16 : C.count=16) (h10 : A.rim.size=10) (Q : originalBlock A.root=Geometry.Rod.TwoLayerBoundaryCount.interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (hp : PrivateWitnesses d σ) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) : False := by
  let L:=chart S h16 h10 Q
  let G:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.space s.ports
  let prices:=s.steps.map (price s.word)
  obtain ⟨head,run⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨slots,ports⟩:=Bool.and_eq_true_iff.mp head
  have R:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.represents S L h10 hu hn s.ports (fun p hm=>DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.excludes S p h16 (by decide) Q ho hn hu.le hp hx hd
    (word ▸ List.contains_iff_mem.mp (List.all_eq_true.mp ports p hm)))
  have size : L.T.patch.card=12:=by have c:=count16 L.T h16 Q; omega
  have result:=DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast.sound G R (finish s prices) (by simpa only [size] using run)
  have positive : DiskCovering.N28.Lower.B16.LowDegree.TenSearch.final s.word L.T.patch=true:=word.symm ▸ DiskCovering.N28.Lower.B16.LowDegree.TenSearch.final_true S L h16 Q ho hn hp hx hd
  change !G.closed L.T.patch || !TenSearch.final s.word L.T.patch || (lookup s prices L.T.patch).any (succeeds s.word L.T.patch)=true at result
  rw [G.closed_of_represents R,positive] at result
  simp only [Bool.not_true,Bool.false_or] at result
  obtain ⟨p,hit,pass⟩:=(Option.any_eq_true _ _).mp result
  have act : ∃ a,p=price s.word a := by
    cases code : s.route[WideCore.Router.number L.T.patch]? with
    | none => simp [lookup,code] at hit
    | some i =>
      have located : prices[i]?=some p:=by simpa [lookup,code] using hit
      exact (Array.mem_map.mp (Array.mem_of_getElem? located)).imp (fun _ h=>h.2.symm)
  obtain ⟨a,rfl⟩:=act
  obtain ⟨fee,valid⟩:=Bool.and_eq_true_iff.mp pass
  let M:=swap L a.flip
  have debt : DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt.canPay (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) M.T.patch a.fee=true:=by rwa [swapped_patch,←word]
  cases bkey : DiskCovering.N28.Lower.B16.LowDegree.Marked10.blocks[a.blockIdx]? with
  | none => simp [price,bkey] at valid
  | some b =>
    cases rkey : b.2.rows[a.rowIdx]? with
    | none => simp [price,bkey,rkey] at valid
    | some r =>
      by_cases id : a.key=r.key
      · have actual : (r.charges.filter (fun q=>!Payment.base s.word a.fee q)).all (DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Payment.extra M.T.patch)=true:=by
          simpa [M,swapped_patch,price,bkey,rkey,id] using valid
        apply DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Payment.excludes S M h16 Q ho hn hu.le hp hx hd (word ▸ slots) a.fee debt b r (List.mem_of_getElem? rkey)
        intro q hq
        rw [←word]
        cases yes : DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Payment.base s.word a.fee q with
        | true => exact Or.inl rfl
        | false => exact Or.inr (List.all_eq_true.mp actual q (List.mem_filter.mpr ⟨hq,by simp [yes]⟩))
      · simp [price,bkey,rkey,id] at valid

end
end DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Router
