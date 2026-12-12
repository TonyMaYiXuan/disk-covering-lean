module

public import DiskCovering.N29.Lower.Residual.Bridge.WordWindows
public import DiskCovering.N29.Lower.Residual.Bridge.CensusData
public import DiskCovering.N29.Lower.Residual.Bridge.RealBank

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Census
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical
noncomputable section

def key (g : Run→ℕ) := ∑ j,g j*18^(10-j.val)
def interleaveChunked (ks vs : Array ℤ) (chunk : ℕ) : Array (Array ℤ) := Id.run do
  let n := min ks.size vs.size
  let total := 2 * n
  let numChunks := (total + chunk - 1) / chunk
  let mut blocks := Array.emptyWithCapacity numChunks
  let mut cur := Array.emptyWithCapacity chunk
  for i in [:n] do
    cur := cur.push (ks[i]!)
    if cur.size == chunk then blocks := blocks.push cur; cur := Array.emptyWithCapacity chunk
    cur := cur.push (vs[i]!)
    if cur.size == chunk then blocks := blocks.push cur; cur := Array.emptyWithCapacity chunk
  if !cur.isEmpty then blocks := blocks.push cur
  return blocks
def routes := interleaveChunked ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode routeKeys).getD #[]) ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode routeVals).getD #[]) 2048
def field (i : ℕ) : ℤ := (routes.getD (i/2048) #[]).getD (i%2048) 0
def binary (code : ℕ) : ℕ→ℕ→ℕ→ℤ
  | 0,_,_ => 0
  | n+1,lo,hi => if lo<hi then
      let m := (lo+hi)/2
      let v := field (2*m)
      if (code:ℤ)=v then field (2*m+1) else
        if (code:ℤ)<v then binary code n lo m else binary code n (m+1) hi
    else 0
def address (g : Run→ℕ) := binary (key g) 18 0 106992
def offsets := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode offsetsRaw).getD #[]
def edges := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode hopsRaw).getD #[]
def offset (k : ℕ) := (offsets.getD k 0).toNat
def width (k : ℕ) := offset (k+1)-offset k
def code (k : ℕ) (i : Fin (width k)) := (edges.getD (offset k+i.val) 0).toNat
def slot (k : ℕ) (i : Fin (width k)) : Slot := Fin.ofNat 17 (code k i/112)
def endOwner (F : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Rows) (s : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S) (j : Slot) :=
  if DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge F (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j) then j else prevOwner j
def guard (F : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Rows) (k : ℕ) (i : Fin (width k)) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Guard :=
  let n := code k i%112
  let a := slot k i
  let b := slot k (finRotate _ i)
  if n=0 then .forward else if n=1 then .backward else
    let x : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S := Fin.ofNat 10 (if n<12 then n-2 else (n-12)/10)
    let y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S := if n<12 then x else Fin.ofNat 10 (n-12)
    .rod (decide (12≤n)) x y (endOwner F x a) (endOwner F y b)
def reject (g : Run→ℕ) (k : ℕ) := let F := centers g
  decide (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Check (width k) F (slot k) (guard F k))

private theorem slotCode_inner : ∀ s : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S, slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) = .inl s := by decide
private theorem slotCode_outer : ∀ u : Slot, slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u) = .inr u := by decide
private theorem walk_flip : ∀ j : Run, site true (walk j) = walk (flipRun j) := by decide
private theorem flipRun_twice : ∀ j : Run, flipRun (flipRun j) = j := by decide
private theorem flipRun_succ : ∀ j : Run, flipRun (j + 1) + 1 = flipRun j := by decide

private theorem oldSite_false (g : Run → ℕ) : oldSite g false = id := by
  funext i
  have h : ∀ x : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site,
      (match slotCode x with | .inl j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site false j) | .inr j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j) = x := by
    decide
  unfold oldSite oldOwner
  simp only [Bool.false_eq_true, ite_false]
  exact h i

theorem matches_false_eq_true (g : Run → ℕ) : «matches» g false = true := by
  unfold «matches» sourceFor
  simp only [Bool.false_eq_true, ite_false, oldSite_false, Finset.image_id, decide_eq_true_eq]
  intro a ha; exact ha

open scoped Fin.NatCast in
private theorem run_cases : ∀ j : Run,
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by
  decide

open scoped Fin.NatCast in
private theorem sum_run_eq (g : Run → ℕ) :
    ∑ k : Run, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
  simp [Fin.sum_univ_succ]; omega

open scoped Fin.NatCast in
private theorem nat_cast_add_17 (a : ℕ) : ((a + 17 : ℕ) : Slot) = (a : Slot) := by
  apply Fin.ext; simp

open scoped Fin.NatCast in
private theorem startAt_reflected_add (g : Run → ℕ) (hsum : ∑ j, g j = 17) (j : Run) :
    ((startAt (reflected g) (flipRun j) + g j : ℕ) : Slot) =
      pivot (reflected g) - (startAt g j : Slot) := by
  have hs : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 = 17 := by
    rw [← sum_run_eq]; exact hsum
  have h9 : ((9 : ℕ) : Run) = 9 := by decide
  have h8 : ((8 : ℕ) : Run) = 8 := by decide
  have h7 : ((7 : ℕ) : Run) = 7 := by decide
  have h6 : ((6 : ℕ) : Run) = 6 := by decide
  have h5 : ((5 : ℕ) : Run) = 5 := by decide
  have h4 : ((4 : ℕ) : Run) = 4 := by decide
  have h3 : ((3 : ℕ) : Run) = 3 := by decide
  have h2 : ((2 : ℕ) : Run) = 2 := by decide
  have h1 : ((1 : ℕ) : Run) = 1 := by decide
  have h0 : ((0 : ℕ) : Run) = 0 := by decide
  have hf0 : flipRun 0 = 2 := by decide
  have hf1 : flipRun 1 = 1 := by decide
  have hf2 : flipRun 2 = 0 := by decide
  have hf3 : flipRun 3 = 10 := by decide
  have hf4 : flipRun 4 = 9 := by decide
  have hf5 : flipRun 5 = 8 := by decide
  have hf6 : flipRun 6 = 7 := by decide
  have hf7 : flipRun 7 = 6 := by decide
  have hf8 : flipRun 8 = 5 := by decide
  have hf9 : flipRun 9 = 4 := by decide
  have hf10 : flipRun 10 = 3 := by decide
  apply eq_sub_iff_add_eq.mpr
  rw [← Nat.cast_add]
  have hpiv : pivot (reflected g) = ((g 0 + g 1 + g 2 : ℕ) : Slot) := by
    unfold pivot reflected
    simp only [Function.comp_apply, hf0, hf1, hf2]
    congr 1; omega
  rw [hpiv]
  have heq : ∀ a b : ℕ, a = b + 17 → ((a : ℕ) : Slot) = (b : Slot) := by
    intro a b h; rw [h]; exact nat_cast_add_17 b
  rcases run_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [startAt, reflected, Function.comp_apply,
      hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
    simp only [show (0 : Run).val = 0 by decide, show (1 : Run).val = 1 by decide,
      show (2 : Run).val = 2 by decide, show (3 : Run).val = 3 by decide,
      show (4 : Run).val = 4 by decide, show (5 : Run).val = 5 by decide,
      show (6 : Run).val = 6 by decide, show (7 : Run).val = 7 by decide,
      show (8 : Run).val = 8 by decide, show (9 : Run).val = 9 by decide,
      show (10 : Run).val = 10 by decide,
      Finset.sum_range_succ, Finset.sum_range_zero,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
    first | (congr 1; omega) | (apply heq; omega)

open scoped Fin.NatCast in
private theorem startAt_next (g : Run → ℕ) (hsum : ∑ j, g j = 17) (j : Run) :
    ((startAt g j + g j : ℕ) : Slot) = (startAt g (j + 1) : Slot) := by
  have hs : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 = 17 := by
    rw [← sum_run_eq]; exact hsum
  have h9 : ((9 : ℕ) : Run) = 9 := by decide
  have h8 : ((8 : ℕ) : Run) = 8 := by decide
  have h7 : ((7 : ℕ) : Run) = 7 := by decide
  have h6 : ((6 : ℕ) : Run) = 6 := by decide
  have h5 : ((5 : ℕ) : Run) = 5 := by decide
  have h4 : ((4 : ℕ) : Run) = 4 := by decide
  have h3 : ((3 : ℕ) : Run) = 3 := by decide
  have h2 : ((2 : ℕ) : Run) = 2 := by decide
  have h1 : ((1 : ℕ) : Run) = 1 := by decide
  have h0 : ((0 : ℕ) : Run) = 0 := by decide
  have heq : ∀ a : ℕ, a = 17 → ((a : ℕ) : Slot) = (0 : Slot) := by
    intro a h; rw [h]; decide
  rcases run_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [startAt, show (0 : Run) + 1 = 1 by decide, show (1 : Run) + 1 = 2 by decide,
      show (2 : Run) + 1 = 3 by decide, show (3 : Run) + 1 = 4 by decide,
      show (4 : Run) + 1 = 5 by decide, show (5 : Run) + 1 = 6 by decide,
      show (6 : Run) + 1 = 7 by decide, show (7 : Run) + 1 = 8 by decide,
      show (8 : Run) + 1 = 9 by decide, show (9 : Run) + 1 = 10 by decide,
      show (10 : Run) + 1 = 0 by decide,
      show (0 : Run).val = 0 by decide, show (1 : Run).val = 1 by decide,
      show (2 : Run).val = 2 by decide, show (3 : Run).val = 3 by decide,
      show (4 : Run).val = 4 by decide, show (5 : Run).val = 5 by decide,
      show (6 : Run).val = 6 by decide, show (7 : Run).val = 7 by decide,
      show (8 : Run).val = 8 by decide, show (9 : Run).val = 9 by decide,
      show (10 : Run).val = 10 by decide,
      Finset.sum_range_succ, Finset.sum_range_zero,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  apply heq; omega

open scoped Fin.NatCast in
theorem matches_reflected_true (g : Run → ℕ) (hsum : ∑ j, g j = 17) :
    «matches» (reflected g) true = true := by
  unfold «matches» sourceFor
  have hrr : reflected (reflected g) = g := by
    funext j; exact congrArg g (flipRun_twice j)
  simp only [ite_true, hrr, decide_eq_true_eq]
  have hin (s : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S) : oldSite (reflected g) true (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site true s) := by
    simp [oldSite, slotCode_inner]
  have hout (u : Slot) : oldSite (reflected g) true (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u) = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (pivot (reflected g) - u) := by
    simp [oldSite, oldOwner, slotCode_outer]
  intro a ha
  unfold centers at ha ⊢
  rcases Finset.mem_union.mp ha with hside | hsw
  · obtain ⟨j, _, hk⟩ := Finset.mem_biUnion.mp hside
    obtain ⟨k, hkr, rfl⟩ := Finset.mem_image.mp hk
    have hklt : k < g j := Finset.mem_range.mp hkr
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨flipRun j, Finset.mem_univ _, Finset.mem_image.mpr ⟨g j - 1 - k, ?_, ?_⟩⟩
    · apply Finset.mem_range.mpr
      change g j - 1 - k < g (flipRun (flipRun j))
      rw [flipRun_twice]; omega
    · simp only [Finset.image_insert, Finset.image_singleton, hin, hout, walk_flip]
      have hbase := startAt_reflected_add g hsum j
      have hnat : startAt (reflected g) (flipRun j) + (g j - 1 - k) + 1 + k =
          startAt (reflected g) (flipRun j) + g j := by omega
      have hcast : ((startAt (reflected g) (flipRun j) + (g j - 1 - k) : ℕ) : Slot) + 1 + (k : Slot) =
          pivot (reflected g) - (startAt g j : Slot) := by
        rw [← hbase]; push_cast [← hnat]; abel
      have hu1 : ((startAt (reflected g) (flipRun j) + (g j - 1 - k) : ℕ) : Slot) + 1 =
          pivot (reflected g) - ((startAt g j + k : ℕ) : Slot) := by
        have h1 : ((startAt (reflected g) (flipRun j) + (g j - 1 - k) : ℕ) : Slot) + 1 + (k : Slot) + (startAt g j : Slot) =
            pivot (reflected g) := eq_sub_iff_add_eq.mp hcast
        apply eq_sub_iff_add_eq.mpr
        rw [Nat.cast_add (startAt g j) k, ← h1]; abel
      have hu0 : ((startAt (reflected g) (flipRun j) + (g j - 1 - k) : ℕ) : Slot) =
          pivot (reflected g) - (((startAt g j + k : ℕ) : Slot) + 1) := by
        apply eq_sub_iff_add_eq.mpr
        have h1 := eq_sub_iff_add_eq.mp hu1
        rw [← h1]; abel
      rw [← hu1, ← hu0]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsw
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨flipRun (j + 1), Finset.mem_univ _, ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton, hin, hout, flipRun_succ, walk_flip]
    have hbase := startAt_reflected_add g hsum (j + 1)
    have hrg : reflected g (flipRun (j + 1)) = g (j + 1) := congrArg g (flipRun_twice (j + 1))
    rw [hrg, hbase, ← startAt_next g hsum j]
    exact Finset.insert_comm _ _ _

open scoped Fin.NatCast in
private def triList (g : Run → ℕ) : List (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :=
  ((List.finRange 11).flatMap fun j : Run =>
    (List.range (g j)).map fun k =>
      let u : Slot := ((startAt g j + k : ℕ) : Slot)
      (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk j), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (u + 1))) ++
  (List.finRange 11).map fun j : Run =>
    (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk j), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (j + 1)), DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer ((startAt g j + g j : ℕ) : Slot))

private theorem mem_centers_iff_triList (g : Run → ℕ) (f : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    f ∈ centers g ↔ ∃ t ∈ triList g, f = {t.1, t.2.1, t.2.2} := by
  unfold centers triList
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨j, k, hk, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, Or.inl ⟨j, k, hk, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩
  · rintro ⟨t, (⟨j, k, hk, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    · exact Or.inl ⟨j, k, hk, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

private def addTri (adj : Array Nat) (t : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) : Array Nat :=
  let a := t.1.val
  let b := t.2.1.val
  let c := t.2.2.val
  let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  let adj := adj.set! a (adj.getD a 0 ||| m)
  let adj := adj.set! b (adj.getD b 0 ||| m)
  adj.set! c (adj.getD c 0 ||| m)

private theorem setOr_testBit (adj : Array Nat) (hsz : adj.size = 27) (u : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) (m : Nat)
    (x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    ((adj.set! u.val (adj.getD u.val 0 ||| m)).getD x.val 0).testBit y.val =
      ((adj.getD x.val 0).testBit y.val || (decide (x = u) && m.testBit y.val)) := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hxu : x = u
  · subst hxu
    have hlt : x.val < adj.size := by omega
    rw [ite_eq_left rfl, ite_eq_left hlt, Option.getD_some, Nat.testBit_or,
      decide_eq_true rfl, Bool.true_and]
  · have hne : u.val ≠ x.val := fun h => hxu (Fin.ext h.symm)
    rw [ite_eq_right hne, ← Array.getD_eq_getD_getElem?, decide_eq_false hxu,
      Bool.false_and, Bool.or_false]

private theorem addTri_size (adj : Array Nat) (hsz : adj.size = 27)
    (t : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) : (addTri adj t).size = 27 := by
  unfold addTri; simp [hsz]

private theorem testBit_triMask (a b c y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    (((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) : Nat)).testBit y.val =
      decide (y ∈ ({a, b, c} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site)) := by
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
  have h1 (u : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) : (decide (u.val ≤ y.val) && (1 : Nat).testBit (y.val - u.val)) = decide (y = u) := by
    by_cases hyu : y = u
    · subst hyu; simp
    · have hne : y.val ≠ u.val := fun h => hyu (Fin.ext h)
      by_cases hle : u.val ≤ y.val
      · have hpos : 0 < y.val - u.val := by omega
        have htb : (1 : Nat).testBit (y.val - u.val) = false := by
          rw [Bool.eq_false_iff]
          intro ht
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
          omega
        simp [hle, htb, hyu]
      · simp [hle, hyu]
  rw [h1 a, h1 b, h1 c]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : y = a <;> by_cases hb : y = b <;> by_cases hc : y = c <;> simp [ha, hb, hc]

private theorem addTri_testBit (adj : Array Nat) (hsz : adj.size = 27)
    (t : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) (x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    ((addTri adj t).getD x.val 0).testBit y.val =
      ((adj.getD x.val 0).testBit y.val ||
        decide (x ∈ ({t.1, t.2.1, t.2.2} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) ∧
                y ∈ ({t.1, t.2.1, t.2.2} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))) := by
  unfold addTri
  dsimp only
  set m := (1 <<< t.1.val) ||| (1 <<< t.2.1.val) ||| (1 <<< t.2.2.val)
  set adj1 := adj.set! t.1.val (adj.getD t.1.val 0 ||| m)
  set adj2 := adj1.set! t.2.1.val (adj1.getD t.2.1.val 0 ||| m)
  have s1 : adj1.size = 27 := by simp [adj1, hsz]
  have s2 : adj2.size = 27 := by simp [adj2, s1]
  rw [setOr_testBit adj2 s2 t.2.2 m x y, setOr_testBit adj1 s1 t.2.1 m x y, setOr_testBit adj hsz t.1 m x y,
      testBit_triMask t.1 t.2.1 t.2.2 y]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : x = t.1 <;> by_cases hb : x = t.2.1 <;> by_cases hc : x = t.2.2 <;>
    by_cases hy : y = t.1 ∨ y = t.2.1 ∨ y = t.2.2 <;> simp [ha, hb, hc, hy]

private theorem foldl_addTri_testBit (L : List (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))
    (adj : Array Nat) (hsz : adj.size = 27) (x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    ((L.foldl addTri adj).getD x.val 0).testBit y.val =
      ((adj.getD x.val 0).testBit y.val ||
        decide (∃ t ∈ L, x ∈ ({t.1, t.2.1, t.2.2} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) ∧
                         y ∈ ({t.1, t.2.1, t.2.2} : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site))) := by
  induction L generalizing adj with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (addTri_size adj hsz t), addTri_testBit adj hsz t x y, Bool.or_assoc]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | ⟨u, hu, hxy⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨u, Or.inr hu, hxy⟩
    · rintro ⟨u, rfl | hu, hxy⟩
      · exact Or.inl hxy
      · exact Or.inr ⟨u, hu, hxy⟩

private def adjCenters (g : Run → ℕ) : Array Nat :=
  (triList g).foldl addTri (Array.replicate 27 0)

private theorem adjCenters_testBit_iff (g : Run → ℕ) (x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :
    ((adjCenters g).getD x.val 0).testBit y.val = true ↔ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge (centers g) x y := by
  unfold adjCenters
  have hsz : (Array.replicate 27 (0 : Nat)).size = 27 := by simp
  rw [foldl_addTri_testBit _ _ hsz x y]
  have h0 : ((Array.replicate 27 (0 : Nat)).getD x.val 0).testBit y.val = false := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left x.isLt, Option.getD_some,
        Nat.zero_testBit]
  rw [h0, Bool.false_or, decide_eq_true_eq]
  unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    exact ⟨⟨{t.1, t.2.1, t.2.2}, (mem_centers_iff_triList g _).mpr ⟨t, ht, rfl⟩⟩, hx, hy⟩
  · rintro ⟨⟨f, hf⟩, hx, hy⟩
    obtain ⟨t, ht, rfl⟩ := (mem_centers_iff_triList g f).mp hf
    exact ⟨t, ht, hx, hy⟩

private def edgeFast (adj : Array Nat) (x y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) : Bool :=
  (adj.getD x.val 0).testBit y.val

private def endOwnerFast (adj : Array Nat) (s : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S) (j : Slot) : Slot :=
  if edgeFast adj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j) then j else prevOwner j

private def guardFast (adj : Array Nat) (k : ℕ) (i : Fin (width k)) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Guard :=
  let n := code k i % 112
  let a := slot k i
  let b := slot k (finRotate _ i)
  if n = 0 then .forward else if n = 1 then .backward else
    let x : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S := Fin.ofNat 10 (if n < 12 then n - 2 else (n - 12) / 10)
    let y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S := if n < 12 then x else Fin.ofNat 10 (n - 12)
    .rod (decide (12 ≤ n)) x y (endOwnerFast adj x a) (endOwnerFast adj y b)

private def admissibleFast (adj : Array Nat) (i j : Slot) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Guard → Bool
  | .forward => decide (j = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.next17 i)
  | .backward => decide (i = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.next17 j)
  | .rod w x y a b =>
    edgeFast adj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner x) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer a) && decide (a = i ∨ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.next17 a = i) &&
    edgeFast adj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner y) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer b) && decide (b = j ∨ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.next17 b = j) &&
    (if w then decide (x ≠ y) && edgeFast adj (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner x) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner y) else decide (x = y)) &&
    decide ((steps i j : ℚ) * arcTurnCap < 1 - turnLimit w)

private def allAdmissible (adj : Array Nat) (k : ℕ) (i : ℕ) : Bool :=
  if h : i < width k then
    let fi : Fin (width k) := ⟨i, h⟩
    admissibleFast adj (slot k fi) (slot k (finRotate _ fi)) (guardFast adj k fi) &&
      allAdmissible adj k (i + 1)
  else true
termination_by width k - i

private def costSumFast (adj : Array Nat) (k : ℕ) (i : ℕ) (acc : ℚ) : ℚ :=
  if h : i < width k then
    let fi : Fin (width k) := ⟨i, h⟩
    costSumFast adj k (i + 1)
      (acc + DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fi) (slot k (finRotate _ fi)) (guardFast adj k fi))
  else acc
termination_by width k - i

private theorem endOwnerFast_eq (g : Run → ℕ) (s : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.S) (j : Slot) :
    endOwnerFast (adjCenters g) s j = endOwner (centers g) s j := by
  unfold endOwnerFast endOwner edgeFast
  have h := adjCenters_testBit_iff g (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j)
  by_cases he : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.edge (centers g) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner s) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j)
  · rw [h.mpr he, ite_eq_left he]; simp only [ite_true]
  · rw [Bool.eq_false_iff.mpr (mt h.mp he), ite_eq_right he]; simp only [Bool.false_eq_true, ite_false]

private theorem guardFast_eq (g : Run → ℕ) (k : ℕ) (i : Fin (width k)) :
    guardFast (adjCenters g) k i = guard (centers g) k i := by
  unfold guardFast guard
  simp only [endOwnerFast_eq]

private theorem admissibleFast_iff (g : Run → ℕ) (i j : Slot) (gd : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Guard) :
    admissibleFast (adjCenters g) i j gd = true ↔ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible (centers g) i j gd := by
  cases gd with
  | forward => simp [admissibleFast, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible]
  | backward => simp [admissibleFast, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible]
  | rod w x y a b =>
    unfold admissibleFast DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.CanSee edgeFast
    cases w <;> simp only [Bool.and_eq_true, Bool.false_eq_true, ite_false, ite_true,
      decide_eq_true_eq, adjCenters_testBit_iff] <;> tauto

private theorem allAdmissible_iff (g : Run → ℕ) (k : ℕ) (i : ℕ) :
    allAdmissible (adjCenters g) k i = true ↔
      ∀ fi : Fin (width k), i ≤ fi.val →
        DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible (centers g) (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi) := by
  induction hn : width k - i generalizing i with
  | zero =>
    have hge : ¬ i < width k := by omega
    unfold allAdmissible; rw [dite_eq_right hge]
    simp only [true_iff]; intro fi hfi; omega
  | succ d ih =>
    have hlt : i < width k := by omega
    unfold allAdmissible; rw [dite_eq_left hlt]
    simp only [Bool.and_eq_true, guardFast_eq, admissibleFast_iff]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨h0, hrest⟩ fi hfi
      by_cases heq : fi.val = i
      · have : fi = ⟨i, hlt⟩ := Fin.ext heq; subst this; exact h0
      · exact hrest fi (by omega)
    · intro hall
      exact ⟨hall ⟨i, hlt⟩ le_rfl, fun fi hfi => hall fi (by omega)⟩

private theorem costSumFast_eq (g : Run → ℕ) (k : ℕ) (i : ℕ) (acc : ℚ) :
    costSumFast (adjCenters g) k i acc =
      acc + ∑ fi : Fin (width k),
        if i ≤ fi.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi) else 0 := by
  induction hn : width k - i generalizing i acc with
  | zero =>
    have hge : ¬ i < width k := by omega
    unfold costSumFast; rw [dite_eq_right hge]
    have h0 : (∑ fi : Fin (width k),
        if i ≤ fi.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi) else 0) = 0 :=
      Finset.sum_eq_zero fun fi _ => ite_eq_right (by omega)
    rw [h0, add_zero]
  | succ d ih =>
    have hlt : i < width k := by omega
    unfold costSumFast; rw [dite_eq_left hlt]; dsimp only
    rw [guardFast_eq, ih (i + 1) _ (by omega)]
    have hsplit :
        (∑ fi : Fin (width k),
          if i ≤ fi.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi) else 0) =
        DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k ⟨i, hlt⟩) (slot k (finRotate _ ⟨i, hlt⟩)) (guard (centers g) k ⟨i, hlt⟩) +
        (∑ fi : Fin (width k),
          if i + 1 ≤ fi.val then DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k fi) (slot k (finRotate _ fi)) (guard (centers g) k fi) else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hlt⟩ : Fin (width k)))]
      simp only [le_refl, ite_true]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hlt⟩ : Fin (width k)))]
      simp only [show ¬ (i + 1 ≤ i) by omega, ite_false, zero_add]
      refine Finset.sum_congr rfl fun fi hfi => ?_
      have hne : fi.val ≠ i := fun h => (Finset.mem_erase.mp hfi).1 (Fin.ext h)
      by_cases hle : i ≤ fi.val
      · simp [hle, show i + 1 ≤ fi.val by omega]
      · simp [hle, show ¬ (i + 1 ≤ fi.val) by omega]
    rw [hsplit]; ring

@[no_expose] def rejectFast (g : Run → ℕ) (k : ℕ) : Bool :=
  let adj := adjCenters g
  allAdmissible adj k 0 && decide (costSumFast adj k 0 0 < 0)

@[csimp] theorem reject_eq_fast : reject = rejectFast := by
  funext g k
  apply Bool.eq_iff_iff.mpr
  unfold reject rejectFast DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Check
  simp only [Bool.and_eq_true, decide_eq_true_eq, allAdmissible_iff, Nat.zero_le, forall_const,
    costSumFast_eq, ite_true, zero_add]

theorem reject_sound (g : Run→ℕ) (k : ℕ) (test : reject g k=true) (u : Slot→ℝ)
    (sound : ∀ i j c,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Admissible (centers g) i j c → u j-u i≤(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost i j c:ℝ)) : False := by
  obtain ⟨legal,strict⟩ := of_decide_eq_true test
  let p := fun i => u (slot k i)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sound _ _ _ (legal i))
  change (∑ i,(p (finRotate _ i)-p i))≤_ at H
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate _) p,sub_self] at H
  have C : ((∑ i,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.cost (slot k i) (slot k (finRotate _ i)) (guard (centers g) k i):ℚ):ℝ)<0 :=
    by exact_mod_cast strict
  push_cast at C;exact C.not_ge H

def destination (g : Run→ℕ) : Bool :=
  let ref := address g
  if ref<0 then reject g (-1-ref).toNat
  else if h : 0<ref ∧ ref.toNat≤8204 then
    let i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id := ⟨ref.toNat-1,by omega⟩
    decide (∀ j,g j=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i j)
  else false

def checkWord (g : Run→ℕ) : Bool :=
  if key g≤key (reflected g) then
    «matches» g false && («matches» (reflected g) true && destination g)
  else true

def ordinaryIndex (miss : Fin 9) (j : Run) : ℕ :=
  if j=1 then 2 else if 3≤j.val ∧ j.val≠miss.val+3 then 1 else 0
def asWord (miss : Fin 9) (l : List ℕ) (j : Run) :=
  ordinaryIndex miss j+l[j.val]?.getD 0

def choices : ℕ→ℕ→List (List ℕ)
  | 0,m => if m=0 then [[]] else []
  | k+1,m => (List.range (m+1)).flatMap (fun a => (choices k (m-a)).map (a::·))

private theorem has_choice (l : List ℕ) : l∈choices l.length l.sum := by
  induction l with
  | nil => simp [choices]
  | cons x xs ih =>
    simp only [List.length_cons,List.sum_cons,choices,List.mem_flatMap]
    refine ⟨x,List.mem_range.mpr (by omega),?_⟩
    rw [show x+xs.sum-x=xs.sum by omega];exact List.mem_map.mpr ⟨xs,ih,rfl⟩

private theorem choices_spec {k m : ℕ} {l : List ℕ} (hl : l ∈ choices k m) :
    l.length = k ∧ l.sum = m := by
  induction k generalizing m l with
  | zero =>
    unfold choices at hl
    split_ifs at hl with hm
    · simp only [List.mem_singleton] at hl; subst hl; exact ⟨rfl, hm.symm⟩
    · simp at hl
  | succ k ih =>
    simp only [choices, List.mem_flatMap, List.mem_range, List.mem_map] at hl
    obtain ⟨a, ha, xs, hxs, rfl⟩ := hl
    obtain ⟨hlen, hsum⟩ := ih hxs
    exact ⟨by simp [hlen], by simp [hsum]; omega⟩

private theorem ordinaryIndex_sum_le : ∀ miss : Fin 9, ∑ j, ordinaryIndex miss j ≤ 17 := by decide

theorem asWord_sum_eq_17 (miss : Fin 9) {l : List ℕ}
    (hl : l ∈ choices 11 (17 - ∑ j, ordinaryIndex miss j)) :
    ∑ j, asWord miss l j = 17 := by
  obtain ⟨hlen, hsum⟩ := choices_spec hl
  have hle := ordinaryIndex_sum_le miss
  unfold asWord
  rw [Finset.sum_add_distrib]
  have hl_sum : (∑ j : Run, l[j.val]?.getD 0) = l.sum := by
    have heq : l = List.ofFn (fun j : Run => l[j.val]?.getD 0) := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      rw [List.getElem_ofFn, List.getElem?_eq_getElem h1, Option.getD_some]
    conv_rhs => rw [heq]
    exact (List.sum_ofFn (f := fun j : Run => l[j.val]?.getD 0)).symm
  rw [hl_sum, hsum]; omega

@[no_expose] def checkWordFast (g : Run → ℕ) : Bool :=
  if key g ≤ key (reflected g) then destination g else true

theorem checkWord_eq_fast {g : Run → ℕ} (hsum : ∑ j, g j = 17) :
    checkWord g = checkWordFast g := by
  unfold checkWord checkWordFast
  rw [matches_false_eq_true g, matches_reflected_true g hsum]
  simp

@[no_expose] def asWordArr (miss : Fin 9) (a : Array ℕ) (j : Run) : ℕ :=
  ordinaryIndex miss j + a.getD j.val 0

theorem asWordArr_eq (miss : Fin 9) (l : List ℕ) :
    asWordArr miss l.toArray = asWord miss l := by
  funext j
  unfold asWordArr asWord
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]

def family (miss : Fin 9) := (choices 11 (17-∑ j,ordinaryIndex miss j)).all (fun l => checkWord (asWord miss l))

@[no_expose] def familyFast (miss : Fin 9) : Bool :=
  (choices 11 (17 - ∑ j, ordinaryIndex miss j)).all fun l =>
    checkWordFast (asWordArr miss l.toArray)

@[csimp] theorem family_eq_fast : family = familyFast := by
  funext miss
  apply Bool.eq_iff_iff.mpr
  unfold family familyFast
  simp only [List.all_eq_true]
  constructor <;> intro h l hl
  · rw [asWordArr_eq, ← checkWord_eq_fast (asWord_sum_eq_17 miss hl)]
    exact h l hl
  · rw [checkWord_eq_fast (asWord_sum_eq_17 miss hl), ← asWordArr_eq]
    exact h l hl

private theorem sufficient {g : Run→ℕ} (_len : (∑ j,g j)=17) (leaf : 2≤g 1)
    (zeros : (Finset.univ.filter (fun e : Fin 8 => g (ordinary e)=0)).card≤1) :
    ∃ m : Fin 9,∀ j,ordinaryIndex m j≤g j := by
  let V := Finset.univ.filter (fun e : Fin 8 => g (ordinary e)=0)
  by_cases some : V.Nonempty
  · obtain ⟨x,hx⟩ := some
    let m : Fin 9 := ⟨x.val,by omega⟩
    refine ⟨m,fun j => ?_⟩
    unfold ordinaryIndex;split
    next eq => simpa [eq] using leaf
    next =>
      split
      next hit =>
        let e : Fin 8 := ⟨j.val-3,by omega⟩
        have id : ordinary e=j := Fin.ext (by dsimp [ordinary,e];omega)
        by_contra! bad
        have ez : e∈V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [id];omega⟩
        have eq := (Finset.card_le_one.mp zeros) e ez x hx
        have got := congrArg Fin.val eq
        change j.val-3=x.val at got
        change 3≤j.val ∧ j.val≠x.val+3 at hit
        omega
      next => omega
  · refine ⟨8,fun j => ?_⟩
    unfold ordinaryIndex;split
    next eq => simpa [eq] using leaf
    next =>
      split
      next hit =>
        let e : Fin 8 := ⟨j.val-3,by omega⟩
        have id : ordinary e=j := Fin.ext (by dsimp [ordinary,e];omega)
        by_contra! bad
        exact some ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [id];omega⟩⟩
      next => omega

theorem covered {g : Run→ℕ} (all : ∀ m,family m=true) (len : (∑ j,g j)=17) (leaf : 2≤g 1)
    (zeros : (Finset.univ.filter (fun e : Fin 8 => g (ordinary e)=0)).card≤1) : checkWord g=true := by
  obtain ⟨m,low⟩ := sufficient len leaf zeros
  let l := List.ofFn (fun j => g j-ordinaryIndex m j)
  have copy : asWord m l=g := by
    funext j
    unfold asWord
    dsimp only [l]
    rw [List.getElem?_ofFn]
    simp only [j.isLt,dite_true,Option.getD_some]
    exact Nat.add_sub_of_le (low j)
  have total : l.sum+(∑ j,ordinaryIndex m j)=17 := by
    have sumList : l.sum = ∑ j,(g j-ordinaryIndex m j) := List.sum_ofFn
    rw [sumList,←Finset.sum_add_distrib]
    simpa only [Nat.sub_add_cancel (low _)] using len
  have yes := has_choice l
  have length : l.length=11 := by simp [l]
  rw [length,show l.sum=17-∑ j,ordinaryIndex m j by omega] at yes
  exact copy ▸ List.all_eq_true.mp (all m) l yes

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Census
