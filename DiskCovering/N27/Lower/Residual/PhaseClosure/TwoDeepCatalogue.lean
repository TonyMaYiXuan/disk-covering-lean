module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.Exact.Bundle00
meta import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Certificate.FinsetMembershipIndex
meta import DiskCovering.Exact.Certificate.FinsetMembershipIndex
public import DiskCovering.Exact.Certificate.TwoDeepGraph
meta import DiskCovering.Exact.Certificate.TwoDeepGraph
public import DiskCovering.N27.Lower.NativeKernel
meta import DiskCovering.N27.Lower.NativeKernel
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.FinRange

@[expose] public section


/-! Complete nine-shell two-deep incidence domain.  All 27 possible
non-rim pairs are retained.  A proved compatible-subset recursion visits
every noncrossing shell graph without scanning the ambient 2^27 bit
cube.  The second deep mask is then recovered by the common exact
incidence theorem, with one global order of the same two deep sites. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate.TwoDeepGraph
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def chord : Fin 27 → Fin 9 × Fin 9 :=
  (fun | 0 => (0,2) | 1 => (0,3) | 2 => (0,4) | 3 => (0,5) | 4 => (0,6) | 5 => (0,7) | 6 => (1,3) | 7 => (1,4) | 8 => (1,5) | 9 => (1,6) | 10 => (1,7) | 11 => (1,8) | 12 => (2,4) | 13 => (2,5) | 14 => (2,6) | 15 => (2,7) | 16 => (2,8) | 17 => (3,5) | 18 => (3,6) | 19 => (3,7) | 20 => (3,8) | 21 => (4,6) | 22 => (4,7) | 23 => (4,8) | 24 => (5,7) | 25 => (5,8) | _ => (6,8))

theorem chord_complete : ∀ a b : Fin 9,a<b → rim a b=false →
    ∃ i : Fin 27,chord i=(a,b) := by native_decide

def compatible (i j : Fin 27) : Bool :=
  decide (¬Crossing (chord i).1 (chord i).2 (chord j).1 (chord j).2)
def shells : List (Finset (Fin 27)) :=
  DiskCovering.N27.Lower.Exact.CompatibleSubsets.enumerate compatible (List.finRange 27)
theorem shells_length : shells.length=4279 := by native_decide

def shell (flags : Finset (Fin 27)) (a b : Fin 9) : Bool :=
  rim a b || decide (∃ i∈flags,chord i=(a,b) ∨ chord i=(b,a))
def skeletonGood (flags : Finset (Fin 27)) : Prop :=
  ∀ a b : Fin 9,shell flags a b=true → (thirds (shell flags) a b).card≤target a b
instance (flags : Finset (Fin 27)) : Decidable (skeletonGood flags) := by
  unfold skeletonGood
  infer_instance

def NoSplitAt (p : Fin 9 × Fin 9) (x : Fin 9 → Bool) : Prop :=
  ¬((∃ c : Fin 9,p.1<c ∧ c<p.2 ∧ x c=true) ∧
    (∃ d : Fin 9,(d<p.1 ∨ p.2<d) ∧ x d=true))
instance (p : Fin 9 × Fin 9) (x : Fin 9 → Bool) : Decidable (NoSplitAt p x) := by
  unfold NoSplitAt
  infer_instance
def coreGood (flags : Finset (Fin 27)) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9) : Prop :=
  IncidenceValid d ∧
  (∀ i∈flags,NoSplitAt (chord i) d.left ∧ NoSplitAt (chord i) d.right) ∧
  4≤leftDegree d ∧ 4≤rightDegree d ∧ maskValue d.left≤maskValue d.right
instance (flags : Finset (Fin 27)) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9) : Decidable (coreGood flags d) := by
  unfold coreGood
  infer_instance

structure Entry where
  flags : Finset (Fin 27)
  left : Fin 512
  joined : Bool
  deriving DecidableEq

def Entry.graph (e : Entry) : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9 :=
  reconstruct (shell e.flags) (mask e.left) e.joined
def Entry.key (e : Entry) : ℕ :=
  1024*maskValue (fun i : Fin 27 => decide (i∈e.flags))+2*e.left.val+bit e.joined

def flagsMask (flags : Finset (Fin 27)) : ℕ := flags.sum (fun i => 2 ^ i.val)

theorem flagsMask_eq_maskValue (flags : Finset (Fin 27)) :
    flagsMask flags = maskValue (fun i : Fin 27 => decide (i ∈ flags)) := by
  unfold flagsMask maskValue
  symm
  trans (Finset.univ.sum fun i : Fin 27 => if i ∈ flags then 2 ^ i.val else 0)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ flags <;> simp [bit, hi]
  · rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun i : Fin 27 => i ∈ flags) = flags := by ext i; simp
    rw [hf]

@[noinline] def entryKeyFast (e : Entry) : ℕ :=
  1024 * flagsMask e.flags + 2 * e.left.val + bit e.joined

@[csimp] theorem entryKey_eq_fast : @Entry.key = @entryKeyFast := by
  funext e
  simp only [Entry.key, entryKeyFast, flagsMask_eq_maskValue]
def family (entries : Fin 9009 → Entry) : Finset Entry := Finset.univ.image entries
def familyIndex (entries : Fin 9009 → Entry) := DiskCovering.Exact.Certificate.FinsetMembershipIndex.ofFin entries Entry.key
def familyContains (entries : Fin 9009 → Entry) (e : Entry) : Bool :=
  DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key (familyIndex entries) e

def rowCheckWith (entries : Fin 9009 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 27)) : Bool :=
  if skeletonGood flags then (List.finRange 512).all (fun x => [false,true].all (fun joined =>
    if coreGood flags (reconstruct (shell flags) (mask x) joined) then
      DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key index ⟨flags,x,joined⟩ else true)) else true
def rowCheckOn (entries : Fin 9009 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 27))
    (adj : Fin 9 → Fin 9 → Bool) (right : Fin 512 → Fin 9 → Bool) : Bool :=
  if skeletonGood flags then (List.finRange 512).all (fun x =>
    [false,true].all (fun joined =>
      if coreGood flags ⟨adj, mask x, right x, joined⟩ then
        DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key index ⟨flags,x,joined⟩ else true)) else true

/-- The cached checker evaluates shell and right-mask entries at their original indices. -/
@[noinline] def rowCheckWithCached (entries : Fin 9009 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 27)) : Bool :=
  let adj := DiskCovering.Exact.Certificate.FiniteTable.materialize (shell flags)
  rowCheckOn entries index flags adj.get
    (fun x => (Vector.ofFn (recoverRight adj.get (mask x))).get)

set_option maxHeartbeats 400000 in
theorem rowCheckWith_eq_cached : @rowCheckWith = @rowCheckWithCached := by
  funext entries index flags
  dsimp only [rowCheckWithCached]
  rw [DiskCovering.Exact.Certificate.FiniteTable.materialize_get]
  have rightGet : (fun x : Fin 512 =>
      (Vector.ofFn (recoverRight (shell flags) (mask x))).get) =
      (fun x => recoverRight (shell flags) (mask x)) :=
    funext fun x => DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn (recoverRight (shell flags) (mask x))
  rw [rightGet]
  rfl

private theorem tdAllAux_eq_true (p : Nat → Bool) (n : Nat) :
    DiskCovering.N27.Lower.NativeKernel.tdAllAux p n = true ↔ ∀ k, k < n → p k = true := by
  induction n with
  | zero => simp [DiskCovering.N27.Lower.NativeKernel.tdAllAux]
  | succ n ih =>
      simp only [DiskCovering.N27.Lower.NativeKernel.tdAllAux, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hn, hlt⟩ k hk
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt'
        · exact hn
        · exact hlt k hlt'
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n))⟩

private theorem tdAllPairsAux_eq_true (p : Nat → Nat → Bool) :
    DiskCovering.N27.Lower.NativeKernel.tdAllPairsAux p 81 = true ↔ ∀ a b : Fin 9, p a.val b.val = true := by
  have hgen : ∀ n : Nat,
      DiskCovering.N27.Lower.NativeKernel.tdAllPairsAux p n = true ↔ ∀ idx, idx < n → p (idx / 9) (idx % 9) = true := by
    intro n
    induction n with
    | zero => simp [DiskCovering.N27.Lower.NativeKernel.tdAllPairsAux]
    | succ n ih =>
        simp only [DiskCovering.N27.Lower.NativeKernel.tdAllPairsAux, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hn, hlt⟩ idx hidx
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hidx) with rfl | hlt'
          · exact hn
          · exact hlt idx hlt'
        · intro h
          exact ⟨h n (Nat.lt_succ_self n), fun idx hidx => h idx (Nat.lt_trans hidx (Nat.lt_succ_self n))⟩
  rw [hgen 81]
  constructor
  · intro h a b
    have hi : a.val * 9 + b.val < 81 := by have ha := a.isLt; have hb := b.isLt; omega
    have hh := h (a.val * 9 + b.val) hi
    have hd : (a.val * 9 + b.val) / 9 = a.val := by have hb := b.isLt; omega
    have hm : (a.val * 9 + b.val) % 9 = b.val := by have hb := b.isLt; omega
    simpa [hd, hm] using hh
  · intro h idx hidx
    exact h ⟨idx / 9, by omega⟩ ⟨idx % 9, by omega⟩

private theorem b15HasBit32_eq_testBit (m : UInt32) {k : Nat} (hk : k < 32) :
    DiskCovering.N27.Lower.NativeKernel.b15HasBit32 m k = m.toNat.testBit k := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15HasBit32
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt32.toNat_inj]
  simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.toUInt32, UInt32.toNat_ofNat']
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h0 : (0 : UInt32).toNat = 0 := rfl
  have hmod : k % 2 ^ 32 % 32 = k := by omega
  rw [h1, h0, hmod, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
  omega

private theorem bit32_testBit (a : Fin 9) (b : Nat) :
    (DiskCovering.N27.Lower.NativeKernel.b15Bit32 a.val).toNat.testBit b = decide (a.val = b) := by
  have hbit : (DiskCovering.N27.Lower.NativeKernel.b15Bit32 a.val).toNat = 2 ^ a.val := by
    have : ∀ j : Fin 9, (DiskCovering.N27.Lower.NativeKernel.b15Bit32 j.val).toNat = 2 ^ j.val := by decide +kernel
    exact this a
  rw [hbit, Nat.testBit_two_pow]

private theorem bit32_lt_512 (a : Fin 9) : (DiskCovering.N27.Lower.NativeKernel.b15Bit32 a.val).toNat < 512 := by
  have : ∀ j : Fin 9, (DiskCovering.N27.Lower.NativeKernel.b15Bit32 j.val).toNat < 512 := by decide +kernel
  exact this a

private theorem tdMask9Aux_lt (p : Nat → Bool) (n : Nat) (hn : n ≤ 9) (acc : UInt32) (hacc : acc.toNat < 512) :
    (DiskCovering.N27.Lower.NativeKernel.tdMask9Aux p n acc).toNat < 512 := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ b ih =>
      dsimp [DiskCovering.N27.Lower.NativeKernel.tdMask9Aux]
      apply ih (by omega)
      split_ifs
      · rw [UInt32.toNat_or]
        exact Nat.or_lt_two_pow (n := 9) hacc (bit32_lt_512 ⟨b, by omega⟩)
      · exact hacc

private theorem tdMask9Aux_testBit (p : Nat → Bool) (n : Nat) (hn : n ≤ 9) (acc : UInt32) (j : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdMask9Aux p n acc).toNat.testBit j.val =
      (acc.toNat.testBit j.val || (decide (j.val < n) && p j.val)) := by
  induction n generalizing acc with
  | zero => simp [DiskCovering.N27.Lower.NativeKernel.tdMask9Aux]
  | succ b ih =>
      dsimp [DiskCovering.N27.Lower.NativeKernel.tdMask9Aux]
      rw [ih (by omega)]
      split_ifs with hp
      · rw [UInt32.toNat_or, Nat.testBit_or, bit32_testBit ⟨b, by omega⟩ j.val]
        by_cases hjb : j.val = b
        · subst hjb; simp [hp]
        · have hjlt : (j.val < b + 1) ↔ j.val < b := by omega
          simp [Ne.symm hjb, hjlt]
      · by_cases hjb : j.val = b
        · subst hjb; simp [hp]
        · have hjlt : (j.val < b + 1) ↔ j.val < b := by omega
          simp [hjlt]

private theorem pop4_spec : ∀ n : Fin 16,
    DiskCovering.N27.Lower.NativeKernel.b15Pop4[n.val]! =
      (if n.val.testBit 0 then 1 else 0) + (if n.val.testBit 1 then 1 else 0) +
      (if n.val.testBit 2 then 1 else 0) + (if n.val.testBit 3 then 1 else 0) := by
  decide +kernel

private theorem tdPop9_eq_card (m : UInt32) :
    DiskCovering.N27.Lower.NativeKernel.tdPop9 m = (Finset.univ.filter (fun a : Fin 9 => m.toNat.testBit a.val = true)).card := by
  unfold DiskCovering.N27.Lower.NativeKernel.tdPop9
  dsimp only
  set n := m.toNat &&& 511
  have hn_lt : n < 512 := Nat.and_lt_two_pow (n := 9) m.toNat (by decide)
  have h0 : n &&& 15 < 16 := by have := Nat.and_le_right (n := n) (m := 15); omega
  have h1 : (n >>> 4) &&& 15 < 16 := by have := Nat.and_le_right (n := n >>> 4) (m := 15); omega
  have h8 : n >>> 8 = if n.testBit 8 then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow,
      show (2 : Nat) ^ 8 = 256 by decide]
    rcases (show n / 256 = 0 ∨ n / 256 = 1 by omega) with h | h <;> simp [h]
  rw [pop4_spec ⟨n &&& 15, h0⟩, pop4_spec ⟨(n >>> 4) &&& 15, h1⟩, h8]
  have ht4 (x : Nat) (k : Nat) (hk : k < 4) : (x &&& 15).testBit k = x.testBit k := by
    rw [Nat.testBit_and]
    have h15 : (15 : Nat).testBit k = true := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    simp [h15]
  have hn_bit (k : Nat) (hk : k < 9) : n.testBit k = m.toNat.testBit k := by
    change (m.toNat &&& 511).testBit k = m.toNat.testBit k
    rw [Nat.testBit_and]
    have h511 : ∀ j : Fin 9, (511 : Nat).testBit j.val = true := by decide +kernel
    simp [h511 ⟨k, hk⟩]
  simp only [ht4 _ 0 (by omega), ht4 _ 1 (by omega), ht4 _ 2 (by omega), ht4 _ 3 (by omega),
    Nat.testBit_shiftRight,
    hn_bit 0 (by omega), hn_bit 1 (by omega), hn_bit 2 (by omega), hn_bit 3 (by omega),
    hn_bit 4 (by omega), hn_bit 5 (by omega), hn_bit 6 (by omega), hn_bit 7 (by omega),
    hn_bit 8 (by omega)]
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, Nat.reduceAdd]
  omega

private theorem tdRim_eq (a b : Fin 9) : DiskCovering.N27.Lower.NativeKernel.tdRim a.val b.val = rim a b := by
  revert a b; decide +kernel
private theorem tdTarget_eq (a b : Fin 9) : DiskCovering.N27.Lower.NativeKernel.tdTarget a.val b.val = target a b := by
  revert a b; decide +kernel
private theorem tdRimAdj_lt (a : Fin 9) : (DiskCovering.N27.Lower.NativeKernel.tdRimAdj[a.val]!).toNat < 512 := by
  revert a; decide +kernel
private theorem tdRimAdj_testBit (a b : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdRimAdj[a.val]!).toNat.testBit b.val = rim a b := by
  revert a b; decide +kernel
private theorem tdChord_spec (i : Fin 27) :
    DiskCovering.N27.Lower.NativeKernel.tdChordA[i.val]! = (chord i).1.val ∧
    DiskCovering.N27.Lower.NativeKernel.tdChordB[i.val]! = (chord i).2.val ∧ (chord i).1 < (chord i).2 := by
  revert i; decide +kernel

private theorem tdRowAdjLoop_lt (fmask : UInt32) (a : Fin 9) (k : Nat) (hk : k ≤ 27)
    (acc : UInt32) (hacc : acc.toNat < 512) :
    (DiskCovering.N27.Lower.NativeKernel.tdRowAdjLoop fmask a.val k acc).toNat < 512 := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ i ih =>
      dsimp [DiskCovering.N27.Lower.NativeKernel.tdRowAdjLoop]
      apply ih (by omega)
      have hi : i < 27 := by omega
      obtain ⟨hu, hv, _⟩ := tdChord_spec ⟨i, hi⟩
      change DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! = (chord ⟨i, hi⟩).1.val at hu
      change DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! = (chord ⟨i, hi⟩).2.val at hv
      have hu9 : DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! < 9 := by rw [hu]; exact (chord ⟨i, hi⟩).1.isLt
      have hv9 : DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! < 9 := by rw [hv]; exact (chord ⟨i, hi⟩).2.isLt
      split_ifs
      · rw [UInt32.toNat_or]
        exact Nat.or_lt_two_pow (n := 9) hacc (bit32_lt_512 ⟨DiskCovering.N27.Lower.NativeKernel.tdChordB[i]!, hv9⟩)
      · rw [UInt32.toNat_or]
        exact Nat.or_lt_two_pow (n := 9) hacc (bit32_lt_512 ⟨DiskCovering.N27.Lower.NativeKernel.tdChordA[i]!, hu9⟩)
      · exact hacc
      · exact hacc

private theorem chord_iff_vals (i : Fin 27) (a b : Fin 9) :
    (chord i = (a, b) ∨ chord i = (b, a)) ↔
      (DiskCovering.N27.Lower.NativeKernel.tdChordA[i.val]! = a.val ∧ DiskCovering.N27.Lower.NativeKernel.tdChordB[i.val]! = b.val) ∨
      (DiskCovering.N27.Lower.NativeKernel.tdChordA[i.val]! = b.val ∧ DiskCovering.N27.Lower.NativeKernel.tdChordB[i.val]! = a.val) := by
  obtain ⟨hu, hv, _⟩ := tdChord_spec i
  rw [hu, hv]
  constructor
  · rintro (h | h) <;>
      [left; right] <;>
      exact ⟨congrArg (fun p : Fin 9 × Fin 9 => p.1.val) h,
             congrArg (fun p : Fin 9 × Fin 9 => p.2.val) h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      [left; right] <;>
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem tdRowAdjLoop_testBit (fmask : UInt32) (a : Fin 9) (k : Nat) (hk : k ≤ 27)
    (acc : UInt32) (b : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdRowAdjLoop fmask a.val k acc).toNat.testBit b.val =
      (acc.toNat.testBit b.val ||
        decide (∃ i : Fin 27, i.val < k ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 fmask i.val = true ∧
          (chord i = (a, b) ∨ chord i = (b, a)))) := by
  induction k generalizing acc with
  | zero => simp [DiskCovering.N27.Lower.NativeKernel.tdRowAdjLoop]
  | succ i ih =>
      dsimp [DiskCovering.N27.Lower.NativeKernel.tdRowAdjLoop]
      rw [ih (by omega)]
      have hi27 : i < 27 := by omega
      obtain ⟨hu, hv, huv⟩ := tdChord_spec ⟨i, hi27⟩
      change DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! = (chord ⟨i, hi27⟩).1.val at hu
      change DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! = (chord ⟨i, hi27⟩).2.val at hv
      have hu_lt : DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! < 9 := by rw [hu]; exact (chord ⟨i, hi27⟩).1.isLt
      have hv_lt : DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! < 9 := by rw [hv]; exact (chord ⟨i, hi27⟩).2.isLt
      have huvn : DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! < DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! := by rw [hu, hv]; exact huv
      have hiff : (∃ j : Fin 27, j.val < i + 1 ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 fmask j.val = true ∧
          (chord j = (a, b) ∨ chord j = (b, a))) ↔
          (∃ j : Fin 27, j.val < i ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 fmask j.val = true ∧
            (chord j = (a, b) ∨ chord j = (b, a))) ∨
          (DiskCovering.N27.Lower.NativeKernel.b15HasBit32 fmask i = true ∧ (chord ⟨i, hi27⟩ = (a, b) ∨ chord ⟨i, hi27⟩ = (b, a))) := by
        constructor
        · rintro ⟨j, hj, hb, hc⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hji | hjlt
          · right; have hjf : j = ⟨i, hi27⟩ := Fin.ext hji; subst hjf; exact ⟨hb, hc⟩
          · left; exact ⟨j, hjlt, hb, hc⟩
        · rintro (⟨j, hj, hb, hc⟩ | ⟨hb, hc⟩)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hb, hc⟩
          · exact ⟨⟨i, hi27⟩, Nat.lt_succ_self i, hb, hc⟩
      have hciff := chord_iff_vals ⟨i, hi27⟩ a b
      change (chord ⟨i, hi27⟩ = (a, b) ∨ chord ⟨i, hi27⟩ = (b, a)) ↔
          (DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! = a.val ∧ DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! = b.val) ∨
          (DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! = b.val ∧ DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! = a.val) at hciff
      by_cases hf : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 fmask i = true
      · simp only [hf, ↓reduceIte]
        by_cases hau : a.val = DiskCovering.N27.Lower.NativeKernel.tdChordA[i]!
        · have hne : a.val ≠ DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! := by omega
          have hbeqt : (a.val == DiskCovering.N27.Lower.NativeKernel.tdChordA[i]!) = true := beq_iff_eq.mpr hau
          simp only [hbeqt, ↓reduceIte, UInt32.toNat_or, Nat.testBit_or,
            bit32_testBit ⟨DiskCovering.N27.Lower.NativeKernel.tdChordB[i]!, hv_lt⟩ b.val]
          have hc1 : (chord ⟨i, hi27⟩ = (a, b) ∨ chord ⟨i, hi27⟩ = (b, a)) ↔
              DiskCovering.N27.Lower.NativeKernel.tdChordB[i]! = b.val := by
            rw [hciff]
            constructor
            · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> omega
            · intro h; left; exact ⟨hau.symm, h⟩
          rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff, hf, true_and, hc1]
          exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
                 fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)⟩
        · by_cases hav : a.val = DiskCovering.N27.Lower.NativeKernel.tdChordB[i]!
          · have hbeqf : (a.val == DiskCovering.N27.Lower.NativeKernel.tdChordA[i]!) = false := beq_false_of_ne hau
            have hbeqt : (a.val == DiskCovering.N27.Lower.NativeKernel.tdChordB[i]!) = true := beq_iff_eq.mpr hav
            simp only [hbeqf, hbeqt, Bool.false_eq_true, ↓reduceIte,
              UInt32.toNat_or, Nat.testBit_or,
              bit32_testBit ⟨DiskCovering.N27.Lower.NativeKernel.tdChordA[i]!, hu_lt⟩ b.val]
            have hc2 : (chord ⟨i, hi27⟩ = (a, b) ∨ chord ⟨i, hi27⟩ = (b, a)) ↔
                DiskCovering.N27.Lower.NativeKernel.tdChordA[i]! = b.val := by
              rw [hciff]
              constructor
              · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
              · intro h; right; exact ⟨h, hav.symm⟩
            rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff, hf, true_and, hc2]
            exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
                   fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)⟩
          · have hbeqf1 : (a.val == DiskCovering.N27.Lower.NativeKernel.tdChordA[i]!) = false := beq_false_of_ne hau
            have hbeqf2 : (a.val == DiskCovering.N27.Lower.NativeKernel.tdChordB[i]!) = false := beq_false_of_ne hav
            simp only [hbeqf1, hbeqf2, Bool.false_eq_true, ↓reduceIte]
            have hc0 : ¬(chord ⟨i, hi27⟩ = (a, b) ∨ chord ⟨i, hi27⟩ = (b, a)) := by
              rw [hciff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> omega
            rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff, hf, true_and, hc0, or_false]
      · have hf' : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 fmask i = false := Bool.eq_false_iff.mpr hf
        simp only [hf', Bool.false_eq_true, ↓reduceIte]
        rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff, hf,
          Bool.false_eq_true, false_and, or_false]

private theorem tdRowAdj_eq (flags : Finset (Fin 27)) (a b : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdRowAdj (UInt32.ofNat (flagsMask flags)) a.val).toNat.testBit b.val = shell flags a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.tdRowAdj shell
  rw [tdRowAdjLoop_testBit _ _ 27 (by omega) _ b, tdRimAdj_testBit]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, _, hi, hc⟩
    have hlt : flagsMask flags < 2 ^ 32 := by
      rw [flagsMask_eq_maskValue]
      exact Nat.lt_trans (maskValue_lt _) (by decide)
    have hbit : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 (UInt32.ofNat (flagsMask flags)) i.val = decide (i ∈ flags) := by
      rw [b15HasBit32_eq_testBit _ (by omega), UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt,
        flagsMask_eq_maskValue, maskValue_testBit]
    rw [hbit, decide_eq_true_eq] at hi
    exact ⟨i, hi, hc⟩
  · rintro ⟨i, hi, hc⟩
    refine ⟨i, i.isLt, ?_, hc⟩
    have hlt : flagsMask flags < 2 ^ 32 := by
      rw [flagsMask_eq_maskValue]
      exact Nat.lt_trans (maskValue_lt _) (by decide)
    rw [b15HasBit32_eq_testBit _ (by omega), UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt,
      flagsMask_eq_maskValue, maskValue_testBit, decide_eq_true_eq]
    exact hi

private theorem tdBuildAdj_get (fmask : UInt32) (a : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj fmask)[a.val]! = DiskCovering.N27.Lower.NativeKernel.tdRowAdj fmask a.val := by
  fin_cases a <;> rfl

private theorem tdBuildAdj_lt (fmask : UInt32) (a : Fin 9) :
    ((DiskCovering.N27.Lower.NativeKernel.tdBuildAdj fmask)[a.val]!).toNat < 512 := by
  rw [tdBuildAdj_get]; exact tdRowAdjLoop_lt fmask a 27 (by omega) _ (tdRimAdj_lt a)

private theorem tdBuildAdj_hasBit (flags : Finset (Fin 27)) (a b : Fin 9) :
    DiskCovering.N27.Lower.NativeKernel.b15HasBit32
      ((DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))[a.val]!) b.val = shell flags a b := by
  rw [b15HasBit32_eq_testBit _ (by omega), tdBuildAdj_get, tdRowAdj_eq]

private theorem tdBuildThirds_get (adj : Array UInt32) (a b : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds adj)[a.val * 9 + b.val]! =
      DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& adj[b.val]!) := by
  unfold DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
  have hi : a.val * 9 + b.val < 81 := by have ha := a.isLt; have hb := b.isLt; omega
  have ha : (a.val * 9 + b.val) / 9 = a.val := by have hb := b.isLt; omega
  have hb : (a.val * 9 + b.val) % 9 = b.val := by have hb := b.isLt; omega
  change (Array.ofFn _)[a.val * 9 + b.val]! = _
  rw [getElem!_pos _ _ (by simp [hi]), Array.getElem_ofFn]
  simp [ha, hb]

private theorem tdBuildThirds_eq (flags : Finset (Fin 27)) (a b : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
      (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags))))[a.val * 9 + b.val]! =
      (thirds (shell flags) a b).card := by
  rw [tdBuildThirds_get, tdPop9_eq_card]
  unfold thirds
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, UInt32.toNat_and, Nat.testBit_and,
    Bool.and_eq_true]
  rw [← b15HasBit32_eq_testBit _ (by omega), ← b15HasBit32_eq_testBit _ (by omega),
    tdBuildAdj_hasBit flags a c, tdBuildAdj_hasBit flags b c]

private theorem tdSkeletonGood_eq (flags : Finset (Fin 27)) :
    DiskCovering.N27.Lower.NativeKernel.tdSkeletonGood
      (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))
      (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
        (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))) =
      decide (skeletonGood flags) := by
  rw [Bool.eq_iff_iff, DiskCovering.N27.Lower.NativeKernel.tdSkeletonGood, tdAllPairsAux_eq_true, decide_eq_true_eq]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    tdBuildAdj_hasBit, tdBuildThirds_eq, skeletonGood]
  constructor
  · intro h a b hab
    rcases h a b with hne | hle
    · rw [hab] at hne; contradiction
    · rwa [← tdTarget_eq a b]
  · intro h a b
    by_cases hab : shell flags a b = true
    · right; rw [tdTarget_eq a b]; exact h a b hab
    · left; exact Bool.eq_false_iff.mpr hab

private theorem tdNZ9_iff (m : UInt32) (hm : m.toNat < 512) :
    (m != (0 : UInt32)) = true ↔ ∃ b : Fin 9, m.toNat.testBit b.val = true := by
  have h512 : ∀ n : Fin 512, (n.val != 0) = decide (∃ b : Fin 9, n.val.testBit b.val = true) := by
    decide +kernel
  have hneq : (m != (0 : UInt32)) = (m.toNat != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt32.toNat_inj]; rfl
  rw [hneq, h512 ⟨m.toNat, hm⟩, decide_eq_true_eq]

private theorem tdRecoverRight_eq (flags : Finset (Fin 27)) (x : Fin 512) (a : Fin 9) :
    DiskCovering.N27.Lower.NativeKernel.b15HasBit32
      (DiskCovering.N27.Lower.NativeKernel.tdRecoverRight (UInt32.ofNat x.val)
        (DiskCovering.N27.Lower.NativeKernel.tdRWithLeft
          (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))
          (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
            (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))))
        (DiskCovering.N27.Lower.NativeKernel.tdRWithoutLeft
          (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))
          (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
            (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))))) a.val =
      recoverRight (shell flags) (mask x) a := by
  set fmask := UInt32.ofNat (flagsMask flags)
  set adj := DiskCovering.N27.Lower.NativeKernel.tdBuildAdj fmask
  set th := DiskCovering.N27.Lower.NativeKernel.tdBuildThirds adj
  set rWL := DiskCovering.N27.Lower.NativeKernel.tdRWithLeft adj th
  set rWNL := DiskCovering.N27.Lower.NativeKernel.tdRWithoutLeft adj th
  set lmask := UInt32.ofNat x.val
  have hl_toNat : lmask.toNat = x.val := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  have hl_bit (j : Fin 9) : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask j.val = mask x j := by
    rw [b15HasBit32_eq_testBit _ (by omega), hl_toNat, mask, Nat.testBit_eq_decide_div_mod_eq]
  have hrWL_get : rWL[a.val]! =
      DiskCovering.N27.Lower.NativeKernel.tdMask9Aux
        (fun b => DiskCovering.N27.Lower.NativeKernel.b15HasBit32 adj[a.val]! b &&
          (th[a.val * 9 + b]! + 2 == DiskCovering.N27.Lower.NativeKernel.tdTarget a.val b)) 9 0 := by
    unfold rWL DiskCovering.N27.Lower.NativeKernel.tdRWithLeft
    rw [getElem!_pos _ _ (by simp [a.isLt]), Array.getElem_ofFn]
  have hrWNL_get : rWNL[a.val]! =
      DiskCovering.N27.Lower.NativeKernel.tdMask9Aux
        (fun b => DiskCovering.N27.Lower.NativeKernel.b15HasBit32 adj[a.val]! b &&
          (th[a.val * 9 + b]! + 1 == DiskCovering.N27.Lower.NativeKernel.tdTarget a.val b)) 9 0 := by
    unfold rWNL DiskCovering.N27.Lower.NativeKernel.tdRWithoutLeft
    rw [getElem!_pos _ _ (by simp [a.isLt]), Array.getElem_ofFn]
  have hrWL_lt : rWL[a.val]!.toNat < 512 := by rw [hrWL_get]; exact tdMask9Aux_lt _ 9 (by omega) 0 (by decide)
  have hrWNL_lt : rWNL[a.val]!.toNat < 512 := by rw [hrWNL_get]; exact tdMask9Aux_lt _ 9 (by omega) 0 (by decide)
  have hbeq (m n : Nat) : (m == n) = decide (m = n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  have hrWL_bit (b : Fin 9) :
      rWL[a.val]!.toNat.testBit b.val = (shell flags a b && decide ((thirds (shell flags) a b).card + 2 = target a b)) := by
    rw [hrWL_get, tdMask9Aux_testBit _ 9 (by omega) 0 b,
      show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit, Bool.false_or,
      decide_eq_true b.isLt, Bool.true_and]
    exact congrArg₂ (· && ·) (tdBuildAdj_hasBit flags a b)
      (by rw [tdBuildThirds_eq flags a b, tdTarget_eq a b, hbeq])
  have hrWNL_bit (b : Fin 9) :
      rWNL[a.val]!.toNat.testBit b.val = (shell flags a b && decide ((thirds (shell flags) a b).card + 1 = target a b)) := by
    rw [hrWNL_get, tdMask9Aux_testBit _ 9 (by omega) 0 b,
      show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit, Bool.false_or,
      decide_eq_true b.isLt, Bool.true_and]
    exact congrArg₂ (· && ·) (tdBuildAdj_hasBit flags a b)
      (by rw [tdBuildThirds_eq flags a b, tdTarget_eq a b, hbeq])
  rw [b15HasBit32_eq_testBit _ (by omega), DiskCovering.N27.Lower.NativeKernel.tdRecoverRight,
    tdMask9Aux_testBit _ 9 (by omega) 0 a,
    show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit, Bool.false_or,
    decide_eq_true a.isLt, Bool.true_and]
  rw [Bool.eq_iff_iff]
  unfold recoverRight
  rw [decide_eq_true_eq]
  by_cases hla : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = true
  · have hmx : mask x a = true := by rwa [← hl_bit a]
    simp only [hla, ↓reduceIte]
    have hlt9 : (((rWL[a.val]! &&& lmask) ||| (rWNL[a.val]! &&& ((511 : UInt32) ^^^ lmask)))).toNat < 512 := by
      rw [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_and]
      exact Nat.or_lt_two_pow (n := 9)
        (Nat.lt_of_le_of_lt Nat.and_le_left hrWL_lt)
        (Nat.lt_of_le_of_lt Nat.and_le_left hrWNL_lt)
    rw [tdNZ9_iff _ hlt9]
    constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨b, ?_⟩
    · rw [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_xor,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor] at hb
      have h511 : (511 : UInt32).toNat.testBit b.val = true := by
        have : ∀ j : Fin 9, (511 : Nat).testBit j.val = true := by decide +kernel
        exact this b
      have hlb : lmask.toNat.testBit b.val = mask x b := by
        rw [← b15HasBit32_eq_testBit _ (by omega), hl_bit b]
      rw [hrWL_bit b, hrWNL_bit b, hlb, h511] at hb
      unfold rightEdge
      cases hmb : mask x b
      · simp [hmb, hmx, bit] at hb ⊢; exact hb
      · simp [hmb, hmx, bit] at hb ⊢; exact hb
    · rw [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_xor,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor]
      have h511 : (511 : UInt32).toNat.testBit b.val = true := by
        have : ∀ j : Fin 9, (511 : Nat).testBit j.val = true := by decide +kernel
        exact this b
      have hlb : lmask.toNat.testBit b.val = mask x b := by
        rw [← b15HasBit32_eq_testBit _ (by omega), hl_bit b]
      rw [hrWL_bit b, hrWNL_bit b, hlb, h511]
      unfold rightEdge at hb
      cases hmb : mask x b
      · simp [hmb, hmx, bit] at hb ⊢; exact hb
      · simp [hmb, hmx, bit] at hb ⊢; exact hb
  · have hla' : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = false := Bool.eq_false_iff.mpr hla
    have hmx : mask x a = false := by rw [← hl_bit a, hla']
    simp only [hla', Bool.false_eq_true, ↓reduceIte]
    rw [tdNZ9_iff _ hrWNL_lt]
    constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨b, ?_⟩
    · rw [hrWNL_bit b] at hb; unfold rightEdge; simpa [hmx, bit] using hb
    · rw [hrWNL_bit b]; unfold rightEdge at hb; simpa [hmx, bit] using hb

private theorem tdBetween_lt (i : Fin 27) : (DiskCovering.N27.Lower.NativeKernel.tdBetween[i.val]!).toNat < 512 := by
  revert i; decide +kernel
private theorem tdOutside_lt (i : Fin 27) : (DiskCovering.N27.Lower.NativeKernel.tdOutside[i.val]!).toNat < 512 := by
  revert i; decide +kernel
private theorem tdBetween_testBit (i : Fin 27) (c : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdBetween[i.val]!).toNat.testBit c.val = decide ((chord i).1 < c ∧ c < (chord i).2) := by
  revert i c; decide +kernel
private theorem tdOutside_testBit (i : Fin 27) (d : Fin 9) :
    (DiskCovering.N27.Lower.NativeKernel.tdOutside[i.val]!).toNat.testBit d.val = decide (d < (chord i).1 ∨ (chord i).2 < d) := by
  revert i d; decide +kernel

private theorem tdNoSplitAll_eq (flags : Finset (Fin 27)) (m : UInt32) (f : Fin 9 → Bool)
    (hm : ∀ c : Fin 9, m.toNat.testBit c.val = f c) :
    DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll (UInt32.ofNat (flagsMask flags)) m =
      decide (∀ i ∈ flags, NoSplitAt (chord i) f) := by
  rw [Bool.eq_iff_iff, DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll, tdAllAux_eq_true, decide_eq_true_eq]
  have hflag (i : Fin 27) :
      DiskCovering.N27.Lower.NativeKernel.b15HasBit32 (UInt32.ofNat (flagsMask flags)) i.val = decide (i ∈ flags) := by
    have hlt : flagsMask flags < 2 ^ 32 := by
      rw [flagsMask_eq_maskValue]; exact Nat.lt_trans (maskValue_lt _) (by decide)
    rw [b15HasBit32_eq_testBit _ (by omega), UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt,
      flagsMask_eq_maskValue, maskValue_testBit]
  have hitem (i : Fin 27) :
      (!(((m &&& DiskCovering.N27.Lower.NativeKernel.tdBetween[i.val]!) != (0 : UInt32)) &&
          ((m &&& DiskCovering.N27.Lower.NativeKernel.tdOutside[i.val]!) != (0 : UInt32)))) = true ↔
        NoSplitAt (chord i) f := by
    have hb_lt : (m &&& DiskCovering.N27.Lower.NativeKernel.tdBetween[i.val]!).toNat < 512 := by
      rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (tdBetween_lt i)
    have ho_lt : (m &&& DiskCovering.N27.Lower.NativeKernel.tdOutside[i.val]!).toNat < 512 := by
      rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (tdOutside_lt i)
    have hnand (p q : Bool) : ((!(p && q)) = true) ↔ ¬(p = true ∧ q = true) := by
      cases p <;> cases q <;> decide
    rw [hnand, tdNZ9_iff _ hb_lt, tdNZ9_iff _ ho_lt]
    simp only [UInt32.toNat_and, Nat.testBit_and, Bool.and_eq_true, hm, tdBetween_testBit,
      tdOutside_testBit, decide_eq_true_eq]
    unfold NoSplitAt
    constructor
    · rintro h ⟨⟨c, hc1, hc2, hfc⟩, ⟨d, hd, hfd⟩⟩
      exact h ⟨⟨c, hfc, hc1, hc2⟩, ⟨d, hfd, hd⟩⟩
    · rintro h ⟨⟨c, hfc, hc1, hc2⟩, ⟨d, hfd, hd⟩⟩
      exact h ⟨⟨c, hc1, hc2, hfc⟩, ⟨d, hd, hfd⟩⟩
  constructor
  · intro hall i hi
    have hh := hall i.val i.isLt
    rw [Bool.or_eq_true, hflag i, decide_eq_true hi] at hh
    rcases hh with h0 | h1
    · contradiction
    · exact (hitem i).mp h1
  · intro hall k hk
    by_cases hmem : (⟨k, hk⟩ : Fin 27) ∈ flags
    · rw [Bool.or_eq_true]; right; exact (hitem ⟨k, hk⟩).mpr (hall ⟨k, hk⟩ hmem)
    · have hf := hflag ⟨k, hk⟩
      simp only [hmem, decide_false] at hf
      rw [Bool.or_eq_true]; left; simp [hf]

private theorem shell_irrefl (flags : Finset (Fin 27)) (a : Fin 9) : shell flags a a = false := by
  unfold shell
  simp only [Bool.or_eq_false_iff]
  constructor
  · revert a; decide +kernel
  · rw [decide_eq_false_iff_not]
    rintro ⟨i, _, h | h⟩ <;> have hc := (tdChord_spec i).2.2 <;>
      [have h1 := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) h;
       have h1 := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) h] <;>
      [have h2 := congrArg (fun p : Fin 9 × Fin 9 => p.2.val) h;
       have h2 := congrArg (fun p : Fin 9 × Fin 9 => p.2.val) h] <;>
      · dsimp at h1 h2; omega

private theorem shell_symm (flags : Finset (Fin 27)) (a b : Fin 9) : shell flags a b = shell flags b a := by
  unfold shell
  have hr : rim a b = rim b a := by revert a b; decide +kernel
  rw [hr]
  congr 1
  apply decide_eq_decide.mpr
  constructor <;> rintro ⟨i, hi, h⟩ <;> exact ⟨i, hi, h.symm⟩

private theorem shell_rim (flags : Finset (Fin 27)) (a b : Fin 9) (h : rim a b = true) :
    shell flags a b = true := by
  unfold shell; simp [h]

private theorem eq_of_lt512_testBit {m n : Nat} (hm : m < 512) (hn : n < 512)
    (h : ∀ j : Fin 9, m.testBit j.val = n.testBit j.val) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · exact h ⟨k, hk⟩
  · have hk2 : 512 ≤ 2 ^ k := by
      have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hk2),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hk2)]

private theorem tdCoreGoodBody_eq (flags : Finset (Fin 27)) (x : Fin 512) (joined : Bool) :
    (let fmask := UInt32.ofNat (flagsMask flags)
     let adj := DiskCovering.N27.Lower.NativeKernel.tdBuildAdj fmask
     let th := DiskCovering.N27.Lower.NativeKernel.tdBuildThirds adj
     let lmask := UInt32.ofNat x.val
     let rmask := DiskCovering.N27.Lower.NativeKernel.tdRecoverRight lmask
       (DiskCovering.N27.Lower.NativeKernel.tdRWithLeft adj th)
       (DiskCovering.N27.Lower.NativeKernel.tdRWithoutLeft adj th)
     decide (lmask.toNat ≤ rmask.toNat) &&
       DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll fmask lmask &&
       DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll fmask rmask &&
       DiskCovering.N27.Lower.NativeKernel.tdCoreGoodBody adj th lmask rmask joined) =
      decide (coreGood flags (reconstruct (shell flags) (mask x) joined)) := by
  dsimp only
  set fmask := UInt32.ofNat (flagsMask flags)
  set adj := DiskCovering.N27.Lower.NativeKernel.tdBuildAdj fmask
  set th := DiskCovering.N27.Lower.NativeKernel.tdBuildThirds adj
  set lmask := UInt32.ofNat x.val
  set rmask := DiskCovering.N27.Lower.NativeKernel.tdRecoverRight lmask
    (DiskCovering.N27.Lower.NativeKernel.tdRWithLeft adj th)
    (DiskCovering.N27.Lower.NativeKernel.tdRWithoutLeft adj th)
  set d := reconstruct (shell flags) (mask x) joined
  have hl_lt : lmask.toNat < 512 := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]; exact x.isLt
  have hl_toNat : lmask.toNat = x.val := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  have hl_bit (a : Fin 9) : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = mask x a := by
    rw [b15HasBit32_eq_testBit _ (by omega), hl_toNat, mask, Nat.testBit_eq_decide_div_mod_eq]
  have hr_lt : rmask.toNat < 512 := tdMask9Aux_lt _ 9 (by omega) 0 (by decide)
  have hr_bit (a : Fin 9) : DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = recoverRight (shell flags) (mask x) a :=
    tdRecoverRight_eq flags x a
  have hl_tb (a : Fin 9) : lmask.toNat.testBit a.val = d.left a := by
    rw [← b15HasBit32_eq_testBit _ (by omega)]; exact hl_bit a
  have hr_tb (a : Fin 9) : rmask.toNat.testBit a.val = d.right a := by
    rw [← b15HasBit32_eq_testBit _ (by omega)]; exact hr_bit a
  have hl_mv : lmask.toNat = maskValue d.left :=
    eq_of_lt512_testBit hl_lt (maskValue_lt _) (fun j => by rw [hl_tb j, maskValue_testBit])
  have hr_mv : rmask.toNat = maskValue d.right :=
    eq_of_lt512_testBit hr_lt (maskValue_lt _) (fun j => by rw [hr_tb j, maskValue_testBit])
  have hpopL : DiskCovering.N27.Lower.NativeKernel.tdPop9 lmask = (Finset.univ.filter (fun a : Fin 9 => d.left a = true)).card := by
    rw [tdPop9_eq_card]; congr 1; ext a; simp [hl_tb a]
  have hpopR : DiskCovering.N27.Lower.NativeKernel.tdPop9 rmask = (Finset.univ.filter (fun a : Fin 9 => d.right a = true)).card := by
    rw [tdPop9_eq_card]; congr 1; ext a; simp [hr_tb a]
  have hpopJ : DiskCovering.N27.Lower.NativeKernel.tdPop9 (lmask &&& rmask) = joinedCount d := by
    rw [tdPop9_eq_card, joinedCount]; congr 1; ext a
    simp [UInt32.toNat_and, Nat.testBit_and, hl_tb a, hr_tb a]
  have hpopAL (a : Fin 9) : DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& lmask) = (along d.shell d.left a).card := by
    rw [tdPop9_eq_card, along]; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, UInt32.toNat_and, Nat.testBit_and,
      Bool.and_eq_true]
    rw [← b15HasBit32_eq_testBit _ (by omega), tdBuildAdj_hasBit flags a b, hl_tb b]; rfl
  have hpopAR (a : Fin 9) : DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& rmask) = (along d.shell d.right a).card := by
    rw [tdPop9_eq_card, along]; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, UInt32.toNat_and, Nat.testBit_and,
      Bool.and_eq_true]
    rw [← b15HasBit32_eq_testBit _ (by omega), tdBuildAdj_hasBit flags a b, hr_tb b]; rfl
  have h_nsL : (DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll fmask lmask = true) ↔ ∀ i ∈ flags, NoSplitAt (chord i) d.left := by
    rw [tdNoSplitAll_eq flags lmask d.left hl_tb, decide_eq_true_eq]
  have h_nsR : (DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll fmask rmask = true) ↔ ∀ i ∈ flags, NoSplitAt (chord i) d.right := by
    rw [tdNoSplitAll_eq flags rmask d.right hr_tb, decide_eq_true_eq]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold DiskCovering.N27.Lower.NativeKernel.tdCoreGoodBody coreGood IncidenceValid
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, tdAllAux_eq_true, tdAllPairsAux_eq_true, hl_mv, hr_mv]
  have h_ld : (4 ≤ DiskCovering.N27.Lower.NativeKernel.tdPop9 lmask + if joined = true then 1 else 0) ↔ 4 ≤ leftDegree d := by
    rw [leftDegree, hpopL]; cases joined <;> rfl
  have h_rd : (4 ≤ DiskCovering.N27.Lower.NativeKernel.tdPop9 rmask + if joined = true then 1 else 0) ↔ 4 ≤ rightDegree d := by
    rw [rightDegree, hpopR]; cases joined <;> rfl
  have h_j : (joined = false ∨ DiskCovering.N27.Lower.NativeKernel.tdPop9 (lmask &&& rmask) = 2) ↔
      (d.joined = true → joinedCount d = 2) := by
    rw [hpopJ]; cases joined <;> simp [d, reconstruct]
  have h_lc : (∀ k, k < 9 → (DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask k = false ∨
      DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[k]! &&& lmask) +
        (if joined = true ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask k = true then 1 else 0) = 2)) ↔
      (∀ a : Fin 9, d.left a = true → leftCount d a = 2) := by
    constructor
    · intro h a ha
      rcases h a.val a.isLt with h0 | h2
      · change DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = false at h0
        rw [hl_bit a] at h0; change d.left a = false at h0; rw [ha] at h0; contradiction
      · unfold leftCount; change DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& lmask) + _ = 2 at h2
        rw [← hpopAL a]
        have hrr : d.right a = DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val := (hr_bit a).symm
        change DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& lmask) + bit (joined && d.right a) = 2
        rw [hrr]
        have : bit (joined && DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val) =
            if joined = true ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = true then 1 else 0 := by
          cases joined <;> cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val <;> rfl
        rw [this]; exact h2
    · intro h k hk
      let a : Fin 9 := ⟨k, hk⟩
      by_cases ha : d.left a = true
      · right; have h2 := h a ha; unfold leftCount at h2
        rw [← hpopAL a] at h2
        have hrr : d.right a = DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val := (hr_bit a).symm
        change DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& lmask) + bit (joined && d.right a) = 2 at h2
        rw [hrr] at h2
        have : bit (joined && DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val) =
            if joined = true ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = true then 1 else 0 := by
          cases joined <;> cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val <;> rfl
        rwa [← this]
      · left; change DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = false
        rw [hl_bit a]; exact Bool.eq_false_iff.mpr ha
  have h_rc : (∀ k, k < 9 → (DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask k = false ∨
      DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[k]! &&& rmask) +
        (if joined = true ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask k = true then 1 else 0) = 2)) ↔
      (∀ a : Fin 9, d.right a = true → rightCount d a = 2) := by
    constructor
    · intro h a ha
      rcases h a.val a.isLt with h0 | h2
      · change DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = false at h0
        rw [hr_bit a] at h0; change d.right a = false at h0; rw [ha] at h0; contradiction
      · unfold rightCount; change DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& rmask) + _ = 2 at h2
        rw [← hpopAR a]
        have hll : d.left a = DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val := (hl_bit a).symm
        change DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& rmask) + bit (joined && d.left a) = 2
        rw [hll]
        have : bit (joined && DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val) =
            if joined = true ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = true then 1 else 0 := by
          cases joined <;> cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val <;> rfl
        rw [this]; exact h2
    · intro h k hk
      let a : Fin 9 := ⟨k, hk⟩
      by_cases ha : d.right a = true
      · right; have h2 := h a ha; unfold rightCount at h2
        rw [← hpopAR a] at h2
        have hll : d.left a = DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val := (hl_bit a).symm
        change DiskCovering.N27.Lower.NativeKernel.tdPop9 (adj[a.val]! &&& rmask) + bit (joined && d.left a) = 2 at h2
        rw [hll] at h2
        have : bit (joined && DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val) =
            if joined = true ∧ DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = true then 1 else 0 := by
          cases joined <;> cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val <;> rfl
        rwa [← this]
      · left; change DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = false
        rw [hr_bit a]; exact Bool.eq_false_iff.mpr ha
  have h_sc : (∀ a b : Fin 9, DiskCovering.N27.Lower.NativeKernel.b15HasBit32 adj[a.val]! b.val = false ∨
      th[a.val * 9 + b.val]! +
        (if DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = true ∧
            DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask b.val = true then 1 else 0) +
        (if DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = true ∧
            DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask b.val = true then 1 else 0) =
        DiskCovering.N27.Lower.NativeKernel.tdTarget a.val b.val) ↔
      (∀ a b : Fin 9, d.shell a b = true → shellCount d a b = target a b) := by
    constructor
    · intro h a b hab
      rcases h a b with h0 | h2
      · rw [tdBuildAdj_hasBit flags a b] at h0; change d.shell a b = false at h0
        rw [hab] at h0; contradiction
      · unfold shellCount; change (thirds (shell flags) a b).card + _ + _ = target a b
        rw [← tdBuildThirds_eq flags a b, ← tdTarget_eq a b]
        have hbL : bit (d.left a && d.left b) =
            if DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = true ∧
               DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask b.val = true then 1 else 0 := by
          change bit (mask x a && mask x b) = _; rw [← hl_bit a, ← hl_bit b]
          cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val <;>
            cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask b.val <;> rfl
        have hbR : bit (d.right a && d.right b) =
            if DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = true ∧
               DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask b.val = true then 1 else 0 := by
          change bit (recoverRight (shell flags) (mask x) a && recoverRight (shell flags) (mask x) b) = _
          rw [← hr_bit a, ← hr_bit b]
          cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val <;>
            cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask b.val <;> rfl
        rw [hbL, hbR]; exact h2
    · intro h a b
      by_cases hab : d.shell a b = true
      · right; have h2 := h a b hab; unfold shellCount at h2
        change (thirds (shell flags) a b).card + _ + _ = target a b at h2
        rw [← tdBuildThirds_eq flags a b, ← tdTarget_eq a b] at h2
        have hbL : bit (d.left a && d.left b) =
            if DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val = true ∧
               DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask b.val = true then 1 else 0 := by
          change bit (mask x a && mask x b) = _; rw [← hl_bit a, ← hl_bit b]
          cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask a.val <;>
            cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 lmask b.val <;> rfl
        have hbR : bit (d.right a && d.right b) =
            if DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val = true ∧
               DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask b.val = true then 1 else 0 := by
          change bit (recoverRight (shell flags) (mask x) a && recoverRight (shell flags) (mask x) b) = _
          rw [← hr_bit a, ← hr_bit b]
          cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask a.val <;>
            cases DiskCovering.N27.Lower.NativeKernel.b15HasBit32 rmask b.val <;> rfl
        rwa [← hbL, ← hbR]
      · left; rw [tdBuildAdj_hasBit flags a b]; exact Bool.eq_false_iff.mpr hab
  have h1 : ∀ a : Fin 9, d.shell a a = false := shell_irrefl flags
  have h2 : ∀ a b : Fin 9, d.shell a b = d.shell b a := shell_symm flags
  have h3 : ∀ a b : Fin 9, rim a b = true → d.shell a b = true := shell_rim flags
  have h_ns : ((∀ i ∈ flags, NoSplitAt (chord i) d.left) ∧
      (∀ i ∈ flags, NoSplitAt (chord i) d.right)) ↔
      (∀ i ∈ flags, NoSplitAt (chord i) d.left ∧ NoSplitAt (chord i) d.right) :=
    ⟨fun ⟨hL, hR⟩ i hi => ⟨hL i hi, hR i hi⟩,
     fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩
  rw [h_nsL, h_nsR, h_ld, h_rd, h_j, h_lc, h_rc, h_sc, ← h_ns]
  constructor
  · intro hL
    exact ⟨⟨h1, h2, h3, hL.2.2, hL.2.1.1.2, hL.2.1.2, hL.2.1.1.1.2⟩,
      ⟨hL.1.1.2, hL.1.2⟩, hL.2.1.1.1.1.1, hL.2.1.1.1.1.2, hL.1.1.1⟩
  · intro hR
    exact ⟨⟨⟨hR.2.2.2.2, hR.2.1.1⟩, hR.2.1.2⟩,
      ⟨⟨⟨⟨hR.2.2.1, hR.2.2.2.1⟩, hR.1.2.2.2.2.2.2⟩, hR.1.2.2.2.2.1⟩, hR.1.2.2.2.2.2.1⟩, hR.1.2.2.2.1⟩

private theorem tdCandidatesAux_all (fmask : UInt32) (adj rWL rWNL : Array UInt32)
    (th : Array Nat) (p : Nat → Bool) (fuel x : Nat) (acc : Array Nat) :
    (DiskCovering.N27.Lower.NativeKernel.tdCandidatesAux fmask adj rWL rWNL th fuel x acc).all p =
      (acc.all p && (List.range fuel).all fun off =>
        let k := x + off
        let lmask := k.toUInt32
        let rmask := DiskCovering.N27.Lower.NativeKernel.tdRecoverRight lmask rWL rWNL
        if decide (lmask.toNat ≤ rmask.toNat) &&
            DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll fmask lmask &&
            DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll fmask rmask then
          (if DiskCovering.N27.Lower.NativeKernel.tdCoreGoodBody adj th lmask rmask false then p (2 * k) else true) &&
          (if DiskCovering.N27.Lower.NativeKernel.tdCoreGoodBody adj th lmask rmask true then p (2 * k + 1) else true)
        else true) := by
  induction fuel generalizing x acc with
  | zero => simp [DiskCovering.N27.Lower.NativeKernel.tdCandidatesAux]
  | succ fuel ih =>
      dsimp only [DiskCovering.N27.Lower.NativeKernel.tdCandidatesAux]
      rw [ih (x + 1), List.range_succ_eq_map, List.all_cons, List.all_map]
      simp only [Nat.add_zero, Function.comp_def, Nat.succ_eq_add_one]
      have hadd (a : Nat) : x + 1 + a = x + (a + 1) := by omega
      simp only [hadd]
      split_ifs with hpre h0 h1 <;>
        simp only [Array.all_push, Bool.true_and, Bool.and_true, Bool.and_assoc]

private theorem list_range_512_all_eq_finRange (f : Nat → Bool) :
    (List.range 512).all f = (List.finRange 512).all (fun x => f x.val) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h x _; exact h x.val (List.mem_range.mpr x.isLt)
  · intro h k hk
    have hk' : k < 512 := List.mem_range.mp hk
    exact h ⟨k, hk'⟩ (List.mem_finRange _)

private theorem twoDeepCandidates_all (flags : Finset (Fin 27)) (p : Nat → Bool) :
    (DiskCovering.N27.Lower.NativeKernel.twoDeepCandidates (UInt32.ofNat (flagsMask flags))).all p =
      if skeletonGood flags then
        (List.finRange 512).all (fun x =>
          [false, true].all (fun joined =>
            if coreGood flags (reconstruct (shell flags) (mask x) joined) then
              p (2 * x.val + bit joined)
            else true))
      else true := by
  unfold DiskCovering.N27.Lower.NativeKernel.twoDeepCandidates
  dsimp only
  rw [tdSkeletonGood_eq]
  by_cases hsk : skeletonGood flags
  · simp only [hsk, decide_true, ↓reduceIte, tdCandidatesAux_all, Array.all_empty, Bool.true_and,
      Nat.zero_add, list_range_512_all_eq_finRange]
    congr 1
    funext x
    have hF := tdCoreGoodBody_eq flags x false
    have hT := tdCoreGoodBody_eq flags x true
    dsimp only at hF hT
    simp only [List.all_cons, List.all_nil, Bool.and_true, bit]
    by_cases hpre :
        (decide ((UInt32.ofNat x.val).toNat ≤
            (DiskCovering.N27.Lower.NativeKernel.tdRecoverRight (UInt32.ofNat x.val)
              (DiskCovering.N27.Lower.NativeKernel.tdRWithLeft
                (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))
                (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
                  (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))))
              (DiskCovering.N27.Lower.NativeKernel.tdRWithoutLeft
                (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))
                (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
                  (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))))).toNat) &&
          DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll (UInt32.ofNat (flagsMask flags)) (UInt32.ofNat x.val) &&
          DiskCovering.N27.Lower.NativeKernel.tdNoSplitAll (UInt32.ofNat (flagsMask flags))
            (DiskCovering.N27.Lower.NativeKernel.tdRecoverRight (UInt32.ofNat x.val)
              (DiskCovering.N27.Lower.NativeKernel.tdRWithLeft
                (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))
                (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
                  (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))))
              (DiskCovering.N27.Lower.NativeKernel.tdRWithoutLeft
                (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags)))
                (DiskCovering.N27.Lower.NativeKernel.tdBuildThirds
                  (DiskCovering.N27.Lower.NativeKernel.tdBuildAdj (UInt32.ofNat (flagsMask flags))))))) = true
    · simp only [hpre, ↓reduceIte, Bool.true_and] at hF hT ⊢
      rw [hF, hT]
      by_cases c0 : coreGood flags (reconstruct (shell flags) (mask x) false) <;>
        by_cases c1 : coreGood flags (reconstruct (shell flags) (mask x) true) <;>
        simp [c0, c1]
    · have hpre' : _ = false := Bool.eq_false_iff.mpr hpre
      simp only [hpre', Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hF hT ⊢
      have c0 : ¬coreGood flags (reconstruct (shell flags) (mask x) false) := by
        intro hc; simp [hc] at hF
      have c1 : ¬coreGood flags (reconstruct (shell flags) (mask x) true) := by
        intro hc; simp [hc] at hT
      simp [c0, c1]
  · simp [hsk]

@[no_expose, noinline] def rowCheckWithFast (entries : Fin 9009 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 27)) : Bool :=
  (DiskCovering.N27.Lower.NativeKernel.twoDeepCandidates (UInt32.ofNat (flagsMask flags))).all
    (fun code =>
      if h : code < 1024 then
        DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key index
          ⟨flags, ⟨code / 2, by omega⟩, (code % 2 == 1)⟩
      else false)

@[csimp] theorem rowCheckWith_eq_fast : @rowCheckWith = @rowCheckWithFast := by
  funext entries index flags
  symm
  unfold rowCheckWithFast rowCheckWith
  rw [twoDeepCandidates_all]
  split_ifs with hsk
  · congr 1
    funext x
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have h0 : 2 * x.val + bit false < 1024 := by have := x.isLt; simp [bit]; omega
    have h1 : 2 * x.val + bit true < 1024 := by have := x.isLt; simp [bit]; omega
    have hq0 : (⟨(2 * x.val + bit false) / 2, by omega⟩ : Fin 512) = x := by
      apply Fin.ext; simp [bit]
    have hq1 : (⟨(2 * x.val + bit true) / 2, by omega⟩ : Fin 512) = x := by
      apply Fin.ext; simp [bit]; omega
    have hr0 : ((2 * x.val + bit false) % 2 == 1) = false := by simp [bit]
    have hr1 : ((2 * x.val + bit true) % 2 == 1) = true := by simp [bit]
    rw [dite_eq_left h0, dite_eq_left h1, hq0, hq1, hr0, hr1]
  · rfl

def rowCheck (entries : Fin 9009 → Entry) (flags : Finset (Fin 27)) : Bool :=
  rowCheckWith entries (familyIndex entries) flags
/-- The original shell at a bounded index, with a membership index shared by
all rows in the evaluated block. -/
def rowAt (entries : Fin 9009 → Entry) (index : Array {e // e ∈ family entries})
    (i : Fin shells.length) : Bool :=
  rowCheckWith entries index shells[i.val]

def blockCheck (entries : Fin 9009 → Entry) (block : Fin 67) : Bool :=
  let index := familyIndex entries
  DiskCovering.Exact.Certificate.FiniteRangeCheck.check (rowAt entries index) (block.val * 64) 64

theorem row_checked (entries : Fin 9009 → Entry)
    (checks : ∀ block,blockCheck entries block=true)
    (flags : Finset (Fin 27)) (hflags : flags∈shells) : rowCheck entries flags=true := by
  obtain ⟨i,hi⟩ := (List.exists_mem_iff_get (p:=fun S => S=flags)).mp ⟨flags,hflags,rfl⟩
  have hcover : shells.length ≤ 67 * 64 := by rw [shells_length]; decide
  have h := DiskCovering.Exact.Certificate.FiniteRangeCheck.all_of_blocks (rowAt entries (familyIndex entries)) 64 67
    (by decide) hcover checks i
  simpa only [rowAt, rowCheck, ← List.get_eq_getElem, hi] using h

theorem noSplitAt_of_unsplit {d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9} {x : Fin 9 → Bool}
    (hu : Unsplit d.shell x) (a b : Fin 9) (hab : d.shell a b=true) : NoSplitAt (a,b) x := by
  rintro ⟨⟨c,hac,hcb,hc⟩,⟨v,hv,hx⟩⟩
  apply hu a b c v ?_ hab ⟨hc,hx⟩
  rcases hv with hva|hbv
  · exact Or.inr (Or.inr (Or.inr ⟨hva,hac,hcb⟩))
  · exact Or.inl ⟨hac,hcb,hbv⟩

def graphFlags (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9) : Finset (Fin 27) :=
  Finset.univ.filter (fun i => d.shell (chord i).1 (chord i).2=true)
theorem mem_graphFlags (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9) (i : Fin 27) :
    i∈graphFlags d ↔ d.shell (chord i).1 (chord i).2=true := by
  simp only [graphFlags,Finset.mem_filter,Finset.mem_univ,true_and]

theorem graphFlags_mem_shells (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9) (hd : Structural d) :
    graphFlags d∈shells := by
  apply DiskCovering.N27.Lower.Exact.CompatibleSubsets.complete compatible (List.finRange 27) (graphFlags d)
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_finRange i)
  · intro i hi j hj hij
    apply decide_eq_true
    intro hc
    have h := hd.2.1 _ _ _ _ hc ((mem_graphFlags d i).mp hi)
    have hj' := (mem_graphFlags d j).mp hj
    rw [h] at hj'
    contradiction

theorem shell_graphFlags (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9) (hd : IncidenceValid d) :
    shell (graphFlags d)=d.shell := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with hr|hc
    · exact hd.2.2.1 a b hr
    · obtain ⟨i,hi,hpair⟩ := of_decide_eq_true hc
      have hi' := (mem_graphFlags d i).mp hi
      rcases hpair with hpair|hpair
      · simpa only [hpair] using hi'
      · rw [hd.2.1 a b]
        simpa only [hpair] using hi'
  · intro hab
    by_cases hr : rim a b=true
    · simp only [shell,hr,Bool.true_or]
    · have hr' : rim a b=false := by cases he : rim a b <;> simp_all
      have hne : a≠b := by intro h;subst b;rw [hd.1] at hab;contradiction
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · obtain ⟨i,hi⟩ := chord_complete a b hlt hr'
        apply Bool.or_eq_true_iff.mpr
        right
        apply decide_eq_true
        refine ⟨i,?_,Or.inl hi⟩
        apply (mem_graphFlags d i).mpr
        simpa only [hi] using hab
      · have hrev : rim b a=false := by simpa only [rim,or_comm] using hr'
        obtain ⟨i,hi⟩ := chord_complete b a hlt hrev
        apply Bool.or_eq_true_iff.mpr
        right
        apply decide_eq_true
        refine ⟨i,?_,Or.inr hi⟩
        apply (mem_graphFlags d i).mpr
        simpa only [hi,hd.2.1 b a] using hab

theorem complete (entries : Fin 9009 → Entry) (checks : ∀ block,blockCheck entries block=true)
    (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9) (hs : Structural d)
    (ho : maskValue d.left≤maskValue d.right) : ∃ i,(entries i).graph=d := by
  let f := graphFlags d
  let x : Fin 512 := encodeMask (by decide : 9≤12) d.left
  have hsk : skeletonGood f := by
    intro a b hab
    rw [shell_graphFlags d hs.1] at hab ⊢
    have h := hs.1.2.2.2.1 a b hab
    unfold shellCount at h
    omega
  have hc : coreGood f d := by
    refine ⟨hs.1,?_,hs.2.2.2.2.1,hs.2.2.2.2.2,ho⟩
    intro i hi
    have hi' := (mem_graphFlags d i).mp hi
    exact ⟨noSplitAt_of_unsplit hs.2.2.1 _ _ hi',noSplitAt_of_unsplit hs.2.2.2.1 _ _ hi'⟩
  have hd : reconstruct (shell f) (mask x) d.joined=d := by
    rw [shell_graphFlags d hs.1,show mask x=d.left from mask_encode (by decide) d.left]
    exact reconstruct_exact hs.1
  have hrow := row_checked entries checks f (graphFlags_mem_shells d hs)
  change (if skeletonGood f then (List.finRange 512).all (fun x =>
    [false, true].all (fun joined =>
      if coreGood f (reconstruct (shell f) (mask x) joined) then
        DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key (familyIndex entries) ⟨f, x, joined⟩
      else true)) else true) = true at hrow
  rw [ite_eq_left hsk] at hrow
  have hx := List.all_eq_true.mp hrow x (List.mem_finRange x)
  have hj : d.joined∈([false,true] : List Bool) := by cases d.joined <;> simp
  have h := List.all_eq_true.mp hx d.joined hj
  have hcore : coreGood f (reconstruct (shell f) (mask x) d.joined) := by simpa only [hd] using hc
  rw [ite_eq_left hcore] at h
  have hmem := DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains_mem Entry.key (familyIndex entries)
    (⟨f,x,d.joined⟩ : Entry) h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hmem
  refine ⟨i,?_⟩
  rw [he]
  exact hd

end DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue
