module

public import DiskCovering.N26.Lower.B16.Ring.Model
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Interval.RationalTrig50
public import DiskCovering.N26.Lower.NativeKernel
meta import DiskCovering.N26.Lower.B16.Ring.Model
meta import DiskCovering.Exact.Root.IntegerDifferenceClosure
meta import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N26.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Metric
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open Uniform.Residual.B16Uniform DiskCovering.N26.Lower.Candidate Candidate.Response DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped BigOperators

abbrev Faces := List (Finset Center)
def D0 : Nat := 100000000000
def fee (i : Fin 4) : Nat := ![7541080462,15552982277,24864945686,38806144099] i

def ends (i : Anchor) : Finset Center := {modCenter i.val,modCenter (finRotate 16 i).val}

def groups (fs : Faces) := fs ++ List.ofFn ends

def ball (fs : Faces) (i : Anchor) : Nat → Finset Center
  | 0 => ends i
  | n+1 => let last := ball fs i n
           last ∪ ((groups fs).filter (fun e => decide ((last∩e).Nonempty))).foldl (·∪·) ∅

def path (fs : Faces) (n : Nat) (i j : Anchor) : Bool :=
  decide ((ball fs i n ∩ ends j).Nonempty)

def cutFrom (near : Anchor → Fin 4 → Finset Center) (i j : Anchor) : Nat :=
  let k := (relative i j).val
  let raw := min D0 (k*fee 0)
  if k≤8 then ((List.finRange 4).filter fun n =>
    decide ((near i n ∩ ends j).Nonempty)).foldl (fun a n => min a (fee n)) raw else raw

def cut (fs : Faces) (i j : Anchor) : Nat :=
  let k := (relative i j).val
  let raw := min D0 (k*fee 0)
  if k≤8 then ((List.finRange 4).filter fun n => path fs n.val i j).foldl (fun a n => min a (fee n)) raw else raw

def initial (fs : Faces) := matrixOfFn (B:=16) fun i j => (cut fs i j:ℤ)-(if j < i then D0 else 0)

/-- Compute each anchor's four neighborhoods once for the matrix. -/
def initialCached (fs : Faces) :=
  let balls := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun (i : Anchor) (n : Fin 4) => ball fs i n.val)
  matrixOfFn (B:=16) fun i j => (cutFrom balls.get i j:ℤ)-(if j < i then D0 else 0)

theorem initial_eq_cached : initial = initialCached := by
  funext fs
  simp only [initial, initialCached, DiskCovering.Exact.Certificate.FiniteTable.materialize_get, cut, cutFrom, path]

def closed (fs : Faces) := closeFrom 16 D0 (initial fs)
def cost (fs : Faces) (i j : Anchor) := matrixGet D0 (closed fs) i j
def consistent (fs : Faces) := (List.finRange 16).all fun i => decide (0≤cost fs i i)

def consistentCached (fs : Faces) : Bool :=
  let mat := closed fs
  (List.finRange 16).all fun i => decide (0≤matrixGet D0 mat i i)

theorem consistent_eq_cached : consistent = consistentCached := rfl

private local instance : Std.Associative (α := UInt32) (· ||| ·) :=
  ⟨fun _ _ _ => UInt32.eq_of_toBitVec_eq (BitVec.or_assoc _ _ _)⟩

private local instance : Std.Commutative (α := UInt32) (· ||| ·) :=
  ⟨fun _ _ => UInt32.eq_of_toBitVec_eq (BitVec.or_comm _ _)⟩

def encodeU32 (s : Finset Center) : UInt32 :=
  s.fold (· ||| ·) 0 (fun c : Center => (1 : UInt32) <<< c.val.toUInt32)

def initialNative (fs : Faces) : Array (Array Int) :=
  DiskCovering.N26.Lower.NativeKernel.metricInitial (fs.map encodeU32).toArray

def closedNative (fs : Faces) : Array (Array Int) :=
  DiskCovering.N26.Lower.NativeKernel.metricClosed (fs.map encodeU32).toArray

def consistentNative (fs : Faces) : Bool :=
  DiskCovering.N26.Lower.NativeKernel.metricConsistent (fs.map encodeU32).toArray

private def maskOk (m : UInt32) : Prop := m.toNat < 2 ^ 26

private def bitSet (m : UInt32) : Finset Center :=
  Finset.univ.filter fun c : Center => m.toNat.testBit c.val = true

private theorem nat_lor_lt_two_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a ||| b) < 2 ^ k := by
  by_contra hge
  have hge' : 2 ^ k ≤ a ||| b := Nat.le_of_not_lt hge
  have hbit : ∃ j ≥ k, (a ||| b).testBit j = true := by
    by_contra hall
    push Not at hall
    have hlt : (a ||| b) % 2 ^ k = a ||| b := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < k
      · simp [hj]
      · simp [hj, Bool.eq_false_iff.mpr (hall j (by omega))]
    have : (a ||| b) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    omega
  obtain ⟨j, hjk, hj⟩ := hbit
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  have h2 : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjk
  rcases hj with hja | hjb
  · have := Nat.ge_two_pow_of_testBit hja; omega
  · have := Nat.ge_two_pow_of_testBit hjb; omega

private theorem maskOk_or {a b : UInt32} (ha : maskOk a) (hb : maskOk b) : maskOk (a ||| b) := by
  change (a ||| b).toNat < 2 ^ 26
  rw [UInt32.toNat_or]
  exact nat_lor_lt_two_pow ha hb

private theorem bitSet_or (a b : UInt32) : bitSet (a ||| b) = bitSet a ∪ bitSet b := by
  ext c
  simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    UInt32.toNat_or, Nat.testBit_or, Bool.or_eq_true]

private theorem u32_and_bne_zero_eq {a b : UInt32} (ha : maskOk a) :
    ((a &&& b) != 0) = decide ((bitSet a ∩ bitSet b).Nonempty) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro hne
    have hnat : (a &&& b).toNat ≠ 0 := fun h0 =>
      hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0)))
    have hex : ∃ k, (a &&& b).toNat.testBit k = true := by
      by_contra hall
      push Not at hall
      apply hnat
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr (hall k)
    obtain ⟨k, hk⟩ := hex
    have hlt : (a &&& b).toNat < 2 ^ 26 := by
      rw [UInt32.toNat_and]
      exact lt_of_le_of_lt Nat.and_le_left ha
    have hk26 : k < 26 := by
      by_contra hge
      have hle : 2 ^ 26 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hge2 : 2 ^ k ≤ (a &&& b).toNat := Nat.ge_two_pow_of_testBit hk
      omega
    rw [UInt32.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hk
    exact ⟨⟨k, hk26⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩⟩⟩
  · rintro ⟨c, hc⟩ h0
    obtain ⟨hca, hcb⟩ := Finset.mem_inter.mp hc
    have h1 : a.toNat.testBit c.val = true := (Finset.mem_filter.mp hca).2
    have h2 : b.toNat.testBit c.val = true := (Finset.mem_filter.mp hcb).2
    have ht : (a &&& b).toNat.testBit c.val = true := by
      rw [UInt32.toNat_and, Nat.testBit_and, h1, h2]; rfl
    rw [h0] at ht
    simp at ht

private theorem u32_shl_toNat (a : Nat) (ha : a < 26) :
    ((1 : UInt32) <<< a.toUInt32).toNat = 2 ^ a := by
  have ha32 : a < 32 := by omega
  have hamod : a.toUInt32.toNat % 32 = a := by
    have hasize : a < UInt32.size := lt_trans ha32 (by decide)
    rw [UInt32.toNat_ofNat_of_lt' hasize, Nat.mod_eq_of_lt ha32]
  have hpow : 2 ^ a < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) ha32
  rw [UInt32.toNat_shiftLeft, hamod]
  change (1 <<< a) % 2 ^ 32 = 2 ^ a
  rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]

private theorem bitSingle_spec (c : Center) :
    maskOk ((1 : UInt32) <<< c.val.toUInt32) ∧ bitSet ((1 : UInt32) <<< c.val.toUInt32) = {c} := by
  have hto : ((1 : UInt32) <<< c.val.toUInt32).toNat = 2 ^ c.val := u32_shl_toNat c.val c.isLt
  refine ⟨?_, ?_⟩
  · change ((1 : UInt32) <<< c.val.toUInt32).toNat < 2 ^ 26
    rw [hto]
    exact Nat.pow_lt_pow_right (by decide) c.isLt
  · ext x
    simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hto, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h.symm, fun h => by subst h; rfl⟩

private theorem encodeU32_spec (s : Finset Center) :
    maskOk (encodeU32 s) ∧ bitSet (encodeU32 s) = s := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp only [maskOk, encodeU32, Finset.fold_empty]
      decide
    · ext c
      simp [encodeU32, bitSet]
  | insert a s ha ih =>
    have hs := bitSingle_spec a
    have hfold : encodeU32 (insert a s) = ((1 : UInt32) <<< a.val.toUInt32) ||| encodeU32 s :=
      Finset.fold_insert ha
    rw [hfold]
    refine ⟨maskOk_or hs.1 ih.1, ?_⟩
    rw [bitSet_or, hs.2, ih.2, Finset.singleton_union]

private theorem endMask_spec (i : Anchor) :
    maskOk (DiskCovering.N26.Lower.NativeKernel.endMask i.val) ∧ bitSet (DiskCovering.N26.Lower.NativeKernel.endMask i.val) = ends i := by
  let c1 : Center := ⟨i.val, by have := i.isLt; omega⟩
  let c2 : Center := ⟨(i.val + 1) % 16, by omega⟩
  have h1 := bitSingle_spec c1
  have h2 := bitSingle_spec c2
  have hc1 : c1 = modCenter i.val := by
    apply Fin.ext
    change i.val = i.val % 26
    have := i.isLt; omega
  have hrot : (finRotate 16 i).val = (i.val + 1) % 16 := by
    fin_cases i <;> decide
  have hc2 : c2 = modCenter (finRotate 16 i).val := by
    apply Fin.ext
    change (i.val + 1) % 16 = (finRotate 16 i).val % 26
    rw [hrot]
    have : (i.val + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
    omega
  unfold DiskCovering.N26.Lower.NativeKernel.endMask ends
  refine ⟨maskOk_or h1.1 h2.1, ?_⟩
  rw [bitSet_or, h1.2, h2.2, hc1, hc2, Finset.singleton_union]

private theorem ballStep_foldl_spec (ms : List UInt32) (gs : Faces)
    (hrel : List.Forall₂ (fun m g => maskOk m ∧ bitSet m = g) ms gs)
    (last acc : UInt32) (hlast : maskOk last) (hacc : maskOk acc) :
    let res := ms.foldl (fun a g => if (last &&& g) != 0 then a ||| g else a) acc
    maskOk res ∧ bitSet res =
      (gs.filter (fun e => decide ((bitSet last ∩ e).Nonempty))).foldl (· ∪ ·) (bitSet acc) := by
  induction hrel generalizing acc with
  | nil => exact ⟨hacc, rfl⟩
  | @cons m g ms' gs' hm _ ih =>
    have hmeet : ((last &&& m) != 0) = decide ((bitSet last ∩ g).Nonempty) := by
      rw [u32_and_bne_zero_eq hlast, hm.2]
    dsimp only
    simp only [List.foldl_cons, List.filter_cons, hmeet]
    split
    · have hnext := ih (acc ||| m) (maskOk_or hacc hm.1)
      simpa only [bitSet_or, hm.2, List.foldl_cons] using hnext
    · exact ih acc hacc

private theorem foldl_union_eq (gs : Faces) (t : Finset Center) :
    gs.foldl (· ∪ ·) t = t ∪ gs.foldl (· ∪ ·) ∅ := by
  induction gs generalizing t with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih (t ∪ g), Finset.empty_union, ih g, Finset.union_assoc]

private theorem forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

private theorem ballStep_spec (fs : Faces) (last : UInt32) (hlast : maskOk last) :
    maskOk (DiskCovering.N26.Lower.NativeKernel.ballStep ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) last) ∧
    bitSet (DiskCovering.N26.Lower.NativeKernel.ballStep ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) last) =
      bitSet last ∪ ((groups fs).filter (fun e => decide ((bitSet last ∩ e).Nonempty))).foldl (· ∪ ·) ∅ := by
  have hrel1 : List.Forall₂ (fun m g => maskOk m ∧ bitSet m = g) (fs.map encodeU32) fs := by
    induction fs with
    | nil => exact .nil
    | cons f rest ih => exact .cons (encodeU32_spec f) ih
  have hrel2 : List.Forall₂ (fun m g => maskOk m ∧ bitSet m = g)
      DiskCovering.N26.Lower.NativeKernel.endMasks16.toList (List.ofFn ends) := by
    rw [DiskCovering.N26.Lower.NativeKernel.endMasks16, Array.toList_ofFn, List.ofFn_eq_map, List.ofFn_eq_map]
    have hloop : ∀ xs : List Anchor, List.Forall₂ (fun m g => maskOk m ∧ bitSet m = g)
        (xs.map fun i => DiskCovering.N26.Lower.NativeKernel.endMask i.val) (xs.map ends) := by
      intro xs
      induction xs with
      | nil => exact .nil
      | cons x rest ih => exact .cons (endMask_spec x) ih
    exact hloop (List.finRange 16)
  have hrel : List.Forall₂ (fun m g => maskOk m ∧ bitSet m = g)
      ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16).toList (groups fs) := by
    rw [Array.toList_append, List.toList_toArray]
    exact forall₂_append hrel1 hrel2
  unfold DiskCovering.N26.Lower.NativeKernel.ballStep
  rw [← Array.foldl_toList]
  have h := ballStep_foldl_spec _ _ hrel last last hlast hlast
  exact ⟨h.1, h.2.trans (foldl_union_eq _ _)⟩

private theorem ballsForAnchor_spec (fs : Faces) (i : Anchor) :
    let b := DiskCovering.N26.Lower.NativeKernel.ballsForAnchor ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) i.val
    (maskOk b.1 ∧ bitSet b.1 = ball fs i 0) ∧
    (maskOk b.2.1 ∧ bitSet b.2.1 = ball fs i 1) ∧
    (maskOk b.2.2.1 ∧ bitSet b.2.2.1 = ball fs i 2) ∧
    (maskOk b.2.2.2 ∧ bitSet b.2.2.2 = ball fs i 3) := by
  have hstep : ∀ last, maskOk last →
      maskOk (DiskCovering.N26.Lower.NativeKernel.ballStep ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) last) ∧
      bitSet (DiskCovering.N26.Lower.NativeKernel.ballStep ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) last) =
        bitSet last ∪ ((groups fs).filter (fun e => decide ((bitSet last ∩ e).Nonempty))).foldl (· ∪ ·) ∅ :=
    fun last hl => ballStep_spec fs last hl
  generalize ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) = gs at hstep ⊢
  unfold DiskCovering.N26.Lower.NativeKernel.ballsForAnchor
  dsimp only
  have h0 : maskOk (DiskCovering.N26.Lower.NativeKernel.endMask i.val) ∧
      bitSet (DiskCovering.N26.Lower.NativeKernel.endMask i.val) = ball fs i 0 := endMask_spec i
  have h1raw := hstep _ h0.1
  have h1 : maskOk (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.endMask i.val)) ∧
      bitSet (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.endMask i.val)) = ball fs i 1 :=
    ⟨h1raw.1, by rw [h1raw.2, h0.2]; rfl⟩
  have h2raw := hstep _ h1.1
  have h2 : maskOk (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.endMask i.val))) ∧
      bitSet (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.endMask i.val))) = ball fs i 2 :=
    ⟨h2raw.1, by rw [h2raw.2, h1.2]; rfl⟩
  have h3raw := hstep _ h2.1
  have h3 : maskOk (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.endMask i.val)))) ∧
      bitSet (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.endMask i.val)))) = ball fs i 3 :=
    ⟨h3raw.1, by rw [h3raw.2, h2.2]; rfl⟩
  exact ⟨h0, h1, h2, h3⟩

private theorem cut_fold_eq (raw : Nat) (p0 p1 p2 p3 : Bool) :
    (let a0 := if p0 then min raw (DiskCovering.N26.Lower.NativeKernel.metricFee 0) else raw
     let a1 := if p1 then min a0 (DiskCovering.N26.Lower.NativeKernel.metricFee 1) else a0
     let a2 := if p2 then min a1 (DiskCovering.N26.Lower.NativeKernel.metricFee 2) else a1
     if p3 then min a2 (DiskCovering.N26.Lower.NativeKernel.metricFee 3) else a2) =
    ((List.finRange 4).filter fun n =>
      match n.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3).foldl (fun a n => min a (fee n)) raw := by
  have hr4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [hr4]
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl

private theorem cutFromBalls_eq_cut (fs : Faces) (i j : Anchor) :
    DiskCovering.N26.Lower.NativeKernel.cutFromBalls
      (DiskCovering.N26.Lower.NativeKernel.ballsForAnchor ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) i.val) i.val j.val =
      cut fs i j := by
  have hb := ballsForAnchor_spec fs i
  have hej := endMask_spec j
  have hp0 : ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) i.val).1 &&&
      DiskCovering.N26.Lower.NativeKernel.endMask j.val != 0) = path fs 0 i j := by
    rw [u32_and_bne_zero_eq hb.1.1, hb.1.2, hej.2]; rfl
  have hp1 : ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) i.val).2.1 &&&
      DiskCovering.N26.Lower.NativeKernel.endMask j.val != 0) = path fs 1 i j := by
    rw [u32_and_bne_zero_eq hb.2.1.1, hb.2.1.2, hej.2]; rfl
  have hp2 : ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) i.val).2.2.1 &&&
      DiskCovering.N26.Lower.NativeKernel.endMask j.val != 0) = path fs 2 i j := by
    rw [u32_and_bne_zero_eq hb.2.2.1.1, hb.2.2.1.2, hej.2]; rfl
  have hp3 : ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) i.val).2.2.2 &&&
      DiskCovering.N26.Lower.NativeKernel.endMask j.val != 0) = path fs 3 i j := by
    rw [u32_and_bne_zero_eq hb.2.2.2.1, hb.2.2.2.2, hej.2]; rfl
  have hfee0 : fee 0 = DiskCovering.N26.Lower.NativeKernel.metricFee 0 := rfl
  have hpred : (fun n : Fin 4 => match n.val with
      | 0 => path fs 0 i j | 1 => path fs 1 i j | 2 => path fs 2 i j | _ => path fs 3 i j) =
      (fun n : Fin 4 => path fs n.val i j) := by
    funext n
    fin_cases n <;> rfl
  unfold DiskCovering.N26.Lower.NativeKernel.cutFromBalls cut
  simp only [relative, DiskCovering.N26.Lower.NativeKernel.metricD0, D0, hfee0, hp0, hp1, hp2, hp3]
  by_cases hle : (j.val + 16 - i.val) % 16 ≤ 8
  · simp only [hle, ↓reduceIte]
    rw [cut_fold_eq, hpred]
  · simp only [hle, ↓reduceIte]

private theorem initialNative_eq (fs : Faces) : initialNative fs = initial fs := by
  unfold initialNative DiskCovering.N26.Lower.NativeKernel.metricInitial initial matrixOfFn
  dsimp only
  apply congrArg (@Array.ofFn _ 16)
  funext i
  have hi : i.val < (Array.ofFn (n := 16) fun a =>
      DiskCovering.N26.Lower.NativeKernel.ballsForAnchor ((fs.map encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16) a.val).size := by
    simp [i.isLt]
  rw [getElem!_pos _ i.val hi, Array.getElem_ofFn]
  apply congrArg (@Array.ofFn _ 16)
  funext j
  rw [cutFromBalls_eq_cut]
  by_cases hji : j < i
  · have hji' : j.val < i.val := hji
    simp only [hji, hji', ↓reduceIte, DiskCovering.N26.Lower.NativeKernel.metricD0Int, D0]
    rfl
  · have hji' : ¬ j.val < i.val := hji
    simp only [hji, hji', ↓reduceIte]
    rfl

private theorem relax16_eq_relax (fallback : Int) (M : Array (Array Int)) (k : Anchor) :
    DiskCovering.N26.Lower.NativeKernel.relax16 fallback M k.val = relax fallback M k := by
  unfold DiskCovering.N26.Lower.NativeKernel.relax16 relax matrixOfFn matrixGet
  apply congrArg (@Array.ofFn _ 16)
  funext i
  dsimp only
  apply congrArg (@Array.ofFn _ 16)
  funext j
  simp only [Array.getD_eq_getD_getElem?]

private theorem finRange16_drop_cons (r : Nat) (hr : r + 1 ≤ 16) :
    (List.finRange 16).drop (16 - (r + 1)) =
      ⟨16 - (r + 1), by omega⟩ :: (List.finRange 16).drop (16 - r) := by
  have hlt : 16 - (r + 1) < (List.finRange 16).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
  congr 1
  congr 1
  omega

private theorem closeFrom16Aux_eq (fallback : Int) (r : Nat) (hr : r ≤ 16) (M : Array (Array Int)) :
    DiskCovering.N26.Lower.NativeKernel.closeFrom16Aux fallback r M =
      ((List.finRange 16).drop (16 - r)).foldl (relax fallback) M := by
  induction r generalizing M with
  | zero =>
    have hnil : (List.finRange 16).drop 16 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.closeFrom16Aux, Nat.sub_zero, hnil, List.foldl_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.closeFrom16Aux, finRange16_drop_cons r hr, List.foldl_cons,
      ← relax16_eq_relax fallback M ⟨16 - (r + 1), by omega⟩]
    exact ih (by omega) _

private theorem closedNative_eq (fs : Faces) : closedNative fs = closed fs := by
  unfold closedNative DiskCovering.N26.Lower.NativeKernel.metricClosed DiskCovering.N26.Lower.NativeKernel.metricCloseFrom16 closed closeFrom
  rw [closeFrom16Aux_eq DiskCovering.N26.Lower.NativeKernel.metricD0Int 16 (le_refl 16)]
  simp only [Nat.sub_self, List.drop_zero]
  change (List.finRange 16).foldl (relax D0) (initialNative fs) = _
  rw [initialNative_eq]

private theorem checkDiag16Aux_eq (M : Array (Array Int)) (r : Nat) (hr : r ≤ 16) :
    DiskCovering.N26.Lower.NativeKernel.checkDiag16Aux M r =
      ((List.finRange 16).drop (16 - r)).all fun i => decide (0 ≤ matrixGet D0 M i i) := by
  induction r with
  | zero =>
    have hnil : (List.finRange 16).drop 16 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.checkDiag16Aux, Nat.sub_zero, hnil, List.all_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.checkDiag16Aux, finRange16_drop_cons r hr, List.all_cons, ih (by omega)]
    apply congrArg (· && _)
    simp only [DiskCovering.N26.Lower.NativeKernel.matGet16, DiskCovering.N26.Lower.NativeKernel.metricD0Int, matrixGet, D0,
      Array.getD_eq_getD_getElem?]
    rfl

private theorem consistentNative_eq (fs : Faces) : consistentNative fs = consistent fs := by
  unfold consistentNative DiskCovering.N26.Lower.NativeKernel.metricConsistent consistent cost
  rw [checkDiag16Aux_eq _ 16 (le_refl 16)]
  simp only [Nat.sub_self, List.drop_zero]
  change (List.finRange 16).all (fun i => decide (0 ≤ matrixGet D0 (closedNative fs) i i)) = _
  rw [closedNative_eq]

@[csimp] theorem initial_eq_native : initial = initialNative :=
  funext fun fs => (initialNative_eq fs).symm

@[csimp] theorem closed_eq_native : closed = closedNative :=
  funext fun fs => (closedNative_eq fs).symm

@[csimp] theorem consistent_eq_native : consistent = consistentNative :=
  funext fun fs => (consistentNative_eq fs).symm

def amount (i : Fin 4) : ℚ := (fee i:ℚ)/D0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem trig : ∀i : Fin 4,
    (0≤amount i ∧ amount i<1/2 ∧ 8*Candidate.Response.cap<1-amount i) ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (amount i) ⟨(i.val+1:ℚ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,1⟩=true := by native_decide

theorem base : ∀k : Anchor,
    (arc k).2 ≤ ((min D0 (k.val*fee 0):Nat):ℚ)/D0 ∧ (arc k).1≥0 ∧ (arc k).2≤1 ∧
    (k.val≤8 → (arc k).2≤8*Candidate.Response.cap) := by native_decide

private theorem union_rows (t : Faces) (init : Finset Center) (v : Center) :
    v∈t.foldl (·∪·) init ↔ v∈init ∨ ∃ s∈t,v∈s := by
  induction t generalizing init with
  | nil => simp
  | cons s ss ih => simp [List.foldl,ih,or_assoc]

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces} (T : RealizationOf D fs)
open scoped Classical

private theorem near (i : Anchor) {v : Center} (hv : v∈ends i) :
    length (vsub (q T i) (D.center (T.label v)))≤D.rho := by
  have pair := D.boundary.switch_cells (T.arc i)
  rcases Finset.mem_insert.mp hv with rfl|h
  · rw [T.outer]
    exact length_le_of_sq_le D.radius_nonneg (cell_distance_le D.covering pair.1)
  · rw [Finset.mem_singleton.mp h,T.outer,T.forward]
    exact length_le_of_sq_le D.radius_nonneg (cell_distance_le D.covering pair.2)

theorem same_group {g : Finset Center} (hg : g∈groups fs) {u v : Center} (hu : u∈g) (hv : v∈g) :
    length (vsub (D.center (T.label u)) (D.center (T.label v)))≤2*D.rho := by
  rcases List.mem_append.mp hg with h|h
  · obtain ⟨t,inc⟩ := T.faces g h
    exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
      (D.witness_rods t (inc u hu)) (D.witness_rods t (inc v hv))
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    have a := near T i hu
    have b := near T i hv
    rw [length_vsub_swap] at a
    linarith only [a,b,length_vsub_triangle (D.center (T.label u)) (q T i) (D.center (T.label v))]

theorem ball_bound (a : Anchor) (n : Nat) {v : Center} (h : v∈ball fs a n) :
    length (vsub (q T a) (D.center (T.label v)))≤(2*(n:ℝ)+1)*D.rho := by
  induction n generalizing v with
  | zero => simpa using near T a h
  | succ n ih =>
    rcases Finset.mem_union.mp h with hv|hv
    · have e := ih hv
      push_cast
      linarith only [D.radius_nonneg,e]
    · obtain ⟨g,mem,vg⟩ := ((union_rows _ _ _).mp hv).resolve_left (Finset.notMem_empty _)
      obtain ⟨inFaces,has⟩ := List.mem_filter.mp mem
      obtain ⟨u,hu⟩ := of_decide_eq_true has
      obtain ⟨ub,ug⟩ := Finset.mem_inter.mp hu
      have a₁ := ih ub
      have b₁ := same_group T inFaces ug vg
      push_cast
      linarith only [a₁,b₁,length_vsub_triangle (q T a) (D.center (T.label u)) (D.center (T.label v))]

private theorem distance (a b : Anchor) (n : Fin 4) (cap : R≤workingUpper) (h : path fs n.val a b=true) :
    length (vsub (q T a) (q T b))≤(2*(n.val:ℝ)+2)*workingUpper := by
  obtain ⟨v,hv⟩ := of_decide_eq_true h
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
  have a₁ := ball_bound T a n.val ha
  have b₁ := near T b hb
  rw [length_vsub_swap] at b₁
  have bound := mul_le_mul_of_nonneg_left (D.rho_lt.le.trans cap)
    (by positivity : 0≤2*(n.val:ℝ)+2)
  linarith only [a₁,b₁,length_vsub_triangle (q T a) (D.center (T.label v)) (q T b),bound]

theorem angle_of_chord (n : Fin 4) (a b : Anchor) (short : (relative a b).val≤8)
    {θ : Anchor → ℝ} (ord : PhysicalGaps θ)
    (bound : length (vsub (unitAt (θ a)) (unitAt (θ b)))≤(2*(n.val:ℝ)+2)*workingUpper) :
    turnBetween θ a b≤(amount n:ℝ) := by
  let t := turnBetween θ a b
  obtain ⟨interval,cosEq,_⟩ := physical_cut ord a b
  have data := trig n
  have br := base (relative a b)
  have t₀ : 0≤t := (by exact_mod_cast br.2.1 : (0:ℝ)≤((arc (relative a b)).1:ℝ)).trans interval.1
  have t₁ : t≤1 := interval.2.trans (by exact_mod_cast br.2.2.1)
  have far : t<1-(amount n:ℝ) := interval.2.trans_lt (lt_of_le_of_lt
    (by exact_mod_cast br.2.2.2 short : ((arc (relative a b)).2:ℝ)≤8*(Candidate.Response.cap:ℝ))
    (by exact_mod_cast data.1.2.2))
  have pos := Real.sin_nonneg_of_mem_Icc (show Real.pi*t∈Set.Icc (0:ℝ) Real.pi from
    ⟨mul_nonneg Real.pi_pos.le t₀,by nlinarith only [mul_le_mul_of_nonneg_left t₁ Real.pi_pos.le]⟩)
  have c := chord_arc (θ a) (θ b) cosEq
  have sq := length_sq (vsub (unitAt (θ a)) (unitAt (θ b)))
  change _=sqDist _ _ at sq
  have eq : 2*Real.sin (Real.pi*t)=length (vsub (unitAt (θ a)) (unitAt (θ b))) := by
    nlinarith only [c,sq,pos,length_nonneg (vsub (unitAt (θ a)) (unitAt (θ b)))]
  have sn := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound data.2).1
  change (((n.val+1:ℚ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℚ):ℝ)≤Real.sin (Real.pi*(amount n:ℝ)) at sn
  norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] at sn bound
  have small : (amount n:ℝ)<1/2 := by
    have c := (Rat.cast_lt (K:=ℝ)).2 data.1.2.1
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using c
  apply arc_le (by exact_mod_cast data.1.1) far.le _ small far
  linarith only [eq,bound,sn]

private theorem angle_path (n : Fin 4) (a b : Anchor) (short : (relative a b).val≤8)
    (h : path fs n.val a b=true) (cap : R≤workingUpper) {θ : Anchor → ℝ} (ord : PhysicalGaps θ)
    (points : ∀j,q T j=unitAt (θ j)) : turnBetween θ a b≤(amount n:ℝ) := by
  apply angle_of_chord n a b short ord
  simpa only [←points a,←points b] using distance T a b n cap h

private theorem fold_bound (t : ℝ) (ns : List (Fin 4)) (b : Nat) (hb : t≤b)
    (all : ∀v∈ns,t≤fee v) : t≤(ns.foldl (fun init v => min init (fee v)) b:Nat) := by
  induction ns generalizing b with
  | nil => exact hb
  | cons v ns ih =>
    apply ih (min b (fee v))
    · rw [Nat.cast_min]; exact le_min hb (all v (.head _))
    · exact fun j hj => all j (.tail _ hj)

/-- All entries constrain the same ordered vector of physical switch angles. -/
theorem valid (cap : R≤workingUpper) {θ : Anchor → ℝ} (ord : PhysicalGaps θ)
    (points : ∀j,q T j=unitAt (θ j)) (i j : Anchor) :
    D0*(θ j/(2*Real.pi)-θ i/(2*Real.pi))≤(cost fs i j:ℝ) := by
  let X := fun k : Nat => (D0:ℝ)*(θ ⟨k%16,by omega⟩/(2*Real.pi))
  have val (a : Anchor) : X a.val=(D0:ℝ)*(θ a/(2*Real.pi)) := by simp [X,Nat.mod_eq_of_lt a.isLt]
  have starting (a b : Anchor) : X b.val-X a.val≤(matrixGet (B:=16) D0 (initial fs) a b:ℝ) := by
    let t := turnBetween θ a b
    have start : ((arc (relative a b)).2:ℝ)≤((min D0 ((relative a b).val*fee 0):Nat):ℝ)/D0 := by
      have c := (Rat.cast_le (K:=ℝ)).2 (base (relative a b)).1
      simpa only [Rat.cast_div,Rat.cast_natCast] using c
    have up := (physical_cut ord a b).1.2.trans start
    have bound : (D0:ℝ)*t≤(min D0 ((relative a b).val*fee 0):Nat) := by
      dsimp [D0] at up ⊢; linarith only [up]
    have per : (D0:ℝ)*t≤cut fs a b := by
      by_cases span : (relative a b).val≤8
      · simp only [cut,ite_eq_left span]
        apply fold_bound _ _ _ bound
        intro h hh
        have angle := angle_path T h a b span (List.mem_filter.mp hh).2 cap ord points
        change t≤(amount h:ℝ) at angle
        norm_num [amount,D0] at angle ⊢
        linarith only [angle]
      · simpa [cut,span] using bound
    rw [initial,matrixOfFn_get,val,val]
    push_cast
    dsimp only [t,turnBetween] at per
    split_ifs at per ⊢ <;> norm_num [D0] at * <;> linarith only [per]
  have H := closeFrom_sound (B:=16) D0 (initial fs) X starting i j
  rw [val,val] at H
  change _≤(cost fs i j:ℝ) at H
  linarith only [H]

include T in
theorem actual_consistent (cap : R≤workingUpper) : consistent fs=true := by
  obtain ⟨θ,ord,pts⟩ := ordered T cap
  apply List.all_eq_true.mpr
  intro i _
  have h := valid T cap ord pts i i
  simp only [sub_self,mul_zero] at h
  exact decide_eq_true (by exact_mod_cast h)

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Metric
