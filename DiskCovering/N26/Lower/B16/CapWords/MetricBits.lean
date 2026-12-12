module

public import DiskCovering.N26.Lower.B16.Ring.Metric
public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N26.Lower.NativeKernel
meta import DiskCovering.N26.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CapWords.Residual.B16Ring.Metric
open Ring.Residual.B16Ring.Metric (D0 Faces ball closed consistent cost cut ends fee groups initial path)
open Ring.Residual.B16Ring (checked)
open DiskCovering.Geometry.Basic (length)
open Uniform.Residual.B16Uniform DiskCovering.N26.Lower.Candidate Candidate.Response Classification.Uniform DiskCovering.Exact.Certificate.FiniteBitset DiskCovering.Exact.Root.IntegerDifferenceClosure

def encode (s : Finset Center) : Nat :=
  foldUnion s (fun i => 2 ^ i.val)

private theorem members_encode (s : Finset Center) : members 26 (encode s) = s := by
  apply Finset.ext
  intro i
  rw [mem_members, encode, mem_foldUnion]
  simp only [DiskCovering.Exact.Certificate.FiniteBitset.mem, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, eq⟩ => (Fin.ext eq) ▸ hj, fun h => ⟨i, h, rfl⟩⟩

theorem encode_injective : Function.Injective encode := by
  intro f g h
  rw [← members_encode f, ← members_encode g, h]

private def meets (a b : Nat) : Bool := (a &&& b) % 2^26 != 0

private theorem meets_eq (a b : Nat) :
    meets a b = decide ((members 26 a ∩ members 26 b).Nonempty) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← members_and]
  simp only [meets, bne_iff_ne]
  constructor
  · intro h
    by_contra hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 26
    · have no : (a &&& b).testBit i ≠ true :=
        fun ht => hn ⟨⟨i, hi⟩, mem_members.mpr ht⟩
      simp [hi, Bool.eq_false_iff.mpr no]
    · simp [hi]
  · rintro ⟨i, hi⟩ he
    have hz := congrArg (fun v : Nat => v.testBit i.val) he
    have ht : (a &&& b).testBit i.val = true := mem_members.mp hi
    change ((a &&& b) % 2^26).testBit i.val = (0:Nat).testBit i.val at hz
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and, ht, Nat.zero_testBit] at hz
    cases hz

private def spread (groups : List Nat) (a : Nat) : Nat :=
  groups.foldl (fun out b => if meets a b then out ||| b else out) a

private theorem spread_eq (xs : List (Finset Center)) (a : Nat) :
    members 26 (spread (xs.map encode) a) =
      members 26 a ∪ (xs.filter (fun e => decide ((members 26 a ∩ e).Nonempty))).foldl (·∪·) ∅ := by
  have eq (out : Nat) :
      (members 26 ((xs.map encode).foldl (fun p q => if meets a q then p ||| q else p) out)) =
        (xs.filter (fun e => decide ((members 26 a ∩ e).Nonempty))).foldl (·∪·) (members 26 out) := by
    induction xs generalizing out with
    | nil => rfl
    | cons s xs ih =>
      have head := (meets_eq a (encode s)).trans (by rw [members_encode])
      simp only [List.map_cons, List.foldl_cons, head, List.filter_cons]
      split
      · rw [ih, members_or, members_encode, List.foldl_cons]
      · exact ih out
  have fold (xs : List (Finset Center)) (t : Finset Center) :
      xs.foldl (·∪·) t = t ∪ xs.foldl (·∪·) ∅ := by
    induction xs generalizing t with
    | nil => simp
    | cons s xs ih =>
      simp only [List.foldl_cons, ih (t ∪ s), Finset.empty_union, ih s, Finset.union_assoc]
  exact (eq a).trans (fold _ _)

private def ballBits (groups : List Nat) (first : Nat) : Nat → Nat
  | 0 => first
  | n+1 => spread groups (ballBits groups first n)

private theorem ballBits_eq (fs : Faces) (i : Anchor) (n : Nat) :
    members 26 (ballBits ((groups fs).map encode) (encode (ends i)) n) = ball fs i n := by
  induction n with
  | zero => exact members_encode _
  | succ n ih => simp only [ballBits, spread_eq, ih, ball]

private def initialBits (gs : List Nat) :=
  let endpoints := Vector.ofFn (fun i : Anchor => encode (ends i))
  let balls := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun i (n : Fin 4) => ballBits gs (endpoints.get i) n.val)
  matrixOfFn (B:=16) fun i j =>
    let k := (relative i j).val
    let raw := min D0 (k*fee 0)
    let cut := if k≤8 then
      ((List.finRange 4).filter (fun n => meets (balls.get i n) (endpoints.get j))).foldl
        (fun a n => min a (fee n)) raw
      else raw
    (cut : Int) - (if j < i then D0 else 0)

private theorem initialBits_eq (fs : Faces) : initialBits ((groups fs).map encode) = initial fs := by
  simp only [initialBits, initial, DiskCovering.Exact.Certificate.FiniteTable.materialize_get, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
    meets_eq, ballBits_eq, members_encode, cut, path]

private def diag (m : Array (Array Int)) : Bool :=
  (List.finRange 16).all (fun i => decide (0 ≤ matrixGet D0 m i i))

private def relaxRows (M : Array (Array Int)) (k : Anchor) : Array (Array Int) :=
  let rowK := M[k.val]?.getD #[]
  matrixOfFn (B:=16) fun i =>
    let rowI := M[i.val]?.getD #[]
    let ik := rowI[k.val]?.getD D0
    fun j => min (rowI[j.val]?.getD D0) (ik + rowK[j.val]?.getD D0)

private theorem relaxRows_eq (M : Array (Array Int)) (k : Anchor) :
    relaxRows M k = relax D0 M k := rfl

private def closeEarly : List Anchor → Array (Array Int) → Bool
  | [], m => diag m
  | k::ks, m => diag m && closeEarly ks (relaxRows m k)

private theorem relax_le (m : Array (Array Int)) (k i j : Anchor) :
    matrixGet D0 (relax D0 m k) i j ≤ matrixGet D0 m i j := by
  rw [relax, matrixOfFn_get]
  exact min_le_left _ _

private theorem close_le (ks : List Anchor) (m : Array (Array Int)) (i j : Anchor) :
    matrixGet D0 (ks.foldl (relax D0) m) i j ≤ matrixGet D0 m i j := by
  induction ks generalizing m with
  | nil => exact le_rfl
  | cons k ks ih => exact (ih (relax D0 m k)).trans (relax_le m k i j)

private theorem closeEarly_eq (ks : List Anchor) (m : Array (Array Int)) :
    closeEarly ks m = diag (ks.foldl (relax D0) m) := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih =>
    simp only [closeEarly, ih, relaxRows_eq, List.foldl_cons]
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    apply List.all_eq_true.mpr
    intro i hi
    have good := of_decide_eq_true (List.all_eq_true.mp h i hi)
    exact decide_eq_true (good.trans (close_le (k::ks) m i i))

private theorem negativePair (ks : List Anchor) (m : Array (Array Int)) (i j : Anchor)
    (member : j ∈ ks) (bad : matrixGet D0 m i j + matrixGet D0 m j i < 0) :
    matrixGet D0 (ks.foldl (relax D0) m) i i < 0 := by
  induction ks generalizing m with
  | nil => simp at member
  | cons k ks ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · apply (close_le ks (relax D0 m j) i i).trans_lt
      rw [relax, matrixOfFn_get]
      exact (min_le_right _ _).trans_lt bad
    · exact ih (relax D0 m k) rest
        ((add_le_add (relax_le m k i j) (relax_le m k j i)).trans_lt bad)

private def shortNegative (m : Array (Array Int)) : Bool :=
  (List.finRange 16).any (fun i => ([8,7] : List Anchor).any fun shift =>
    let j := i + shift
    decide (matrixGet D0 m i j + matrixGet D0 m j i < 0))

private theorem shortNegative_fails (m : Array (Array Int)) (bad : shortNegative m = true) :
    diag ((List.finRange 16).foldl (relax D0) m) = false := by
  obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp bad
  obtain ⟨shift,_,hit⟩ := List.any_eq_true.mp hit
  have neg := negativePair (List.finRange 16) m i (i+shift)
    (List.mem_finRange _) (of_decide_eq_true hit)
  apply Bool.eq_false_iff.mpr
  intro pos
  exact (not_lt_of_ge (of_decide_eq_true (List.all_eq_true.mp pos i hi))) neg

@[no_expose] def consistentMasks (gs : List Nat) : Bool :=
  let m := initialBits gs
  !shortNegative m && closeEarly (List.finRange 16) m

private theorem retainUnlessFalse (a b : Bool) (h : a = true → b = false) : (!a && b) = b := by
  cases a
  · rfl
  · have hb : b = false := h rfl
    subst b
    rfl

theorem consistentMasks_eq (fs : Faces) :
    consistentMasks ((groups fs).map encode) = consistent fs := by
  have checked (m : Array (Array Int)) :
      (!shortNegative m && closeEarly (List.finRange 16) m) =
        diag ((List.finRange 16).foldl (relax D0) m) :=
    (congrArg (fun b => !shortNegative m && b) (closeEarly_eq (List.finRange 16) m)).trans
      (retainUnlessFalse _ _ (shortNegative_fails m))
  have output : diag ((List.finRange 16).foldl (relax D0) (initial fs)) = consistent fs := by
    simp only [consistent, cost, closed, closeFrom, diag]
    rfl
  unfold consistentMasks
  exact (checked _).trans ((congrArg (fun m => diag ((List.finRange 16).foldl (relax D0) m))
    (initialBits_eq fs)).trans output)

def consistentMasksFast (gs : List Nat) : Bool :=
  DiskCovering.N26.Lower.NativeKernel.metricConsistentGroups (gs.map Nat.toUInt32).toArray

private theorem mask26_testBit (k : Nat) :
    DiskCovering.N26.Lower.NativeKernel.mask26.toNat.testBit k = decide (k < 26) := by
  have hm : DiskCovering.N26.Lower.NativeKernel.mask26.toNat = 2 ^ 26 - 1 := by decide
  rw [hm, Nat.testBit_two_pow_sub_one]

private theorem u32_mask26_toNat (g : Nat) :
    (g.toUInt32 &&& DiskCovering.N26.Lower.NativeKernel.mask26).toNat = g % 2 ^ 26 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [UInt32.toNat_and, Nat.testBit_and, mask26_testBit, Nat.testBit_mod_two_pow,
    UInt32.toNat_ofNat', Nat.testBit_mod_two_pow]
  by_cases hk : k < 26
  · have hk32 : k < 32 := by omega
    simp [hk, hk32]
  · simp [hk]

private theorem u32_mod_and (u v : UInt32) (a b : Nat)
    (hu : u.toNat = a % 2 ^ 26) (hv : v.toNat = b % 2 ^ 26) :
    (u &&& v).toNat = (a &&& b) % 2 ^ 26 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [UInt32.toNat_and, Nat.testBit_and, hu, hv, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_and]
  by_cases hk : k < 26 <;> simp [hk]

private theorem u32_mod_or (u v : UInt32) (a b : Nat)
    (hu : u.toNat = a % 2 ^ 26) (hv : v.toNat = b % 2 ^ 26) :
    (u ||| v).toNat = (a ||| b) % 2 ^ 26 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [UInt32.toNat_or, Nat.testBit_or, hu, hv, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or]
  by_cases hk : k < 26 <;> simp [hk]

private theorem u32_bne_zero_eq_meets (u v : UInt32) (a b : Nat)
    (hu : u.toNat = a % 2 ^ 26) (hv : v.toNat = b % 2 ^ 26) :
    ((u &&& v) != 0) = meets a b := by
  unfold meets
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  have hnat := u32_mod_and u v a b hu hv
  constructor
  · intro hne h0
    apply hne
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (u &&& v).toNat = 0
    rw [hnat, h0]
  · intro hne h0
    apply hne
    rw [← hnat, h0]
    rfl

private theorem endMask_mod_eq (i : Anchor) :
    (DiskCovering.N26.Lower.NativeKernel.endMask i.val).toNat = encode (ends i) % 2 ^ 26 := by
  have hshl : ∀ a : Nat, a < 26 → ((1 : UInt32) <<< a.toUInt32).toNat = 2 ^ a := by
    intro a ha
    have ha32 : a < 32 := by omega
    have hamod : a.toUInt32.toNat % 32 = a := by
      have hasize : a < UInt32.size := lt_trans ha32 (by decide)
      rw [UInt32.toNat_ofNat_of_lt' hasize, Nat.mod_eq_of_lt ha32]
    have hpow : 2 ^ a < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) ha32
    rw [UInt32.toNat_shiftLeft, hamod]
    change (1 <<< a) % 2 ^ 32 = 2 ^ a
    rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]
  have hrot : (finRotate 16 i).val = (i.val + 1) % 16 := by
    fin_cases i <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [DiskCovering.N26.Lower.NativeKernel.endMask, UInt32.toNat_or, Nat.testBit_or,
    hshl i.val (by have := i.isLt; omega),
    hshl ((i.val + 1) % 16) (by have := Nat.mod_lt (i.val + 1) (by decide : 0 < 16); omega),
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
  by_cases hk : k < 26
  · simp only [hk, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have hmem : (encode (ends i)).testBit k = true ↔ (⟨k, hk⟩ : Center) ∈ ends i := by
      have h : (⟨k, hk⟩ : Center) ∈ members 26 (encode (ends i)) ↔
          (encode (ends i)).testBit k = true := mem_members
      rw [members_encode] at h
      exact h.symm
    rw [hmem, ends, Finset.mem_insert, Finset.mem_singleton]
    have hm1 : (modCenter i.val).val = i.val := by
      change i.val % 26 = i.val; have := i.isLt; omega
    have hm2 : (modCenter (finRotate 16 i).val).val = (i.val + 1) % 16 := by
      change (finRotate 16 i).val % 26 = (i.val + 1) % 16
      rw [hrot]
      have := Nat.mod_lt (i.val + 1) (by decide : 0 < 16); omega
    constructor
    · rintro (h | h)
      · left; exact Fin.ext (by change k = (modCenter i.val).val; omega)
      · right; exact Fin.ext (by change k = (modCenter (finRotate 16 i).val).val; omega)
    · rintro (h | h)
      · left; have hv := congrArg Fin.val h; change k = (modCenter i.val).val at hv; omega
      · right; have hv := congrArg Fin.val h; change k = (modCenter (finRotate 16 i).val).val at hv; omega
  · simp only [hk, decide_false, Bool.false_and]
    have h1 : i.val ≠ k := by have := i.isLt; omega
    have h2 : (i.val + 1) % 16 ≠ k := by
      have := Nat.mod_lt (i.val + 1) (by decide : 0 < 16); omega
    simp [h1, h2]

private theorem ballStep_groups_mod (gs : List Nat) (u : UInt32) (a : Nat)
    (hu : u.toNat = a % 2 ^ 26) :
    (DiskCovering.N26.Lower.NativeKernel.ballStep ((gs.map Nat.toUInt32).toArray.map (· &&& DiskCovering.N26.Lower.NativeKernel.mask26)) u).toNat =
      (spread gs a) % 2 ^ 26 := by
  unfold DiskCovering.N26.Lower.NativeKernel.ballStep spread
  rw [← Array.foldl_toList, Array.toList_map, List.toList_toArray, List.map_map]
  have hfold : ∀ (xs : List Nat) (accU : UInt32) (accN : Nat),
      accU.toNat = accN % 2 ^ 26 →
      ((xs.map (fun g => g.toUInt32 &&& DiskCovering.N26.Lower.NativeKernel.mask26)).foldl
        (fun acc g => if (u &&& g) != 0 then acc ||| g else acc) accU).toNat =
      (xs.foldl (fun out b => if meets a b then out ||| b else out) accN) % 2 ^ 26 := by
    intro xs
    induction xs with
    | nil => intro accU accN hacc; exact hacc
    | cons x rest ih =>
      intro accU accN hacc
      simp only [List.map_cons, List.foldl_cons]
      have hm : ((u &&& (x.toUInt32 &&& DiskCovering.N26.Lower.NativeKernel.mask26)) != 0) = meets a x :=
        u32_bne_zero_eq_meets u _ a x hu (u32_mask26_toNat x)
      rw [hm]
      cases meets a x
      · exact ih accU accN hacc
      · exact ih (accU ||| (x.toUInt32 &&& DiskCovering.N26.Lower.NativeKernel.mask26)) (accN ||| x)
          (u32_mod_or accU _ accN x hacc (u32_mask26_toNat x))
  exact hfold gs u a hu

private theorem ballsForAnchor_groups_mod (gs : List Nat) (i : Anchor) :
    let gArr := (gs.map Nat.toUInt32).toArray.map (· &&& DiskCovering.N26.Lower.NativeKernel.mask26)
    let b := DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gArr i.val
    b.1.toNat = ballBits gs (encode (ends i)) 0 % 2 ^ 26 ∧
    b.2.1.toNat = ballBits gs (encode (ends i)) 1 % 2 ^ 26 ∧
    b.2.2.1.toNat = ballBits gs (encode (ends i)) 2 % 2 ^ 26 ∧
    b.2.2.2.toNat = ballBits gs (encode (ends i)) 3 % 2 ^ 26 := by
  have h0 : (DiskCovering.N26.Lower.NativeKernel.endMask i.val).toNat = ballBits gs (encode (ends i)) 0 % 2 ^ 26 :=
    endMask_mod_eq i
  have h1 := ballStep_groups_mod gs _ _ h0
  have h2 := ballStep_groups_mod gs _ _ h1
  have h3 := ballStep_groups_mod gs _ _ h2
  exact ⟨h0, h1, h2, h3⟩

private theorem cut_fold_bits_eq (raw : Nat) (p0 p1 p2 p3 : Bool) :
    (let a0 := if p0 then min raw (DiskCovering.N26.Lower.NativeKernel.metricFee 0) else raw
     let a1 := if p1 then min a0 (DiskCovering.N26.Lower.NativeKernel.metricFee 1) else a0
     let a2 := if p2 then min a1 (DiskCovering.N26.Lower.NativeKernel.metricFee 2) else a1
     if p3 then min a2 (DiskCovering.N26.Lower.NativeKernel.metricFee 3) else a2) =
    ((List.finRange 4).filter fun n =>
      match n.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3).foldl (fun a n => min a (fee n)) raw := by
  have hr4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [hr4]
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl

private theorem metricInitialGroups_eq (gs : List Nat) :
    DiskCovering.N26.Lower.NativeKernel.metricInitialGroups (gs.map Nat.toUInt32).toArray = initialBits gs := by
  unfold DiskCovering.N26.Lower.NativeKernel.metricInitialGroups initialBits matrixOfFn
  dsimp only
  apply congrArg (@Array.ofFn _ 16)
  funext i
  have hi : i.val < (Array.ofFn (n := 16) fun a =>
      DiskCovering.N26.Lower.NativeKernel.ballsForAnchor
        ((gs.map Nat.toUInt32).toArray.map (· &&& DiskCovering.N26.Lower.NativeKernel.mask26)) a.val).size := by
    simp [i.isLt]
  rw [getElem!_pos _ i.val hi, Array.getElem_ofFn]
  apply congrArg (@Array.ofFn _ 16)
  funext j
  have hb := ballsForAnchor_groups_mod gs i
  have hej := endMask_mod_eq j
  have hp0 := u32_bne_zero_eq_meets _ _ _ _ hb.1 hej
  have hp1 := u32_bne_zero_eq_meets _ _ _ _ hb.2.1 hej
  have hp2 := u32_bne_zero_eq_meets _ _ _ _ hb.2.2.1 hej
  have hp3 := u32_bne_zero_eq_meets _ _ _ _ hb.2.2.2 hej
  have hcut : DiskCovering.N26.Lower.NativeKernel.cutFromBalls
      (DiskCovering.N26.Lower.NativeKernel.ballsForAnchor
        ((gs.map Nat.toUInt32).toArray.map (· &&& DiskCovering.N26.Lower.NativeKernel.mask26)) i.val) i.val j.val =
      (if (relative i j).val ≤ 8 then
        ((List.finRange 4).filter fun n =>
          meets (ballBits gs (encode (ends i)) n.val) (encode (ends j))).foldl
            (fun a n => min a (fee n)) (min D0 ((relative i j).val * fee 0))
       else min D0 ((relative i j).val * fee 0)) := by
    have hfee0 : fee 0 = DiskCovering.N26.Lower.NativeKernel.metricFee 0 := rfl
    have hpred : (fun n : Fin 4 => match n.val with
        | 0 => meets (ballBits gs (encode (ends i)) 0) (encode (ends j))
        | 1 => meets (ballBits gs (encode (ends i)) 1) (encode (ends j))
        | 2 => meets (ballBits gs (encode (ends i)) 2) (encode (ends j))
        | _ => meets (ballBits gs (encode (ends i)) 3) (encode (ends j))) =
        (fun n : Fin 4 => meets (ballBits gs (encode (ends i)) n.val) (encode (ends j))) := by
      funext n; fin_cases n <;> rfl
    unfold DiskCovering.N26.Lower.NativeKernel.cutFromBalls
    simp only [relative, DiskCovering.N26.Lower.NativeKernel.metricD0, D0, hfee0, hp0, hp1, hp2, hp3]
    by_cases hle : (j.val + 16 - i.val) % 16 ≤ 8
    · simp only [hle, ↓reduceIte]
      rw [cut_fold_bits_eq, hpred]
    · simp only [hle, ↓reduceIte]
  simp only [DiskCovering.Exact.Certificate.FiniteTable.materialize_get, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]
  rw [hcut]
  by_cases hji : j < i
  · have hji' : j.val < i.val := hji
    simp only [hji, hji', ↓reduceIte, DiskCovering.N26.Lower.NativeKernel.metricD0Int, D0]
    rfl
  · have hji' : ¬ j.val < i.val := hji
    simp only [hji, hji', ↓reduceIte]
    rfl

private theorem relax16_eq_bits (fallback : Int) (M : Array (Array Int)) (k : Anchor) :
    DiskCovering.N26.Lower.NativeKernel.relax16 fallback M k.val = relax fallback M k := by
  unfold DiskCovering.N26.Lower.NativeKernel.relax16 relax matrixOfFn matrixGet
  apply congrArg (@Array.ofFn _ 16)
  funext i
  dsimp only
  apply congrArg (@Array.ofFn _ 16)
  funext j
  simp only [Array.getD_eq_getD_getElem?]

private theorem finRange16_drop_cons_bits (r : Nat) (hr : r + 1 ≤ 16) :
    (List.finRange 16).drop (16 - (r + 1)) =
      ⟨16 - (r + 1), by omega⟩ :: (List.finRange 16).drop (16 - r) := by
  have hlt : 16 - (r + 1) < (List.finRange 16).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
  congr 1; congr 1; omega

private theorem closeFrom16Aux_eq_bits (fallback : Int) (r : Nat) (hr : r ≤ 16) (M : Array (Array Int)) :
    DiskCovering.N26.Lower.NativeKernel.closeFrom16Aux fallback r M =
      ((List.finRange 16).drop (16 - r)).foldl (relax fallback) M := by
  induction r generalizing M with
  | zero =>
    have hnil : (List.finRange 16).drop 16 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.closeFrom16Aux, Nat.sub_zero, hnil, List.foldl_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.closeFrom16Aux, finRange16_drop_cons_bits r hr, List.foldl_cons,
      ← relax16_eq_bits fallback M ⟨16 - (r + 1), by omega⟩]
    exact ih (by omega) _

private theorem checkDiag16Aux_eq_bits (M : Array (Array Int)) (r : Nat) (hr : r ≤ 16) :
    DiskCovering.N26.Lower.NativeKernel.checkDiag16Aux M r =
      ((List.finRange 16).drop (16 - r)).all fun i => decide (0 ≤ matrixGet D0 M i i) := by
  induction r with
  | zero =>
    have hnil : (List.finRange 16).drop 16 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.checkDiag16Aux, Nat.sub_zero, hnil, List.all_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.checkDiag16Aux, finRange16_drop_cons_bits r hr, List.all_cons, ih (by omega)]
    apply congrArg (· && _)
    simp only [DiskCovering.N26.Lower.NativeKernel.matGet16, DiskCovering.N26.Lower.NativeKernel.metricD0Int, matrixGet, D0,
      Array.getD_eq_getD_getElem?]
    rfl

private theorem consistentMasksFast_eq (gs : List Nat) :
    consistentMasksFast gs = consistentMasks gs := by
  have checked (m : Array (Array Int)) :
      (!shortNegative m && closeEarly (List.finRange 16) m) =
        diag ((List.finRange 16).foldl (relax D0) m) :=
    (congrArg (fun b => !shortNegative m && b) (closeEarly_eq (List.finRange 16) m)).trans
      (retainUnlessFalse _ _ (shortNegative_fails m))
  unfold consistentMasksFast DiskCovering.N26.Lower.NativeKernel.metricConsistentGroups
    DiskCovering.N26.Lower.NativeKernel.metricCloseFrom16 consistentMasks
  rw [checked, checkDiag16Aux_eq_bits _ 16 (le_refl 16),
    closeFrom16Aux_eq_bits DiskCovering.N26.Lower.NativeKernel.metricD0Int 16 (le_refl 16),
    metricInitialGroups_eq gs]
  simp only [Nat.sub_self, List.drop_zero, diag]
  rfl

@[csimp] theorem consistentMasks_eq_fast : @consistentMasks = @consistentMasksFast := by
  funext gs
  exact (consistentMasksFast_eq gs).symm

end DiskCovering.N26.Lower.B16.CapWords.Residual.B16Ring.Metric
