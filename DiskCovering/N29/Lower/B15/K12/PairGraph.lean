module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open scoped BigOperators

abbrev S:=Fin 12
abbrev Chords:=Finset (Finset S)
def shellRim : Chords:=Finset.univ.image (fun i : S=>({i,finRotate 12 i}:Finset S))
def shortEdges : Chords:=Finset.univ.biUnion fun i : S=>(Finset.univ : Finset (Fin 3)).image
  (fun j=>({i,i+⟨j.val+2,by omega⟩}:Finset S))

def sides (K : Chords):=shellRim∪K
def adjacent (K : Chords) (i j : S):=({i,j}:Finset S)∈sides K
instance (K : Chords) (i j : S):Decidable (adjacent K i j):=inferInstanceAs (Decidable (({i,j}:Finset S)∈sides K))
def cornerSet (K : Chords) (i j : S):=Finset.univ.filter fun h=>adjacent K i h ∧ adjacent K j h
def link (K : Chords) (U : Finset S) (i : S):=U.filter (adjacent K i)
def touches (U : Finset S):=Finset.univ.filter (fun i=>i∈U ∧ finRotate 12 i∈U)
def starOK (K : Chords) (U : Finset S): Prop:=
  5≤U.card ∧ (U.card=5 → (touches U).card≤2) ∧ ∀ i∈U,(link K U i).card=2
instance (K : Chords) (U : Finset S):Decidable (starOK K U):=by unfold starOK;infer_instance

def quota (i j : S):ℕ:=if ({i,j}:Finset S)∈shellRim then 1 else 2
def owns (U : Finset S) (i j : S):ℕ:=if i∈U ∧ j∈U then 1 else 0
def twoOK (K : Chords) (U V : Finset S):Prop:=
  K.card+U.card+V.card≤15 ∧ ∀ i j,adjacent K i j →
    (cornerSet K i j).card+owns U i j+owns V i j=quota i j
instance (K : Chords) (U V : Finset S):Decidable (twoOK K U V):=by unfold twoOK;infer_instance

def shapeOK (K : Chords):Prop:=∀ i j,adjacent K i j → (cornerSet K i j).card≤quota i j
instance (K : Chords):Decidable (shapeOK K):=by unfold shapeOK;infer_instance

def candidates (K : Chords):=(Finset.univ : Finset S).powerset.filter (starOK K)
def row (K : Chords):Bool:=!(decide (shapeOK K)) ||
  decide (∀ U∈candidates K,∀ V∈candidates K,¬twoOK K U V)

private def adjMask (K : Chords) : Array Nat :=
  Array.ofFn fun i : S =>
    (List.finRange 12).foldl (fun m j => if decide (adjacent K i j) then m ||| (1 <<< j.val) else m) 0

@[no_expose] def rowNative (K : Chords) : Bool :=
  DiskCovering.N29.Lower.NativeKernel.Bitset.pair12Row (adjMask K) K.card

private theorem bitSet_eq_testBit (m i : Nat) : ((m &&& (1 <<< i)) != 0) = m.testBit i := by
  have hsh : (1 : Nat) <<< i = 2 ^ i := by simp [Nat.shiftLeft_eq]
  rw [hsh]
  cases hb : m.testBit i with
  | true =>
    have hne : m &&& 2 ^ i ≠ 0 := by
      intro hz
      have := congrArg (fun x => x.testBit i) hz
      simp [Nat.testBit_and, hb] at this
    simp [bne, hne]
  | false =>
    have hz : m &&& 2 ^ i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases h : i = j
      · subst h; simp [hb]
      · simp [h]
    simp [hz]

private def ofMask (m : Nat) : Finset S :=
  Finset.univ.filter fun i : S => m.testBit i.val

private theorem foldl_or_testBit (P : S → Bool) (l : List S) (init j : Nat) :
    (l.foldl (fun m i => if P i then m ||| (1 <<< i.val) else m) init).testBit j =
      (init.testBit j || l.any (fun i => P i && decide (i.val = j))) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, List.any_cons, ih]
    cases hpa : P a with
    | false => simp
    | true =>
      have hsh : (1 : Nat) <<< a.val = 2 ^ a.val := by simp [Nat.shiftLeft_eq]
      simp [hsh, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc]

private theorem foldl_or_lt (P : S → Bool) (l : List S) (init : Nat) (hinit : init < 2 ^ 12) :
    l.foldl (fun m i => if P i then m ||| (1 <<< i.val) else m) init < 2 ^ 12 := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    rw [List.foldl_cons]
    cases hpa : P a with
    | false => exact ih init hinit
    | true =>
      apply ih
      have hsh : (1 : Nat) <<< a.val = 2 ^ a.val := by simp [Nat.shiftLeft_eq]
      rw [hsh]
      have hlt : 2 ^ a.val < 2 ^ 12 := Nat.pow_lt_pow_right (by decide) a.isLt
      exact Nat.or_lt_two_pow hinit hlt

private def toMask (U : Finset S) : Nat :=
  (List.finRange 12).foldl (fun m i => if decide (i ∈ U) then m ||| (1 <<< i.val) else m) 0

private theorem toMask_lt (U : Finset S) : toMask U < 4096 :=
  foldl_or_lt (fun i => decide (i ∈ U)) (List.finRange 12) 0 (by decide)

private theorem ofMask_toMask (U : Finset S) : ofMask (toMask U) = U := by
  ext i
  rw [ofMask, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, toMask]
  rw [foldl_or_testBit (fun j => decide (j ∈ U))]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, ha, hval⟩
    exact (Fin.ext hval) ▸ ha
  · intro hi
    exact ⟨i, List.mem_finRange i, hi, rfl⟩

private theorem popBits_eq (k : Nat) (hk : k ≤ 12) (m : Nat) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.popBits k m =
      (Finset.univ.filter fun i : S => i.val < k ∧ m.testBit i.val = true).card := by
  induction k with
  | zero => simp [DiskCovering.N29.Lower.NativeKernel.Bitset.popBits]
  | succ k ih =>
    rw [DiskCovering.N29.Lower.NativeKernel.Bitset.popBits, ih (by omega),
      bitSet_eq_testBit]
    have hlt : k < 12 := by omega
    let x : S := ⟨k, hlt⟩
    cases hb : m.testBit k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · intro ⟨h1, h2⟩
        have hne : i.val ≠ k := fun heq => by rw [heq, hb] at h2; cases h2
        exact ⟨by omega, h2⟩
    | true =>
      simp only [↓reduceIte]
      have hset : (Finset.univ.filter fun i : S => i.val < k + 1 ∧ m.testBit i.val = true) =
          insert x (Finset.univ.filter fun i : S => i.val < k ∧ m.testBit i.val = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, x]
        constructor
        · intro ⟨h1, h2⟩
          by_cases he : i.val = k
          · exact Or.inl he
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (he | ⟨h1, h2⟩)
          · rw [he]; exact ⟨by omega, hb⟩
          · exact ⟨by omega, h2⟩
      have hnot : x ∉ Finset.univ.filter (fun i : S => i.val < k ∧ m.testBit i.val = true) := by
        simp [x]
      rw [hset, Finset.card_insert_of_notMem hnot]

private theorem pop12_eq (m : Nat) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 m = (ofMask m).card := by
  unfold DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 ofMask
  rw [popBits_eq 12 (le_refl _) m]
  apply congrArg Finset.card
  ext i
  simp

private theorem mask7ff_testBit (i : S) : (0x7ff : Nat).testBit i.val = decide (i.val < 11) := by
  revert i; decide

private theorem one_testBit (k : Fin 12) : (1 : Nat).testBit k.val = decide (k.val = 0) := by
  revert k; decide

private theorem finRotate12_val (i : S) :
    (finRotate 12 i).val = if i.val < 11 then 1 + i.val else 0 := by
  revert i; decide

private theorem rot_testBit (m : Nat) (i : S) :
    (((m >>> 1) &&& 0x7ff) ||| ((m &&& 1) <<< 11)).testBit i.val =
      m.testBit (finRotate 12 i).val := by
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, mask7ff_testBit,
    Nat.testBit_shiftLeft, finRotate12_val i]
  by_cases h11 : i.val < 11
  · have hge : ¬(11 ≤ i.val) := by omega
    simp [h11, hge]
  · have hi11 : i.val = 11 := by have := i.isLt; omega
    simp [hi11]

private theorem touches12_eq (m : Nat) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.touches12 m =
      (touches (ofMask m)).card := by
  unfold DiskCovering.N29.Lower.NativeKernel.Bitset.touches12
  rw [pop12_eq]
  congr 1; ext i
  simp only [ofMask, touches, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_and, rot_testBit, Bool.and_eq_true]

private theorem adjMask_testBit (K : Chords) (i j : S) :
    ((adjMask K).getD i.val 0).testBit j.val = decide (adjacent K i j) := by
  have hget : (adjMask K).getD i.val 0 =
      (List.finRange 12).foldl (fun m k => if decide (adjacent K i k) then m ||| (1 <<< k.val) else m) 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [adjMask, i.isLt]),
      Option.getD_some]
    simp [adjMask]
  rw [hget, foldl_or_testBit]
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, ha, hval⟩; exact (Fin.ext hval) ▸ ha
  · intro hadj; exact ⟨j, List.mem_finRange j, hadj, rfl⟩

private theorem corner_pop12 (K : Chords) (i j : S) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.pop12
      ((adjMask K).getD i.val 0 &&& (adjMask K).getD j.val 0) = (cornerSet K i j).card := by
  rw [pop12_eq]
  congr 1; ext h
  simp only [ofMask, cornerSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_and, adjMask_testBit, Bool.and_eq_true, decide_eq_true_eq]

private theorem link_pop12 (K : Chords) (m : Nat) (i : S) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.pop12
      (m &&& (adjMask K).getD i.val 0) = (link K (ofMask m) i).card := by
  rw [pop12_eq]
  congr 1; ext h
  simp only [ofMask, link, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_and, adjMask_testBit, Bool.and_eq_true, decide_eq_true_eq]

private theorem quota12_eq (i j : S) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.quota12 i.val j.val = quota i j := by
  revert i j; decide

private theorem shapeOK12_eq (K : Chords) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.shapeOK12 (adjMask K) =
      decide (shapeOK K) := by
  apply Bool.eq_iff_iff.mpr
  unfold DiskCovering.N29.Lower.NativeKernel.Bitset.shapeOK12 shapeOK
  simp only [DiskCovering.N29.Lower.Classification.NativeBridge.allRangeFrom_eq_true,
    Nat.zero_add, decide_eq_true_eq]
  constructor
  · intro h i j hadj
    have hij := h i.val (Nat.zero_le _) i.isLt j.val (Nat.zero_le _) j.isLt
    rw [bitSet_eq_testBit, adjMask_testBit, decide_eq_true hadj] at hij
    simp only [↓reduceIte, decide_eq_true_eq, corner_pop12, quota12_eq] at hij
    exact hij
  · intro h i _ hi j _ hj
    let fi : S := ⟨i, hi⟩
    let fj : S := ⟨j, hj⟩
    change (if ((adjMask K).getD fi.val 0 &&& (1 <<< fj.val)) != 0 then
      decide (DiskCovering.N29.Lower.NativeKernel.Bitset.pop12
        ((adjMask K).getD fi.val 0 &&& (adjMask K).getD fj.val 0) ≤
        DiskCovering.N29.Lower.NativeKernel.Bitset.quota12 fi.val fj.val) else true) = true
    rw [bitSet_eq_testBit, adjMask_testBit K fi fj]
    by_cases hadj : adjacent K fi fj
    · rw [decide_eq_true hadj, ite_eq_left rfl, corner_pop12 K fi fj, quota12_eq fi fj, decide_eq_true_eq]
      exact h fi fj hadj
    · simp [hadj]

private theorem starOK12_eq (K : Chords) (m : Nat) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.starOK12 (adjMask K) m =
      decide (starOK K (ofMask m)) := by
  apply Bool.eq_iff_iff.mpr
  unfold DiskCovering.N29.Lower.NativeKernel.Bitset.starOK12 starOK
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    DiskCovering.N29.Lower.Classification.NativeBridge.allRangeFrom_eq_true, Nat.zero_add]
  rw [pop12_eq, touches12_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro h5; simpa [h5] using h2
    · intro i hi
      have hmi : m.testBit i.val = true := (Finset.mem_filter.mp hi).2
      have h3i := h3 i.val (Nat.zero_le _) i.isLt
      rw [bitSet_eq_testBit, hmi] at h3i
      rw [ite_eq_left rfl, link_pop12 K m i, beq_iff_eq] at h3i
      exact h3i
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · by_cases h5 : (ofMask m).card = 5
      · simp [h5, h2 h5]
      · simp [h5]
    · intro i _ hi
      let fi : S := ⟨i, hi⟩
      change (if (m &&& (1 <<< fi.val)) != 0 then
        DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 (m &&& (adjMask K).getD fi.val 0) == 2
        else true) = true
      rw [bitSet_eq_testBit]
      cases hmi : m.testBit fi.val with
      | false => simp
      | true =>
        rw [ite_eq_left rfl, link_pop12 K m fi, beq_iff_eq]
        exact h3 fi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩)

private theorem twoOK12_eq (K : Chords) (u v : Nat) :
    DiskCovering.N29.Lower.NativeKernel.Bitset.twoOK12
      (adjMask K) K.card u (DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 u)
      v (DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 v) =
      decide (twoOK K (ofMask u) (ofMask v)) := by
  apply Bool.eq_iff_iff.mpr
  unfold DiskCovering.N29.Lower.NativeKernel.Bitset.twoOK12 twoOK
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    DiskCovering.N29.Lower.Classification.NativeBridge.allRangeFrom_eq_true, Nat.zero_add]
  rw [pop12_eq u, pop12_eq v]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro i j hadj
    have hij := h2 i.val (Nat.zero_le _) i.isLt j.val (Nat.zero_le _) j.isLt
    rw [bitSet_eq_testBit, adjMask_testBit, decide_eq_true hadj, ite_eq_left rfl,
      corner_pop12 K i j, quota12_eq i j, bitSet_eq_testBit, bitSet_eq_testBit,
      bitSet_eq_testBit, bitSet_eq_testBit, beq_iff_eq] at hij
    simpa only [owns, ofMask, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] using hij
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro i _ hi j _ hj
    let fi : S := ⟨i, hi⟩
    let fj : S := ⟨j, hj⟩
    change (if ((adjMask K).getD fi.val 0 &&& (1 <<< fj.val)) != 0 then
      (DiskCovering.N29.Lower.NativeKernel.Bitset.pop12
        ((adjMask K).getD fi.val 0 &&& (adjMask K).getD fj.val 0) +
        (if ((u &&& (1 <<< fi.val)) != 0) = true ∧ ((u &&& (1 <<< fj.val)) != 0) = true then 1 else 0) +
        (if ((v &&& (1 <<< fi.val)) != 0) = true ∧ ((v &&& (1 <<< fj.val)) != 0) = true then 1 else 0)) ==
        DiskCovering.N29.Lower.NativeKernel.Bitset.quota12 fi.val fj.val else true) = true
    rw [bitSet_eq_testBit, adjMask_testBit K fi fj]
    by_cases hadj : adjacent K fi fj
    · rw [decide_eq_true hadj, ite_eq_left rfl, corner_pop12 K fi fj, quota12_eq fi fj,
        bitSet_eq_testBit, bitSet_eq_testBit, bitSet_eq_testBit, bitSet_eq_testBit, beq_iff_eq]
      have hij := h2 fi fj hadj
      simpa only [owns, ofMask, Finset.mem_filter, Finset.mem_univ, true_and] using hij
    · simp [hadj]

private theorem collectCands12_mem (adj : Array Nat) (k : Nat) (acc : Array (Nat × Nat))
    (p : Nat × Nat) :
    p ∈ (DiskCovering.N29.Lower.NativeKernel.Bitset.collectCands12 adj k acc).toList ↔
      p ∈ acc.toList ∨
        (p.1 < k ∧
         DiskCovering.N29.Lower.NativeKernel.Bitset.starOK12 adj p.1 = true ∧
         p.2 = DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 p.1) := by
  induction k generalizing acc with
  | zero => simp [DiskCovering.N29.Lower.NativeKernel.Bitset.collectCands12]
  | succ k ih =>
    unfold DiskCovering.N29.Lower.NativeKernel.Bitset.collectCands12
    rw [ih]
    cases hs : DiskCovering.N29.Lower.NativeKernel.Bitset.starOK12 adj k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨hlt, hst, hc⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hst, hc⟩
      · rintro (h | ⟨hlt, hst, hc⟩)
        · exact Or.inl h
        · have hne : p.1 ≠ k := fun he => by rw [he, hs] at hst; cases hst
          exact Or.inr ⟨by omega, hst, hc⟩
    | true =>
      simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | rfl) | ⟨hlt, hst, hc⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hs, rfl⟩
        · exact Or.inr ⟨by omega, hst, hc⟩
      · rintro (h | ⟨hlt, hst, hc⟩)
        · exact Or.inl (Or.inl h)
        · by_cases he : p.1 = k
          · exact Or.inl (Or.inr (Prod.ext he (by rw [hc, he])))
          · exact Or.inr ⟨by omega, hst, hc⟩

private theorem allPairs_iff (cands : Array (Nat × Nat)) (P : Nat × Nat → Nat × Nat → Bool) :
    (DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom 0 cands.size fun a =>
      let pa := cands.getD a (0, 0)
      DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom 0 cands.size fun b =>
        let pb := cands.getD b (0, 0)
        P pa pb) = true ↔
      ∀ pa ∈ cands.toList, ∀ pb ∈ cands.toList, P pa pb = true := by
  simp only [DiskCovering.N29.Lower.Classification.NativeBridge.allRangeFrom_eq_true, Nat.zero_add]
  constructor
  · intro hall pa hpa pb hpb
    obtain ⟨a, ha, heqA⟩ := List.getElem_of_mem hpa
    obtain ⟨b, hb, heqB⟩ := List.getElem_of_mem hpb
    have ha' : a < cands.size := by simpa using ha
    have hb' : b < cands.size := by simpa using hb
    have h := hall a (Nat.zero_le _) ha' b (Nat.zero_le _) hb'
    have hgetA : cands.getD a (0, 0) = pa := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha', Option.getD_some]
      simpa using heqA
    have hgetB : cands.getD b (0, 0) = pb := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb', Option.getD_some]
      simpa using heqB
    simpa only [hgetA, hgetB] using h
  · intro hall a _ ha b _ hb
    have hpa : cands.getD a (0, 0) ∈ cands.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha, Option.getD_some]
      exact Array.getElem_mem_toList ha
    have hpb : cands.getD b (0, 0) ∈ cands.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some]
      exact Array.getElem_mem_toList hb
    exact hall _ hpa _ hpb

@[csimp] theorem row_eq_native : @row = @rowNative := by
  funext K
  unfold row rowNative DiskCovering.N29.Lower.NativeKernel.Bitset.pair12Row
  rw [shapeOK12_eq K]
  cases hsh : decide (shapeOK K) with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    set cands := DiskCovering.N29.Lower.NativeKernel.Bitset.collectCands12 (adjMask K) 4096 #[]
    rw [allPairs_iff cands (fun pa pb =>
      !DiskCovering.N29.Lower.NativeKernel.Bitset.twoOK12
        (adjMask K) K.card pa.1 pa.2 pb.1 pb.2)]
    have hmem : ∀ p, p ∈ cands.toList ↔
        p.1 < 4096 ∧ starOK K (ofMask p.1) ∧
        p.2 = DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 p.1 := by
      intro p
      have h := collectCands12_mem (adjMask K) 4096 #[] p
      simpa [cands, starOK12_eq] using h
    constructor
    · intro hall pa hpa pb hpb
      obtain ⟨_, hstA, hcA⟩ := (hmem pa).mp hpa
      obtain ⟨_, hstB, hcB⟩ := (hmem pb).mp hpb
      have hUA : ofMask pa.1 ∈ candidates K :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hstA⟩
      have hUB : ofMask pb.1 ∈ candidates K :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hstB⟩
      have hnot := hall _ hUA _ hUB
      rw [hcA, hcB, twoOK12_eq K, decide_eq_false hnot, Bool.not_false]
    · intro hall U hU V hV
      have hstU : starOK K U := (Finset.mem_filter.mp hU).2
      have hstV : starOK K V := (Finset.mem_filter.mp hV).2
      have hmemU : (toMask U, DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 (toMask U)) ∈ cands.toList :=
        (hmem _).mpr ⟨toMask_lt U, by rw [ofMask_toMask]; exact hstU, rfl⟩
      have hmemV : (toMask V, DiskCovering.N29.Lower.NativeKernel.Bitset.pop12 (toMask V)) ∈ cands.toList :=
        (hmem _).mpr ⟨toMask_lt V, by rw [ofMask_toMask]; exact hstV, rfl⟩
      have hok := hall _ hmemU _ hmemV
      rw [twoOK12_eq K, ofMask_toMask, ofMask_toMask] at hok
      simpa using hok

set_option maxHeartbeats 1000000 in
theorem row_sound {K : Chords} (ok : row K=true) {U V : Finset S}
    (a : starOK K U) (b : starOK K V) (z : twoOK K U V) : False:=by
  have base : shapeOK K:=by intro i j e;have h:=z.2 i j e;omega
  have aa : U∈candidates K:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),a⟩
  have bb : V∈candidates K:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),b⟩
  unfold row at ok
  rw [decide_eq_true base, Bool.not_true, Bool.false_or] at ok
  exact (of_decide_eq_true ok) U aa V bb z

def graphLevel (k : ℕ) : Bool:=decide (((shortEdges.powersetCard k).filter (fun K=>row K=false)).card=0)
def complete : Bool:=(List.range 5).all graphLevel

theorem checked_sound (checked : complete=true) {K : Chords} {U V : Finset S}
    (ss : K⊆shortEdges) (length : K.card≤4) (a : starOK K U) (b : starOK K V) (z : twoOK K U V) : False:=by
  have level:=List.all_eq_true.mp checked K.card (List.mem_range.mpr (by omega))
  unfold graphLevel at level
  have empty := Finset.card_eq_zero.mp (of_decide_eq_true level)
  cases eq : row K with
  | true=>exact row_sound eq a b z
  | false=>
    have bad : K∈(shortEdges.powersetCard K.card).filter (fun J=>row J=false):=Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨ss,rfl⟩,eq⟩
    exact Finset.notMem_empty K (empty ▸ bad)

end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
