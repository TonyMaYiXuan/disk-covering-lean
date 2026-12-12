module

public import DiskCovering.N29.Lower.Residual.Nine.EarAddress
public import DiskCovering.N29.Lower.Residual.Nine.EarBook
public import DiskCovering.N29.Lower.Residual.Twelve.IrregularReal
public import DiskCovering.N29.Lower.Residual.Bridge.SignedCircle
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (Sym original)
open Bridge.Receiver.BridgeLeaf (Slot finish)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows Fin.NatCast
open scoped Classical BigOperators
noncomputable section

def shellCenter (j : Fin 9) : Center := ⟨j.val,by omega⟩

def sortTriple (x y z : Center) : Triple :=
  let a:=min x y
  let b:=max x y
  (min a z,max a (min b z),max b z)
def outerTriple (w : Slot→ℕ) (i : Slot) : Triple :=
  if w i=0 then sortTriple (originalOwner (i-1)) (originalOwner i) (originalOwner (i+1)) else
    sortTriple (shellCenter (cursor w (i.val+1):Fin 9)) (originalOwner i) (originalOwner (finish i (decide (w (i+1)=0))))
def innerTriple (w : Slot→ℕ) (i : Slot) (h : ℕ) : Triple :=
  let x : Fin 9 := (cursor w i.val+h:Fin 9)
  sortTriple (shellCenter (x+1)) (shellCenter x) (originalOwner i)
def rowKey (v : Triple) := 26^2*v.1.val+26*v.2.1.val+v.2.2.val
def triangles (w : Slot→ℕ) : Array Triple :=
  let xs := (List.finRange 17).map (outerTriple w)
  let ys := (List.finRange 17).flatMap fun i => (List.range (w i-1)).map (innerTriple w i)
  ((xs++ys).mergeSort (fun p q => decide (rowKey p≤rowKey q))).toArray
def graphTable (v : Array Triple) : Triangles := Vector.ofFn (fun i => v.getD i.val (0,0,0))
def asDegree : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind→Option DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind
  | .quadratic => some .gram
  | .cubic => some .cubic
  | .quartic => some .quartic
  | _ => none
def weights (v : Array ℤ) : Vector ℕ 112 := Vector.ofFn (fun i => (v.getD i.val 0).toNat)
def charges (a : Array (Array ℤ)) (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) : ℚ×ℚ := (2*(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p:ℚ),0)

def signedScale : ℚ := 320000000000

def signedPriceInt (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (pos : Bool) (m : Fin 16) (b : ℕ) : ℤ :=
  let phase : Fin 4 := if pos then 0 else 1
  let baseInt : ℤ := if pos then 0 else -640000000000
  baseInt + Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked.getD
    (10 * (16 * (4 * (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k - 2) + phase.val) + m.val) + b) 0 + 643200

private theorem signedPriceInt_eq (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (pos : Bool) (m : Fin 16) (b : ℕ) :
    ((signedPriceInt k pos m b : ℤ) : ℚ) / signedScale =
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.base ⟨k, if pos then 0 else 1⟩ +
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.price ⟨k, if pos then 0 else 1⟩ m b := by
  cases pos
  · simp only [signedPriceInt, signedScale, Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.base,
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.price, Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.entry,
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.credit, Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.denominator,
      Bool.false_eq_true, ite_false, Matrix.cons_val_one]
    push_cast; ring
  · simp only [signedPriceInt, signedScale, Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.base,
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.price, Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.entry,
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.credit, Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.denominator,
      ite_true, Matrix.cons_val_zero]
    push_cast; ring

private theorem combination_charges_eq (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) (b : ℕ) :
    let v := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p
    (((2 * (v.natAbs : ℤ) * signedPriceInt k (decide (0 ≤ v)) (Bridge.Receiver.BridgeLeaf.Ring.mode p) b : ℤ) : ℚ) / signedScale) =
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.combination k (charges a) p b := by
  intro v
  unfold Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.combination Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.term
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.channel charges
  simp only [ite_true]
  rw [abs_zero, zero_mul, add_zero]
  have hsign : (0 ≤ 2 * (v : ℚ)) ↔ (0 ≤ v) := by
    constructor <;> intro h
    · exact_mod_cast (by linarith : (0 : ℚ) ≤ (v : ℚ))
    · have hv : (0 : ℚ) ≤ (v : ℚ) := by exact_mod_cast h
      linarith
  have habs : ((2 * (v.natAbs : ℤ) : ℤ) : ℚ) = |2 * (v : ℚ)| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    push_cast
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdec : (if (0 : ℚ) ≤ 2 * (v : ℚ) then (0 : Fin 4) else 1) =
      (if decide (0 ≤ v) = true then (0 : Fin 4) else 1) := by
    by_cases hv : 0 ≤ v
    · simp [hsign.mpr hv, hv]
    · simp [mt hsign.mp hv, hv]
  rw [hdec]
  have hp := signedPriceInt_eq k (decide (0 ≤ v)) (Bridge.Receiver.BridgeLeaf.Ring.mode p) b
  rw [← habs, ← hp]
  push_cast; ring

private def signedGramEntries17 (a : Array (Array ℤ)) : Array (Nat × Nat × Int × Int × Int) :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.map fun p =>
    let v := (a.getD p.1.val #[]).getD p.2.val 0
    let c := 2 * (v.natAbs : ℤ)
    let pos := decide (0 ≤ v)
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, c * signedPriceInt .gram pos m 0,
      c * signedPriceInt .gram pos m 1, c * signedPriceInt .gram pos m 2)

private def signedCubicEntries17 (a : Array (Array ℤ)) : Array (Nat × Nat × Int × Int × Int × Int) :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.map fun p =>
    let v := (a.getD p.1.val #[]).getD p.2.val 0
    let c := 2 * (v.natAbs : ℤ)
    let pos := decide (0 ≤ v)
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, c * signedPriceInt .cubic pos m 0, c * signedPriceInt .cubic pos m 1,
      c * signedPriceInt .cubic pos m 2, c * signedPriceInt .cubic pos m 3)

private def signedQuarticEntries17 (a : Array (Array ℤ)) : Array (Nat × Nat × Int × Int × Int × Int × Int) :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.map fun p =>
    let v := (a.getD p.1.val #[]).getD p.2.val 0
    let c := 2 * (v.natAbs : ℤ)
    let pos := decide (0 ≤ v)
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, c * signedPriceInt .quartic pos m 0, c * signedPriceInt .quartic pos m 1,
      c * signedPriceInt .quartic pos m 2, c * signedPriceInt .quartic pos m 3,
      c * signedPriceInt .quartic pos m 4)

private theorem mask_bool_eq_ear (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) (u : Anchor) :
    (p.1.val ≤ u.val && u.val < p.2.val) = Bridge.Receiver.BridgeLeaf.Ring.mask p u := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bridge.Receiver.BridgeLeaf.Ring.mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]

private theorem signed_sym_surj (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (s : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k)) :
    ∃ t : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple k, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project k t = s := by
  rcases s with ⟨m, hm⟩
  induction m using Quotient.ind with
  | _ l =>
    have hl : l.length = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k := hm
    refine ⟨fun i => l[i.val]'(by omega), ?_⟩
    apply Subtype.ext
    change Quotient.mk _ (List.ofFn fun i : Fin (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k) => l[i.val]'(by omega)) = Quotient.mk _ l
    congr 1
    apply List.ext_getElem
    · simp [hl]
    · intro i hi1 hi2; simp

private theorem signed_project_addr (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (t : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple k) (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) :
    ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project k t).val.map fun j => (Bridge.Receiver.BridgeLeaf.Ring.mask p j).toNat).sum = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ t) := by
  simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, _root_.Sym.ofVector, Multiset.map_coe, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

private theorem signedGramEntries17_foldl_eq (a : Array (Array ℤ)) (u v : Anchor) :
    (((signedGramEntries17 a).foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 : ℤ) : ℚ) / signedScale =
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient .gram (charges a) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project .gram ![u, v]) := by
  rw [← Array.foldl_toList, signedGramEntries17, Array.toList_map, List.foldl_map]
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.list_foldl_add DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList, zero_add]
  have hmap : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList.map (fun p =>
      let val := (a.getD p.1.val #[]).getD p.2.val 0
      let c := 2 * (val.natAbs : ℤ)
      let pos := decide (0 ≤ val)
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      let cnt := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
                 (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0)
      if cnt == 0 then c * signedPriceInt .gram pos m 0
      else if cnt == 1 then c * signedPriceInt .gram pos m 1
      else c * signedPriceInt .gram pos m 2) =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList.map (fun p =>
        let val := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p
        2 * (val.natAbs : ℤ) * signedPriceInt .gram (decide (0 ≤ val)) (Bridge.Receiver.BridgeLeaf.Ring.mode p)
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v]))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17_mem p).mp hp
    have hkeep : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hlt]
    rw [hkeep, mask_bool_eq_ear p u, mask_bool_eq_ear p v]
    have hcnt : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v]) = (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_two]
    rw [hcnt]
    cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> rfl
  rw [hmap, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17_sum _ (fun p hp => by simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hp]), Int.cast_sum, Finset.sum_div]
  unfold Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [signed_project_addr .gram ![u, v] p]
  exact combination_charges_eq .gram a p _

private theorem signedCubicEntries17_foldl_eq (a : Array (Array ℤ)) (u v w : Anchor) :
    (((signedCubicEntries17 a).foldl (fun s (i, j, v0, v1, v2, v3) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0 : ℤ) : ℚ) / signedScale =
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient .cubic (charges a) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project .cubic ![u, v, w]) := by
  rw [← Array.foldl_toList, signedCubicEntries17, Array.toList_map, List.foldl_map]
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.list_foldl_add DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList, zero_add]
  have hmap : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList.map (fun p =>
      let val := (a.getD p.1.val #[]).getD p.2.val 0
      let c := 2 * (val.natAbs : ℤ)
      let pos := decide (0 ≤ val)
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      let cnt := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
                 (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0) +
                 (if p.1.val ≤ w.val && w.val < p.2.val then 1 else 0)
      if cnt == 0 then c * signedPriceInt .cubic pos m 0
      else if cnt == 1 then c * signedPriceInt .cubic pos m 1
      else if cnt == 2 then c * signedPriceInt .cubic pos m 2
      else c * signedPriceInt .cubic pos m 3) =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList.map (fun p =>
        let val := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p
        2 * (val.natAbs : ℤ) * signedPriceInt .cubic (decide (0 ≤ val)) (Bridge.Receiver.BridgeLeaf.Ring.mode p)
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w]))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17_mem p).mp hp
    have hkeep : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hlt]
    rw [hkeep, mask_bool_eq_ear p u, mask_bool_eq_ear p v, mask_bool_eq_ear p w]
    have hcnt : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w]) =
        (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p w).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_three, add_assoc]
    rw [hcnt]
    cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p w <;> rfl
  rw [hmap, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17_sum _ (fun p hp => by simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hp]), Int.cast_sum, Finset.sum_div]
  unfold Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [signed_project_addr .cubic ![u, v, w] p]
  exact combination_charges_eq .cubic a p _

private theorem signedQuarticEntries17_foldl_eq (a : Array (Array ℤ)) (u v w x : Anchor) :
    (((signedQuarticEntries17 a).foldl (fun s (i, j, v0, v1, v2, v3, v4) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0) +
               (if i ≤ x.val && x.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2
           else if c == 3 then v3 else v4)) 0 : ℤ) : ℚ) / signedScale =
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient .quartic (charges a) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project .quartic ![u, v, w, x]) := by
  rw [← Array.foldl_toList, signedQuarticEntries17, Array.toList_map, List.foldl_map]
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.list_foldl_add DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList, zero_add]
  have hmap : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList.map (fun p =>
      let val := (a.getD p.1.val #[]).getD p.2.val 0
      let c := 2 * (val.natAbs : ℤ)
      let pos := decide (0 ≤ val)
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      let cnt := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
                 (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0) +
                 (if p.1.val ≤ w.val && w.val < p.2.val then 1 else 0) +
                 (if p.1.val ≤ x.val && x.val < p.2.val then 1 else 0)
      if cnt == 0 then c * signedPriceInt .quartic pos m 0
      else if cnt == 1 then c * signedPriceInt .quartic pos m 1
      else if cnt == 2 then c * signedPriceInt .quartic pos m 2
      else if cnt == 3 then c * signedPriceInt .quartic pos m 3
      else c * signedPriceInt .quartic pos m 4) =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.toList.map (fun p =>
        let val := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p
        2 * (val.natAbs : ℤ) * signedPriceInt .quartic (decide (0 ≤ val)) (Bridge.Receiver.BridgeLeaf.Ring.mode p)
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w, x]))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17_mem p).mp hp
    have hkeep : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hlt]
    rw [hkeep, mask_bool_eq_ear p u, mask_bool_eq_ear p v, mask_bool_eq_ear p w, mask_bool_eq_ear p x]
    have hcnt : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w, x]) =
        (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p w).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p x).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_four, add_assoc]
    rw [hcnt]
    cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p w <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p x <;> rfl
  rw [hmap, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17_sum _ (fun p hp => by simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hp]), Int.cast_sum, Finset.sum_div]
  unfold Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [signed_project_addr .quartic ![u, v, w, x] p]
  exact combination_charges_eq .quartic a p _

def signedCoeffStatus (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (limit : ℚ) : Bool :=
  decide (∀ s, limit + 1 ≤ Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient k (charges a) s)

@[no_expose] def signedCoeffStatusNative (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (limit : ℚ) : Bool :=
  let thresh := Int.ceil ((limit + 1) * signedScale)
  match k with
  | .gram => Lower.NativeKernel.Simplex.checkSymInt2 17 (signedGramEntries17 a) thresh
  | .cubic => Lower.NativeKernel.Simplex.checkSymInt3 17 (signedCubicEntries17 a) thresh
  | .quartic => Lower.NativeKernel.Simplex.checkSymInt4 17 (signedQuarticEntries17 a) thresh

@[csimp] theorem signedCoeffStatus_eq_native : signedCoeffStatus = signedCoeffStatusNative := by
  funext k a limit
  apply Bool.eq_iff_iff.mpr
  unfold signedCoeffStatus signedCoeffStatusNative
  rw [decide_eq_true_eq]
  have hps : (0 : ℚ) < signedScale := by norm_num [signedScale]
  have hiff : (∀ s, limit + 1 ≤ Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient k (charges a) s) ↔
      (∀ t : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple k, limit + 1 ≤ Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient k (charges a) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project k t)) := by
    constructor
    · intro h t; exact h (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project k t)
    · intro h s; obtain ⟨t, rfl⟩ := signed_sym_surj k s; exact h t
  rw [hiff]
  cases k with
  | gram =>
    dsimp only
    rw [Lower.Classification.NativeBridge.checkSymInt2_iff]
    constructor
    · intro h u v
      have h1 := h (![u, v] : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple .gram)
      rw [← signedGramEntries17_foldl_eq a u v, le_div_iff₀ hps] at h1
      exact Int.ceil_le.mpr h1
    · intro h t
      let t' : Fin 2 → Anchor := t
      have h1 := h (t' 0) (t' 1)
      have heq : (![t' 0, t' 1] : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple .gram) = t := by funext j; fin_cases j <;> rfl
      rw [← heq, ← signedGramEntries17_foldl_eq a (t' 0) (t' 1), le_div_iff₀ hps]
      exact Int.ceil_le.mp h1
  | cubic =>
    dsimp only
    rw [Lower.Classification.NativeBridge.checkSymInt3_iff]
    constructor
    · intro h u v w
      have h1 := h (![u, v, w] : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple .cubic)
      rw [← signedCubicEntries17_foldl_eq a u v w, le_div_iff₀ hps] at h1
      exact Int.ceil_le.mpr h1
    · intro h t
      let t' : Fin 3 → Anchor := t
      have h1 := h (t' 0) (t' 1) (t' 2)
      have heq : (![t' 0, t' 1, t' 2] : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple .cubic) = t := by funext j; fin_cases j <;> rfl
      rw [← heq, ← signedCubicEntries17_foldl_eq a (t' 0) (t' 1) (t' 2), le_div_iff₀ hps]
      exact Int.ceil_le.mp h1
  | quartic =>
    dsimp only
    rw [Lower.Classification.NativeBridge.checkSymInt4_iff]
    constructor
    · intro h u v w x
      have h1 := h (![u, v, w, x] : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple .quartic)
      rw [← signedQuarticEntries17_foldl_eq a u v w x, le_div_iff₀ hps] at h1
      exact Int.ceil_le.mpr h1
    · intro h t
      let t' : Fin 4 → Anchor := t
      have h1 := h (t' 0) (t' 1) (t' 2) (t' 3)
      have heq : (![t' 0, t' 1, t' 2, t' 3] : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Tuple .quartic) = t := by funext j; fin_cases j <;> rfl
      rw [← heq, ← signedQuarticEntries17_foldl_eq a (t' 0) (t' 1) (t' 2) (t' 3), le_div_iff₀ hps]
      exact Int.ceil_le.mp h1

private theorem signedCoeffStatus_sound (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (limit : ℚ)
    (ok : signedCoeffStatus k a limit = true) :
    ∀ s, limit + 1 ≤ Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient k (charges a) s := by
  unfold signedCoeffStatus at ok
  exact of_decide_eq_true ok

/-! ### Fast pure-row verification (`triangles_mem_annulus`, `runSymFlat`, `checkSymInt{2,3}Sweep`) -/

private theorem array_getD_eq {α : Type _} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

private theorem array_getD_replicate {α : Type _} (n : Nat) (v d : α) (i : Nat) (hi : i < n) :
    (Array.replicate n v).getD i d = v := by
  have hi' : i < (Array.replicate n v).size := by simpa using hi
  rw [array_getD_eq _ _ _ hi', Array.getElem_replicate]

private theorem array_getD_push_lt {α : Type _} (a : Array α) (v d : α) (i : Nat) (hi : i < a.size) :
    (a.push v).getD i d = a.getD i d := by
  have hi' : i < (a.push v).size := by rw [Array.size_push]; omega
  rw [array_getD_eq _ _ _ hi', array_getD_eq _ _ _ hi, Array.getElem_push_lt hi]

private theorem array_getD_push_eq {α : Type _} (a : Array α) (v d : α) :
    (a.push v).getD a.size d = v := by
  have hi' : a.size < (a.push v).size := by rw [Array.size_push]; omega
  rw [array_getD_eq _ _ _ hi', Array.getElem_push_eq]

private theorem array_getD_ofFn {α : Type _} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  have hi' : i < (Array.ofFn f).size := by simp [hi]
  rw [array_getD_eq _ _ _ hi', Array.getElem_ofFn]

private theorem row_sortTriple (x y z : Center) :
    row (sortTriple x y z) = {DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source x, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source y, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source z} := by
  unfold sortTriple row
  dsimp only
  simp only [min_def, max_def]
  split_ifs <;> first
    | (exfalso; simp only [Fin.le_def] at *; omega)
    | (ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; done)
    | (ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private theorem source_shellCenter (j : Fin 9) : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source (shellCenter j) = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V j := by
  simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source, shellCenter, j.isLt]

private theorem source_originalOwner (i : Slot) : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source (originalOwner i) = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i := by
  unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source originalOwner
  dsimp only
  split_ifs with h
  · exfalso; omega
  · exact congrArg DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (Fin.ext (by simp))

private theorem outerTriple_mem_annulus (w : Slot → ℕ) (i : Slot) :
    row (outerTriple w i) ∈ annulus w := by
  unfold outerTriple
  split_ifs with hz
  · rw [row_sortTriple, source_originalOwner, source_originalOwner, source_originalOwner]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [outerRow, hz]⟩))
  · rw [row_sortTriple, source_shellCenter, source_originalOwner, source_originalOwner]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [outerRow, hz]⟩))

private theorem innerTriple_mem_annulus (w : Slot → ℕ) (i : Slot) {h : ℕ} (hh : h < w i - 1) :
    row (innerTriple w i h) ∈ annulus w := by
  unfold innerTriple
  dsimp only
  rw [row_sortTriple, source_shellCenter, source_shellCenter, source_originalOwner]
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨h, Finset.mem_range.mpr hh, rfl⟩⟩))

private theorem triangles_mem_annulus (w : Slot → ℕ) (hf : (triangles w).size = 26) (j : Face) :
    row ((graphTable (triangles w)).get j) ∈ annulus w := by
  have hj : j.val < (triangles w).size := by rw [hf]; exact j.isLt
  have hval : (graphTable (triangles w)).get j = (triangles w)[j.val] := by
    unfold graphTable
    change (Vector.ofFn fun i : Fin 26 => (triangles w).getD i.val (0, 0, 0))[j.val] = _
    rw [Vector.getElem_ofFn, array_getD_eq _ _ _ hj]
  rw [hval]
  have hmem : (triangles w)[j.val] ∈
      ((List.finRange 17).map (outerTriple w) ++
        ((List.finRange 17).flatMap fun i => (List.range (w i - 1)).map (innerTriple w i))).mergeSort
      (fun p q => decide (rowKey p ≤ rowKey q)) := by
    simp [triangles]
  have hperm := List.mergeSort_perm ((List.finRange 17).map (outerTriple w) ++
    ((List.finRange 17).flatMap fun i => (List.range (w i - 1)).map (innerTriple w i)))
    (fun p q => decide (rowKey p ≤ rowKey q))
  have hmem' := hperm.mem_iff.mp hmem
  rcases List.mem_append.mp hmem' with h1 | h2
  · obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp h1
    rw [← hi_eq]
    exact outerTriple_mem_annulus w i
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h2
    obtain ⟨h, hh, hh_eq⟩ := List.mem_map.mp hi
    rw [← hh_eq]
    exact innerTriple_mem_annulus w i (List.mem_range.mp hh)

private theorem allRange_eq_true' (n : Nat) (p : Nat → Bool) :
    Lower.NativeKernel.Schur.allRange n p = true ↔ ∀ i : Fin n, p i.val = true := by
  induction n with
  | zero => simp [Lower.NativeKernel.Schur.allRange]
  | succ n ih =>
    simp only [Lower.NativeKernel.Schur.allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ ⟨i, hi⟩
      by_cases hlt : i < n
      · exact h1 ⟨i, hlt⟩
      · have heq : i = n := by omega
        simpa [heq] using h2
    · intro h
      exact ⟨fun ⟨i, hi⟩ => h ⟨i, by omega⟩, h ⟨n, by omega⟩⟩

private theorem tableShapeB_sound' (n : Nat) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table)
    (h : Lower.NativeKernel.Schur.tableShapeB n t = true) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n t := by
  unfold Lower.NativeKernel.Schur.tableShapeB at h
  simp only [Bool.and_eq_true, beq_iff_eq, allRange_eq_true'] at h
  refine ⟨h.1, fun row hmem => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hlt : i < n := by simpa [h.1] using hi
  have hgetD : t.getD i #[] = t.toList[i]'hi := by
    simp only [Array.getElem_toList]
    exact array_getD_eq t i #[] hi
  rw [← hgetD]
  exact h.2 ⟨i, hlt⟩

private theorem wellFormedB_sound' (n : Nat) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table)
    (h : Lower.NativeKernel.Schur.wellFormedB n t = true) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) t) := by
  unfold Lower.NativeKernel.Schur.wellFormedB at h
  simp only [allRange_eq_true', Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun i j => (h i).2 j, fun i => (h i).1⟩

private theorem supportedB_sound' (n boundary : Nat) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table)
    (h : Lower.NativeKernel.Schur.supportedB n boundary t = true) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported boundary (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) t) := by
  unfold Lower.NativeKernel.Schur.supportedB at h
  simp only [allRange_eq_true'] at h
  intro i j hij
  have hij' : (decide (boundary ≤ i.val) || decide (boundary ≤ j.val)) = true := by
    rcases hij with h1 | h1 <;> simp [h1]
  have hi := h i j
  simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView, hij'] using hi

private theorem allRangeFrom_sound' (lo len : Nat) (p : Nat → Bool)
    (h : Lower.NativeKernel.Simplex.allRangeFrom lo len p = true) :
    ∀ k < len, p (lo + k) = true := by
  induction len generalizing lo with
  | zero => intro k hk; omega
  | succ len ih =>
    unfold Lower.NativeKernel.Simplex.allRangeFrom at h
    obtain ⟨hlo, hrest⟩ := Bool.and_eq_true_iff.mp h
    intro k hk
    cases k with
    | zero => simpa using hlo
    | succ k =>
      have hk' := ih (lo + 1) hrest k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk'

private theorem tableOfMatrix_getD {n : Nat} (W : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Matrix n) (i j : Fin n) :
    ((DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix W).getD i.val #[]).getD j.val 0 = W i j := by
  simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using
    congrFun (congrFun (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix W) i) j

private theorem tableShape_tableOfMatrix {n : Nat} (W : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Matrix n) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix W) := by
  refine ⟨by simp [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix], fun row hmem => ?_⟩
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix at hmem
  rw [Array.toList_ofFn] at hmem
  obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hmem
  simp

private theorem table_eq_of_tableView {n : Nat} {a b : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table}
    (ha : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n a) (hb : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n b)
    (heq : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) a = DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) b) :
    a = b := by
  apply Array.ext
  · rw [ha.1, hb.1]
  · intro i hi1 hi2
    have hia : i < n := by rw [← ha.1]; exact hi1
    have hrowa : a[i].size = n := ha.2 (a[i]) (Array.getElem_mem_toList hi1)
    have hrowb : b[i].size = n := hb.2 (b[i]) (Array.getElem_mem_toList hi2)
    apply Array.ext
    · rw [hrowa, hrowb]
    · intro j hj1 hj2
      have hja : j < n := by rw [← hrowa]; exact hj1
      have hget := congrFun (congrFun heq ⟨i, hia⟩) ⟨j, hja⟩
      have hga : (a.getD i #[]).getD j 0 = a[i][j] := by
        rw [array_getD_eq a i #[] hi1, array_getD_eq a[i] j 0 hj1]
      have hgb : (b.getD i #[]).getD j 0 = b[i][j] := by
        rw [array_getD_eq b i #[] hi2, array_getD_eq b[i] j 0 hj2]
      dsimp only [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] at hget
      rw [hga, hgb] at hget
      exact hget

private theorem input_wellFormed (t : Triangles) (c : Vector ℕ 112) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input t c)) := by
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix]
  constructor
  · intro i j
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> omega
  · intro i
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs <;> simp_all

private theorem responseOutput_eq_self (a : Array (Array ℤ))
    (hs : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 69 a)
    (hw : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a))
    (hsup : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported 17 (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a)) :
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.responseOutput a = a := by
  apply table_eq_of_tableView (n := 69) (tableShape_tableOfMatrix _) hs
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix]
  funext i j
  by_cases hbound : 17 ≤ i.val ∨ 17 ≤ j.val
  · rw [hsup i j hbound]
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp1 : (charge p).1.val < 17 := p.1.isLt
    have hp2 : (charge p).2.val < 17 := p.2.isLt
    rcases hbound with hi | hj
    · have hne1 : (charge p).1 ≠ i := fun h => by rw [h] at hp1; omega
      have hne2 : (charge p).2 ≠ i := fun h => by rw [h] at hp2; omega
      simp [hne1, hne2]
    · have hne1 : (charge p).1 ≠ j := fun h => by rw [h] at hp1; omega
      have hne2 : (charge p).2 ≠ j := fun h => by rw [h] at hp2; omega
      simp [hne1, hne2]
  · push Not at hbound
    by_cases hij : i = j
    · subst hij
      rw [hw.2 i]
      unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs <;> simp_all
    · let si : Slot := ⟨i.val, hbound.1⟩
      let sj : Slot := ⟨j.val, hbound.2⟩
      have hne_s : si ≠ sj := fun h => hij (Fin.ext (congrArg (fun x : Slot => x.val) h))
      have hsum : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network charge (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a) i j =
          DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a (si, sj) + DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a (sj, si) := by
        unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network
        have hperm : ∀ p : Slot × Slot,
            (if (charge p).1 ≠ (charge p).2 then
              (if (charge p).1 = i ∧ (charge p).2 = j then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p else 0) +
              (if (charge p).1 = j ∧ (charge p).2 = i then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p else 0)
            else 0) =
            (if p = (si, sj) then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a (si, sj) else 0) +
            (if p = (sj, si) then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a (sj, si) else 0) := by
          intro p
          have hq1 : (charge p).1 = i ↔ p.1 = si := by simp [charge, qNode, si, Fin.ext_iff]
          have hq2 : (charge p).2 = j ↔ p.2 = sj := by simp [charge, qNode, sj, Fin.ext_iff]
          have hq3 : (charge p).1 = j ↔ p.1 = sj := by simp [charge, qNode, sj, Fin.ext_iff]
          have hq4 : (charge p).2 = i ↔ p.2 = si := by simp [charge, qNode, si, Fin.ext_iff]
          have hpeq1 : (p = (si, sj)) ↔ (p.1 = si ∧ p.2 = sj) := Prod.ext_iff
          have hpeq2 : (p = (sj, si)) ↔ (p.1 = sj ∧ p.2 = si) := Prod.ext_iff
          by_cases h1 : p = (si, sj)
          · subst h1
            have hne1 : (charge (si, sj)).1 ≠ (charge (si, sj)).2 := fun h => by
              simp only [charge, qNode] at h
              exact hne_s (Fin.ext (Fin.mk.inj h))
            simp [hne1, hq1, hq2, hq3, hq4, si, sj, hne_s]
          · by_cases h2 : p = (sj, si)
            · subst h2
              have hne2 : (charge (sj, si)).1 ≠ (charge (sj, si)).2 := fun h => by
                simp only [charge, qNode] at h
                exact hne_s (Fin.ext (Fin.mk.inj h).symm)
              simp [hne2, hq1, hq2, hq3, hq4, si, sj, hne_s, Ne.symm hne_s]
            · simp only [hpeq1, hpeq2] at h1 h2
              split_ifs <;> simp_all
        simp_rw [hperm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      by_cases hlt : si < sj
      · have hnot : ¬sj < si := lt_asymm hlt
        simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hlt, hnot, ite_true, ite_false, add_zero]
        rfl
      · have hlt2 : sj < si := lt_of_le_of_ne (not_lt.mp hlt) hne_s.symm
        simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep, hlt, hlt2, ite_true, ite_false, zero_add]
        exact (hw.1 i j).symm

/-! #### Soundness of `EarPureExt.runSymFlat` -/

private def SymFlatInv (n : Nat) (flat : Array Int) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table) : Prop :=
  flat.size = n * n ∧
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n t ∧
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) t) ∧
  ∀ i j : Nat, i < n → j < n → flat.getD (i * n + j) 0 = (t.getD i #[]).getD j 0

private theorem flattenTableAux_inv (n : Nat) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table)
    (ht : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n t)
    (hw : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) t)) :
    SymFlatInv n (Lower.NativeKernel.EarPureExt.flattenTableAux n t 0 (Array.mkEmpty (n * n))) t := by
  have hpush : ∀ (d : Nat) (row : Array Int) (k : Nat) (acc : Array Int),
      n - k = d → k ≤ n →
      (Lower.NativeKernel.EarPureExt.flattenTableAux.pushRow n row k acc).size = acc.size + (n - k) ∧
      (∀ idx < acc.size, (Lower.NativeKernel.EarPureExt.flattenTableAux.pushRow n row k acc).getD idx 0 = acc.getD idx 0) ∧
      (∀ j < n, k ≤ j → (Lower.NativeKernel.EarPureExt.flattenTableAux.pushRow n row k acc).getD (acc.size + (j - k)) 0 = row.getD j 0) := by
    intro d
    induction d with
    | zero =>
      intro row k acc hd hk
      have hk' : k = n := by omega
      unfold Lower.NativeKernel.EarPureExt.flattenTableAux.pushRow
      have hge : ¬(k < n) := by omega
      rw [ite_eq_right hge]
      rw [hk']
      exact ⟨by simp, fun idx _ => rfl, fun j hj hkj => by omega⟩
    | succ d ih =>
      intro row k acc hd hk
      have hlt : k < n := by omega
      unfold Lower.NativeKernel.EarPureExt.flattenTableAux.pushRow
      rw [ite_eq_left hlt]
      obtain ⟨hsz, hpre, hnew⟩ := ih row (k + 1) (acc.push (row.getD k 0)) (by omega) (by omega)
      refine ⟨by rw [hsz, Array.size_push]; omega, fun idx hidx => ?_, fun j hj hkj => ?_⟩
      · have h1 := hpre idx (by rw [Array.size_push]; omega)
        rw [h1, array_getD_push_lt _ _ _ _ hidx]
      · by_cases hjk : j = k
        · subst hjk
          have h1 := hpre acc.size (by rw [Array.size_push]; omega)
          simp only [Nat.sub_self, add_zero]
          rw [h1, array_getD_push_eq]
        · have hk1 : k + 1 ≤ j := by omega
          have h1 := hnew j hj hk1
          have heq : acc.size + (j - k) = (acc.push (row.getD k 0)).size + (j - (k + 1)) := by
            rw [Array.size_push]; omega
          rw [heq, h1]
  have houter : ∀ (d : Nat) (i : Nat) (acc : Array Int),
      n - i = d → i ≤ n → acc.size = i * n →
      (∀ a b : Nat, a < i → b < n → acc.getD (a * n + b) 0 = (t.getD a #[]).getD b 0) →
      SymFlatInv n (Lower.NativeKernel.EarPureExt.flattenTableAux n t i acc) t := by
    intro d
    induction d with
    | zero =>
      intro i acc hd hi hsz hprev
      have hieq : i = n := by omega
      unfold Lower.NativeKernel.EarPureExt.flattenTableAux
      have hge : ¬(i < n) := by omega
      rw [ite_eq_right hge]
      rw [hieq] at hsz hprev
      exact ⟨hsz, ht, hw, hprev⟩
    | succ d ih =>
      intro i acc hd hi hsz hprev
      have hlt : i < n := by omega
      unfold Lower.NativeKernel.EarPureExt.flattenTableAux
      rw [ite_eq_left hlt]
      obtain ⟨hpsz, hppre, hpnew⟩ := hpush (n - 0) (t.getD i #[]) 0 acc rfl (Nat.zero_le n)
      apply ih (i + 1) _ (by omega) (by omega) (by rw [hpsz, hsz, Nat.succ_mul]; omega)
      intro a b ha hb
      by_cases hai : a < i
      · have hidx : a * n + b < acc.size := by
          rw [hsz]
          have := Nat.mul_le_mul_right n (show a + 1 ≤ i by omega)
          rw [Nat.succ_mul] at this
          omega
        rw [hppre _ hidx]
        exact hprev a b hai hb
      · have haeq : a = i := by omega
        subst haeq
        have heq : a * n + b = acc.size + (b - 0) := by rw [hsz]; omega
        rw [heq]
        exact hpnew b hb (Nat.zero_le _)
  exact houter n 0 (Array.mkEmpty (n * n)) (Nat.sub_zero n) (Nat.zero_le n) (by simp) (fun a _ ha => by omega)

private theorem collectSymNzLoop_spec (n p : Nat) (flat : Array Int) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table)
    (hp : p < n) (hinv : SymFlatInv n flat t) :
    let res := Lower.NativeKernel.EarPureExt.collectSymNzLoop n p (p * n) 0 flat (Array.mkEmpty n) 0
    res.1.toList.Pairwise (fun x y => x.1 < y.1) ∧
    (∀ x ∈ res.1.toList, x.1 < n ∧ x.1 ≠ p ∧ x.2 ≠ 0 ∧ x.2 = (t.getD p #[]).getD x.1 0) ∧
    (∀ j < n, j ≠ p → (t.getD p #[]).getD j 0 ≠ 0 → ∃ v, (j, v) ∈ res.1.toList) ∧
    res.2 = Lower.NativeKernel.Schur.rowTotal (t.getD p #[]) n := by
  have hgen : ∀ (d : Nat) (j : Nat) (nz : Array (Nat × Int)) (den : Int),
      n - j = d → j ≤ n →
      nz.toList.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ nz.toList, x.1 < j ∧ x.1 ≠ p ∧ x.2 ≠ 0 ∧ x.2 = (t.getD p #[]).getD x.1 0) →
      (∀ a < j, a ≠ p → (t.getD p #[]).getD a 0 ≠ 0 → (a, (t.getD p #[]).getD a 0) ∈ nz.toList) →
      den = ∑ a ∈ Finset.range j, (t.getD p #[]).getD a 0 →
      let res := Lower.NativeKernel.EarPureExt.collectSymNzLoop n p (p * n) j flat nz den
      res.1.toList.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ res.1.toList, x.1 < n ∧ x.1 ≠ p ∧ x.2 ≠ 0 ∧ x.2 = (t.getD p #[]).getD x.1 0) ∧
      (∀ a < n, a ≠ p → (t.getD p #[]).getD a 0 ≠ 0 → (a, (t.getD p #[]).getD a 0) ∈ res.1.toList) ∧
      res.2 = ∑ a ∈ Finset.range n, (t.getD p #[]).getD a 0 := by
    intro d
    induction d with
    | zero =>
      intro j nz den hd hj hpair hmem1 hmem2 hden
      have hjeq : j = n := by omega
      unfold Lower.NativeKernel.EarPureExt.collectSymNzLoop
      have hge : ¬(j < n) := by omega
      rw [ite_eq_right hge]
      rw [hjeq] at hmem1 hmem2 hden
      exact ⟨hpair, hmem1, hmem2, hden⟩
    | succ d ih =>
      intro j nz den hd hj hpair hmem1 hmem2 hden
      have hlt : j < n := by omega
      unfold Lower.NativeKernel.EarPureExt.collectSymNzLoop
      rw [ite_eq_left hlt]
      dsimp only
      by_cases hjp : (j == p) = true
      · rw [ite_eq_left hjp]
        have hjp' : j = p := beq_iff_eq.mp hjp
        apply ih (j + 1) nz den (by omega) (by omega) hpair
        · intro x hx
          rcases hmem1 x hx with ⟨hx1, hx2, hx3, hx4⟩
          exact ⟨by omega, hx2, hx3, hx4⟩
        · intro a ha hap hanz
          by_cases haj : a = j
          · exact False.elim (hap (haj.trans hjp'))
          · exact hmem2 a (by omega) hap hanz
        · rw [hden, Finset.sum_range_succ]
          have hdiag : (t.getD p #[]).getD j 0 = 0 := by
            rw [hjp']
            simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using hinv.2.2.1.2 ⟨p, hp⟩
          rw [hdiag, add_zero]
      · rw [ite_eq_right hjp]
        have hjp' : j ≠ p := fun h => hjp (beq_iff_eq.mpr h)
        by_cases hv0 : (flat.getD (p * n + j) 0 == 0) = true
        · rw [ite_eq_left hv0]
          have hv : flat.getD (p * n + j) 0 = 0 := beq_iff_eq.mp hv0
          have hv' : (t.getD p #[]).getD j 0 = 0 := by rw [← hinv.2.2.2 p j hp hlt]; exact hv
          apply ih (j + 1) nz den (by omega) (by omega) hpair
          · intro x hx
            rcases hmem1 x hx with ⟨hx1, hx2, hx3, hx4⟩
            exact ⟨by omega, hx2, hx3, hx4⟩
          · intro a ha hap hanz
            by_cases haj : a = j
            · subst haj; exact False.elim (hanz hv')
            · exact hmem2 a (by omega) hap hanz
          · rw [hden, Finset.sum_range_succ, hv', add_zero]
        · rw [ite_eq_right hv0]
          have hv_ne : flat.getD (p * n + j) 0 ≠ 0 := fun h => hv0 (beq_iff_eq.mpr h)
          have hv_eq : flat.getD (p * n + j) 0 = (t.getD p #[]).getD j 0 := hinv.2.2.2 p j hp hlt
          apply ih (j + 1) _ _ (by omega) (by omega)
          · rw [Array.toList_push, List.pairwise_append]
            refine ⟨hpair, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            simp only [List.mem_singleton] at hy; subst hy
            exact (hmem1 x hx).1
          · intro x hx
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · rcases hmem1 x hx with ⟨hx1, hx2, hx3, hx4⟩
              exact ⟨by omega, hx2, hx3, hx4⟩
            · exact ⟨by omega, hjp', hv_ne, hv_eq⟩
          · intro a ha hap hanz
            rw [Array.toList_push, List.mem_append, List.mem_singleton]
            by_cases haj : a = j
            · subst haj; exact Or.inr (by rw [hv_eq])
            · exact Or.inl (hmem2 a (by omega) hap hanz)
          · rw [hden, Finset.sum_range_succ, hv_eq]
  obtain ⟨h1, h2, h3, h4⟩ := hgen n 0 (Array.mkEmpty n) 0 (Nat.sub_zero n) (Nat.zero_le n) List.Pairwise.nil
    (fun x hx => by simp at hx) (fun a ha => by omega) (by simp)
  have hrowTot : Lower.NativeKernel.Schur.rowTotal (t.getD p #[]) n =
      ∑ a ∈ Finset.range n, (t.getD p #[]).getD a 0 := by
    unfold Lower.NativeKernel.Schur.rowTotal
    have aux : ∀ k, Lower.NativeKernel.Schur.rowTotalAux (t.getD p #[]) k =
        ∑ a ∈ Finset.range k, (t.getD p #[]).getD a 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Lower.NativeKernel.Schur.rowTotalAux, ih, Finset.sum_range_succ]
    exact aux n
  exact ⟨h1, h2, fun j hj hjp hnz => ⟨_, h3 j hj hjp hnz⟩, h4.trans hrowTot.symm⟩

private theorem flat_getD_set! (f : Array Int) (idx k : Nat) (val : Int) (hk : k < f.size) :
    (f.set! k val).getD idx 0 = if idx = k then val else f.getD idx 0 := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hik : k = idx
  · subst hik; rw [ite_eq_left rfl, ite_eq_left hk, Option.getD_some, ite_eq_left rfl]
  · rw [ite_eq_right hik, ← Array.getD_eq_getD_getElem?, ite_eq_right (Ne.symm hik)]

private theorem flat_idx_lt {n i j : Nat} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  have := Nat.mul_le_mul_right n (show i + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  omega

private theorem flat_idx_inj {n i1 j1 i2 j2 : Nat} (hj1 : j1 < n) (hj2 : j2 < n) :
    i1 * n + j1 = i2 * n + j2 ↔ (i1 = i2 ∧ j1 = j2) := by
  constructor
  · intro h
    have h1 := congrArg (· / n) h
    have h2 := congrArg (· % n) h
    have hn : 0 < n := by omega
    rw [Nat.mul_comm i1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj1, add_zero,
        Nat.mul_comm i2 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj2, add_zero] at h1
    rw [Nat.mul_comm i1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1,
        Nat.mul_comm i2 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem localStep_getD {n : Nat} (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table) (p : Nat) (den : Int)
    (hp : p < n) (i j : Nat) (hi : i < n) (hj : j < n) :
    ((Lower.NativeKernel.Schur.localStep n t p den).getD i #[]).getD j 0 =
      if i = p ∨ j = p ∨ i = j then 0
      else (t.getD i #[]).getD j 0 + (t.getD i #[]).getD p 0 * (t.getD p #[]).getD j 0 / den := by
  unfold Lower.NativeKernel.Schur.localStep
  rw [array_getD_ofFn _ _ i hi]
  by_cases hip : i = p
  · subst hip; simp [hj]
  · simp only [hip, beq_iff_eq, ite_false]
    by_cases hcond : ((t.getD i #[]).size == n && (t.getD i #[]).getD p 0 == 0 && (t.getD i #[]).getD i 0 == 0) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hw0 : (t.getD i #[]).getD p 0 = 0 := hcond.1.2
      have hd0 : (t.getD i #[]).getD i 0 = 0 := hcond.2
      by_cases hjp : j = p
      · subst hjp; rw [ite_eq_left (Or.inr (Or.inl rfl))]; exact hw0
      · by_cases hij : i = j
        · subst hij; rw [ite_eq_left (Or.inr (Or.inr rfl))]; exact hd0
        · simp only [hjp, hij, or_self, ite_false]
          rw [hw0, Int.zero_mul, Int.zero_ediv, add_zero]
    · rw [ite_eq_right hcond, array_getD_ofFn _ _ j hj]
      by_cases hjp : j = p
      · subst hjp; simp
      · by_cases hij : i = j
        · subst hij; simp
        · simp only [Bool.or_eq_true, beq_iff_eq, hjp, hij, or_self, ite_false]
          by_cases ho : (t.getD p #[]).getD j 0 = 0
          · rw [ite_eq_left ho, ho, Int.mul_zero, Int.zero_ediv, add_zero]
          · rw [ite_eq_right ho]

private theorem localStep_wellFormed {n : Nat} (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table) (p : Fin n) (den : Int) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) t) →
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n (Lower.NativeKernel.Schur.localStep n t p.val den) ∧
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n)
      (Lower.NativeKernel.Schur.localStep n t p.val den)) := by
  intro hw
  refine ⟨⟨by unfold Lower.NativeKernel.Schur.localStep; simp, fun row hmem => ?_⟩, ⟨fun i j => ?_, fun i => ?_⟩⟩
  · unfold Lower.NativeKernel.Schur.localStep at hmem
    rw [Array.toList_ofFn] at hmem
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hmem
    dsimp only
    by_cases hip : i.val = p.val
    · rw [ite_eq_left (by simp [hip])]; simp
    · rw [ite_eq_right (by simp [hip])]
      by_cases hcond : ((t.getD i.val #[]).size == n && (t.getD i.val #[]).getD p.val 0 == 0 && (t.getD i.val #[]).getD i.val 0 == 0) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.1
      · rw [ite_eq_right hcond]; simp
  · unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView
    rw [localStep_getD t p.val den p.isLt i.val j.val i.isLt j.isLt,
        localStep_getD t p.val den p.isLt j.val i.val j.isLt i.isLt]
    by_cases hij : i.val = p.val ∨ j.val = p.val ∨ i.val = j.val
    · have hji : j.val = p.val ∨ i.val = p.val ∨ j.val = i.val := by rcases hij with h | h | h <;> tauto
      rw [ite_eq_left hij, ite_eq_left hji]
    · have hji : ¬(j.val = p.val ∨ i.val = p.val ∨ j.val = i.val) := fun h => hij (by rcases h with h | h | h <;> tauto)
      rw [ite_eq_right hij, ite_eq_right hji]
      have hs1 : (t.getD i.val #[]).getD j.val 0 = (t.getD j.val #[]).getD i.val 0 := hw.1 i j
      have hs2 : (t.getD i.val #[]).getD p.val 0 = (t.getD p.val #[]).getD i.val 0 := hw.1 i p
      have hs3 : (t.getD p.val #[]).getD j.val 0 = (t.getD j.val #[]).getD p.val 0 := hw.1 p j
      rw [hs1, hs2, hs3, Int.mul_comm]
  · unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView
    rw [localStep_getD t p.val den p.isLt i.val i.val i.isLt i.isLt]
    simp

private theorem schurSymStep_eq (n p : Nat) (den : Int) (flat : Array Int) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table)
    (hp : p < n) (hinv : SymFlatInv n flat t) :
    let pair := Lower.NativeKernel.EarPureExt.collectSymNzLoop n p (p * n) 0 flat (Array.mkEmpty n) 0
    let flat1 := Lower.NativeKernel.EarPureExt.schurSymOuterLoop n den pair.1 0 flat
    let flat2 := Lower.NativeKernel.EarPureExt.zeroSymPivotLoop n p (p * n) pair.1 0 flat1
    SymFlatInv n flat2 (Lower.NativeKernel.Schur.localStep n t p den) := by
  dsimp only
  set pair := Lower.NativeKernel.EarPureExt.collectSymNzLoop n p (p * n) 0 flat (Array.mkEmpty n) 0
  set nz := pair.1
  obtain ⟨hpair, hmem1, hmem2, _⟩ := collectSymNzLoop_spec n p flat t hp hinv
  obtain ⟨hshape_step, hwf_step⟩ := localStep_wellFormed t ⟨p, hp⟩ den hinv.2.2.1
  let inTail (u b : Nat) : Prop := ∃ k, b ≤ k ∧ k < nz.size ∧ (nz.getD k (0, 0)).1 = u
  have hinTail_uniq : ∀ (k1 k2 : Nat), k1 < nz.size → k2 < nz.size →
      (nz.getD k1 (0, 0)).1 = (nz.getD k2 (0, 0)).1 → k1 = k2 := by
    intro k1 k2 hk1 hk2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt_idx := List.pairwise_iff_getElem.mp hpair k1 k2 (by rw [Array.length_toList]; exact hk1) (by rw [Array.length_toList]; exact hk2) h
      rw [Array.getElem_toList, Array.getElem_toList] at hlt_idx
      rw [array_getD_eq nz k1 (0, 0) hk1, array_getD_eq nz k2 (0, 0) hk2] at heq
      exact absurd heq (Nat.ne_of_lt hlt_idx)
    · have hlt_idx := List.pairwise_iff_getElem.mp hpair k2 k1 (by rw [Array.length_toList]; exact hk2) (by rw [Array.length_toList]; exact hk1) h
      rw [Array.getElem_toList, Array.getElem_toList] at hlt_idx
      rw [array_getD_eq nz k1 (0, 0) hk1, array_getD_eq nz k2 (0, 0) hk2] at heq
      exact absurd heq.symm (Nat.ne_of_lt hlt_idx)
  have hnz_get : ∀ k (hk : k < nz.size),
      (nz.getD k (0, 0)).1 < n ∧ (nz.getD k (0, 0)).1 ≠ p ∧
      (nz.getD k (0, 0)).2 = (t.getD p #[]).getD (nz.getD k (0, 0)).1 0 := by
    intro k hk
    have hm : nz.getD k (0, 0) ∈ nz.toList := by
      have : nz.getD k (0, 0) = nz[k] := array_getD_eq nz k (0, 0) hk
      exact this ▸ Array.getElem_mem_toList hk
    obtain ⟨h1, h2, _, h4⟩ := hmem1 _ hm
    exact ⟨h1, h2, h4⟩
  have hinTail_val : ∀ u b, inTail u b → u < n ∧ u ≠ p ∧ (t.getD p #[]).getD u 0 ≠ 0 := by
    rintro u b ⟨k, _, hk, rfl⟩
    have hm : nz.getD k (0, 0) ∈ nz.toList := by
      have : nz.getD k (0, 0) = nz[k] := array_getD_eq nz k (0, 0) hk
      exact this ▸ Array.getElem_mem_toList hk
    obtain ⟨h1, h2, h3, h4⟩ := hmem1 _ hm
    exact ⟨h1, h2, by rw [← h4]; exact h3⟩
  have hinner : ∀ (d : Nat) (a b : Nat) (f : Array Int),
      nz.size - b = d → a + 1 < nz.size → a < b → b ≤ nz.size → f.size = n * n →
      (∀ i j : Nat, i < n → j < n → f.getD (i * n + j) 0 = f.getD (j * n + i) 0) →
      let pa := nz.getD a (0, 0)
      (Lower.NativeKernel.EarPureExt.schurSymInnerLoop n den nz pa.1 pa.2 b f).size = n * n ∧
      ∀ i j : Nat, i < n → j < n →
        (Lower.NativeKernel.EarPureExt.schurSymInnerLoop n den nz pa.1 pa.2 b f).getD (i * n + j) 0 =
          f.getD (i * n + j) 0 +
            if (i = pa.1 ∧ inTail j b) ∨ (j = pa.1 ∧ inTail i b) then
              (t.getD p #[]).getD i 0 * (t.getD p #[]).getD j 0 / den
            else 0 := by
    intro d
    induction d with
    | zero =>
      intro a b f hd ha hab hb hfsize _ pa
      have hbe : b = nz.size := by omega
      unfold Lower.NativeKernel.EarPureExt.schurSymInnerLoop
      have hge : ¬(b < nz.size) := by omega
      rw [ite_eq_right hge]
      rw [hbe]
      refine ⟨hfsize, fun i j _ _ => ?_⟩
      have hno : ¬((i = pa.1 ∧ inTail j nz.size) ∨ (j = pa.1 ∧ inTail i nz.size)) := by
        rintro (⟨_, ⟨k, hk1, hk2, _⟩⟩ | ⟨_, ⟨k, hk1, hk2, _⟩⟩) <;> omega
      rw [ite_eq_right hno, add_zero]
    | succ d ih =>
      intro a b f hd ha hab hb hfsize hfsym pa
      have hlt : b < nz.size := by omega
      unfold Lower.NativeKernel.EarPureExt.schurSymInnerLoop
      rw [ite_eq_left hlt]
      dsimp only
      obtain ⟨hpa_lt, _, hpa_val⟩ := hnz_get a (by omega)
      obtain ⟨hpb_lt, _, hpb_val⟩ := hnz_get b hlt
      have hpa_pb_lt : pa.1 < (nz.getD b (0, 0)).1 := by
        have hlt_idx := List.pairwise_iff_getElem.mp hpair a b
          (by rw [Array.length_toList]; exact Nat.lt_trans hab hlt)
          (by rw [Array.length_toList]; exact hlt) hab
        rw [Array.getElem_toList, Array.getElem_toList] at hlt_idx
        have ha_eq : pa = nz[a] := array_getD_eq nz a (0, 0) (Nat.lt_trans hab hlt)
        have hb_eq : nz.getD b (0, 0) = nz[b] := array_getD_eq nz b (0, 0) hlt
        rw [ha_eq, hb_eq]
        exact hlt_idx
      have hidx1 : pa.1 * n + (nz.getD b (0, 0)).1 < f.size := by rw [hfsize]; exact flat_idx_lt hpa_lt hpb_lt
      have hidx2 : (nz.getD b (0, 0)).1 * n + pa.1 < f.size := by rw [hfsize]; exact flat_idx_lt hpb_lt hpa_lt
      have hsz2 : ∀ x y : Int,
          ((f.set! (pa.1 * n + (nz.getD b (0, 0)).1) x).set! ((nz.getD b (0, 0)).1 * n + pa.1) y).size = n * n :=
        fun x y => by rw [Array.size_set!, Array.size_set!, hfsize]
      have hnot_b0 : (nz.getD b (0, 0)).1 ≠ pa.1 := ne_of_gt hpa_pb_lt
      have hfsym2 : ∀ i j : Nat, i < n → j < n →
          ((f.set! (pa.1 * n + (nz.getD b (0, 0)).1) (f.getD (pa.1 * n + (nz.getD b (0, 0)).1) 0 + pa.2 * (nz.getD b (0, 0)).2 / den)).set!
            ((nz.getD b (0, 0)).1 * n + pa.1) (f.getD (pa.1 * n + (nz.getD b (0, 0)).1) 0 + pa.2 * (nz.getD b (0, 0)).2 / den)).getD (i * n + j) 0 =
          ((f.set! (pa.1 * n + (nz.getD b (0, 0)).1) (f.getD (pa.1 * n + (nz.getD b (0, 0)).1) 0 + pa.2 * (nz.getD b (0, 0)).2 / den)).set!
            ((nz.getD b (0, 0)).1 * n + pa.1) (f.getD (pa.1 * n + (nz.getD b (0, 0)).1) 0 + pa.2 * (nz.getD b (0, 0)).2 / den)).getD (j * n + i) 0 := by
        intro i j hi hj
        have hidx2_gen : ∀ v : Int, (nz.getD b (0, 0)).1 * n + pa.1 < (f.set! (pa.1 * n + (nz.getD b (0, 0)).1) v).size :=
          fun _ => by rw [Array.size_set!]; exact hidx2
        rw [flat_getD_set! _ (i * n + j) ((nz.getD b (0, 0)).1 * n + pa.1) _ (hidx2_gen _),
            flat_getD_set! f (i * n + j) (pa.1 * n + (nz.getD b (0, 0)).1) _ hidx1,
            flat_getD_set! _ (j * n + i) ((nz.getD b (0, 0)).1 * n + pa.1) _ (hidx2_gen _),
            flat_getD_set! f (j * n + i) (pa.1 * n + (nz.getD b (0, 0)).1) _ hidx1]
        simp only [flat_idx_inj hj hpb_lt, flat_idx_inj hj (show pa.1 < n from hpa_lt),
                   flat_idx_inj hi hpb_lt, flat_idx_inj hi (show pa.1 < n from hpa_lt)]
        by_cases h1 : i = (nz.getD b (0, 0)).1 ∧ j = pa.1
        · have h1s : j = pa.1 ∧ i = (nz.getD b (0, 0)).1 := ⟨h1.2, h1.1⟩
          have h1no : ¬(j = (nz.getD b (0, 0)).1 ∧ i = pa.1) := fun hx => hnot_b0 (h1.1.symm.trans hx.2)
          rw [ite_eq_left h1, ite_eq_right h1no, ite_eq_left h1s]
        · by_cases h2 : i = pa.1 ∧ j = (nz.getD b (0, 0)).1
          · have h2s : j = (nz.getD b (0, 0)).1 ∧ i = pa.1 := ⟨h2.2, h2.1⟩
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2s]
          · have h1s : ¬(j = (nz.getD b (0, 0)).1 ∧ i = pa.1) := fun hx => h2 ⟨hx.2, hx.1⟩
            have h2s : ¬(j = pa.1 ∧ i = (nz.getD b (0, 0)).1) := fun hx => h1 ⟨hx.2, hx.1⟩
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1s, ite_eq_right h2s, hfsym i j hi hj]
      obtain ⟨ih1, ih2⟩ := ih a (b + 1) _ (by omega) ha (by omega) hlt (hsz2 _ _) hfsym2
      refine ⟨ih1, fun i j hi hj => ?_⟩
      rw [ih2 i j hi hj]
      rw [flat_getD_set! _ (i * n + j) ((nz.getD b (0, 0)).1 * n + pa.1) _ (by rw [Array.size_set!]; exact hidx2)]
      rw [flat_getD_set! f (i * n + j) (pa.1 * n + (nz.getD b (0, 0)).1) _ hidx1]
      simp only [flat_idx_inj hj hpb_lt, flat_idx_inj hj (show pa.1 < n from hpa_lt)]
      have hnot_b1 : ¬inTail pa.1 (b + 1) := by
        rintro ⟨k, hk1, hk2, heq⟩; exact absurd (hinTail_uniq a k (by omega) hk2 heq.symm) (by omega)
      have heq_now : ((i = (nz.getD b (0, 0)).1 ∧ j = pa.1) ∨ (i = pa.1 ∧ j = (nz.getD b (0, 0)).1)) →
          ¬((i = pa.1 ∧ inTail j (b + 1)) ∨ (j = pa.1 ∧ inTail i (b + 1))) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨_, ⟨k, hk1, hk2, hk3⟩⟩ | ⟨_, ⟨k, hk1, hk2, hk3⟩⟩)
        · exact hnot_b1 ⟨k, hk1, hk2, hk3⟩
        · have := hinTail_uniq b k hlt hk2 hk3.symm; omega
        · have := hinTail_uniq b k hlt hk2 hk3.symm; omega
        · exact hnot_b1 ⟨k, hk1, hk2, hk3⟩
      have hsplit : ((i = pa.1 ∧ inTail j b) ∨ (j = pa.1 ∧ inTail i b)) ↔
          (((i = (nz.getD b (0, 0)).1 ∧ j = pa.1) ∨ (i = pa.1 ∧ j = (nz.getD b (0, 0)).1)) ∨
           ((i = pa.1 ∧ inTail j (b + 1)) ∨ (j = pa.1 ∧ inTail i (b + 1)))) := by
        have htail_step : ∀ u, inTail u b ↔ (u = (nz.getD b (0, 0)).1 ∨ inTail u (b + 1)) := by
          intro u; constructor
          · rintro ⟨k, hk1, hk2, hk3⟩
            by_cases hkb : k = b
            · left; rw [← hkb, hk3]
            · right; exact ⟨k, by omega, hk2, hk3⟩
          · rintro (rfl | ⟨k, hk1, hk2, hk3⟩)
            · exact ⟨b, le_rfl, hlt, rfl⟩
            · exact ⟨k, by omega, hk2, hk3⟩
        rw [htail_step j, htail_step i]
        constructor
        · rintro (⟨hi1, hj0 | hj⟩ | ⟨hj1, hi0 | hi⟩)
          · exact Or.inl (Or.inr ⟨hi1, hj0⟩)
          · exact Or.inr (Or.inl ⟨hi1, hj⟩)
          · exact Or.inl (Or.inl ⟨hi0, hj1⟩)
          · exact Or.inr (Or.inr ⟨hj1, hi⟩)
        · rintro ((⟨hi0, hj1⟩ | ⟨hi1, hj0⟩) | (⟨hi1, hj⟩ | ⟨hj1, hi⟩))
          · exact Or.inr ⟨hj1, Or.inl hi0⟩
          · exact Or.inl ⟨hi1, Or.inl hj0⟩
          · exact Or.inl ⟨hi1, Or.inr hj⟩
          · exact Or.inr ⟨hj1, Or.inr hi⟩
      by_cases hhit : (i = (nz.getD b (0, 0)).1 ∧ j = pa.1) ∨ (i = pa.1 ∧ j = (nz.getD b (0, 0)).1)
      · have hn := heq_now hhit
        have h1 : (i = pa.1 ∧ inTail j b) ∨ (j = pa.1 ∧ inTail i b) := hsplit.mpr (Or.inl hhit)
        rw [ite_eq_left h1, ite_eq_right hn, add_zero]
        rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_left ⟨rfl, rfl⟩, hfsym pa.1 (nz.getD b (0, 0)).1 hpa_lt hpb_lt, hpa_val, hpb_val, Int.mul_comm]
        · rw [ite_eq_right (fun h => hnot_b0 h.1.symm), ite_eq_left ⟨rfl, rfl⟩, hpa_val, hpb_val]
      · have h2 : ((i = pa.1 ∧ inTail j b) ∨ (j = pa.1 ∧ inTail i b)) ↔
            ((i = pa.1 ∧ inTail j (b + 1)) ∨ (j = pa.1 ∧ inTail i (b + 1))) := by
          constructor
          · intro hs
            rcases hsplit.mp hs with hl | hr
            · exact False.elim (hhit hl)
            · exact hr
          · intro hr; exact hsplit.mpr (Or.inr hr)
        have h2a : ¬(i = (nz.getD b (0, 0)).1 ∧ j = pa.1) := fun h => hhit (Or.inl h)
        have h2b : ¬(i = pa.1 ∧ j = (nz.getD b (0, 0)).1) := fun h => hhit (Or.inr h)
        rw [ite_eq_right h2a, ite_eq_right h2b]
        simp only [h2]
        rfl
  have houter_base : ∀ (a : Nat) (f : Array Int), ¬(a + 1 < nz.size) → f.size = n * n →
      f.size = n * n ∧
      ∀ i j : Nat, i < n → j < n →
        f.getD (i * n + j) 0 =
          f.getD (i * n + j) 0 +
            if i ≠ j ∧ inTail i a ∧ inTail j a then
              (t.getD p #[]).getD i 0 * (t.getD p #[]).getD j 0 / den
            else 0 := by
    intro a f hge hfsize
    refine ⟨hfsize, fun i j _ _ => ?_⟩
    have hno : ¬(i ≠ j ∧ inTail i a ∧ inTail j a) := by
      rintro ⟨hne, ⟨k1, hk1, hk1s, heq1'⟩, ⟨k2, hk2, hk2s, heq2'⟩⟩
      have heq1 : k1 = a := by omega
      have heq2 : k2 = a := by omega
      subst heq1; subst heq2
      exact hne (heq1'.symm.trans heq2')
    rw [ite_eq_right hno, add_zero]
  have houter : ∀ (d : Nat) (a : Nat) (f : Array Int),
      nz.size - a = d → a ≤ nz.size → f.size = n * n →
      (∀ i j : Nat, i < n → j < n → f.getD (i * n + j) 0 = f.getD (j * n + i) 0) →
      (Lower.NativeKernel.EarPureExt.schurSymOuterLoop n den nz a f).size = n * n ∧
      ∀ i j : Nat, i < n → j < n →
        (Lower.NativeKernel.EarPureExt.schurSymOuterLoop n den nz a f).getD (i * n + j) 0 =
          f.getD (i * n + j) 0 +
            if i ≠ j ∧ inTail i a ∧ inTail j a then
              (t.getD p #[]).getD i 0 * (t.getD p #[]).getD j 0 / den
            else 0 := by
    intro d
    induction d with
    | zero =>
      intro a f hd ha hfsize _
      have hge : ¬(a + 1 < nz.size) := by omega
      unfold Lower.NativeKernel.EarPureExt.schurSymOuterLoop
      rw [ite_eq_right hge]
      exact houter_base a f hge hfsize
    | succ d ih =>
      intro a f hd ha hfsize hfsym
      unfold Lower.NativeKernel.EarPureExt.schurSymOuterLoop
      by_cases hlt : a + 1 < nz.size
      · rw [ite_eq_left hlt]
        obtain ⟨hszi, hgeti⟩ := hinner (nz.size - (a + 1)) a (a + 1) f rfl hlt (Nat.lt_succ_self a) (Nat.le_of_lt hlt) hfsize hfsym
        have hfsym' : ∀ i j : Nat, i < n → j < n →
            (Lower.NativeKernel.EarPureExt.schurSymInnerLoop n den nz (nz.getD a (0, 0)).1 (nz.getD a (0, 0)).2 (a + 1) f).getD (i * n + j) 0 =
            (Lower.NativeKernel.EarPureExt.schurSymInnerLoop n den nz (nz.getD a (0, 0)).1 (nz.getD a (0, 0)).2 (a + 1) f).getD (j * n + i) 0 := by
          intro i j hi hj
          rw [hgeti i j hi hj, hgeti j i hj hi, hfsym i j hi hj]
          have hsym_t : (t.getD p #[]).getD i 0 * (t.getD p #[]).getD j 0 =
              (t.getD p #[]).getD j 0 * (t.getD p #[]).getD i 0 := Int.mul_comm _ _
          have hcond_sym : ((i = (nz.getD a (0, 0)).1 ∧ inTail j (a + 1)) ∨ (j = (nz.getD a (0, 0)).1 ∧ inTail i (a + 1))) ↔
              ((j = (nz.getD a (0, 0)).1 ∧ inTail i (a + 1)) ∨ (i = (nz.getD a (0, 0)).1 ∧ inTail j (a + 1))) := or_comm
          simp only [hsym_t, hcond_sym]
        obtain ⟨hszo, hgeto⟩ := ih (a + 1) _ (by omega) (by omega) hszi hfsym'
        refine ⟨hszo, fun i j hi hj => ?_⟩
        rw [hgeto i j hi hj, hgeti i j hi hj]
        set pa := nz.getD a (0, 0)
        have huniq_a : ∀ u, inTail u a ↔ (u = pa.1 ∨ inTail u (a + 1)) := by
          intro u; constructor
          · rintro ⟨k, hk1, hk2, hk3⟩
            by_cases hka : k = a
            · left; rw [← hk3, hka]
            · right; exact ⟨k, by omega, hk2, hk3⟩
          · rintro (rfl | ⟨k, hk1, hk2, hk3⟩)
            · exact ⟨a, le_rfl, by omega, rfl⟩
            · exact ⟨k, by omega, hk2, hk3⟩
        have hnot_tail : ¬inTail pa.1 (a + 1) := by
          rintro ⟨k, hk1, hk2, hk3⟩
          exact absurd (hinTail_uniq a k (by omega) hk2 hk3.symm) (by omega)
        have hsplit_cond : (i ≠ j ∧ inTail i a ∧ inTail j a) ↔
            (((i = pa.1 ∧ inTail j (a + 1)) ∨ (j = pa.1 ∧ inTail i (a + 1))) ∨
             (i ≠ j ∧ inTail i (a + 1) ∧ inTail j (a + 1))) := by
          rw [huniq_a i, huniq_a j]
          constructor
          · rintro ⟨hne, hi1 | hi2, hj1 | hj2⟩
            · exact False.elim (hne (hi1.trans hj1.symm))
            · exact Or.inl (Or.inl ⟨hi1, hj2⟩)
            · exact Or.inl (Or.inr ⟨hj1, hi2⟩)
            · exact Or.inr ⟨hne, hi2, hj2⟩
          · rintro ((⟨rfl, hj2⟩ | ⟨rfl, hi2⟩) | ⟨hne, hi2, hj2⟩)
            · refine ⟨fun heq => hnot_tail (heq ▸ hj2), Or.inl rfl, Or.inr hj2⟩
            · refine ⟨fun heq => hnot_tail (heq.symm ▸ hi2), Or.inr hi2, Or.inl rfl⟩
            · exact ⟨hne, Or.inr hi2, Or.inr hj2⟩
        have hdisj : ¬(((i = pa.1 ∧ inTail j (a + 1)) ∨ (j = pa.1 ∧ inTail i (a + 1))) ∧
            (i ≠ j ∧ inTail i (a + 1) ∧ inTail j (a + 1))) := by
          rintro ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, ⟨_, hia, hja⟩⟩ <;> exact hnot_tail ‹_›
        by_cases h1 : (i = pa.1 ∧ inTail j (a + 1)) ∨ (j = pa.1 ∧ inTail i (a + 1))
        · have h2 : ¬(i ≠ j ∧ inTail i (a + 1) ∧ inTail j (a + 1)) := fun h => hdisj ⟨h1, h⟩
          have h3 : i ≠ j ∧ inTail i a ∧ inTail j a := hsplit_cond.mpr (Or.inl h1)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, add_zero]
        · by_cases h2 : i ≠ j ∧ inTail i (a + 1) ∧ inTail j (a + 1)
          · have h3 : i ≠ j ∧ inTail i a ∧ inTail j a := hsplit_cond.mpr (Or.inr h2)
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, add_zero]
          · have h3 : ¬(i ≠ j ∧ inTail i a ∧ inTail j a) := fun h => by
              rcases hsplit_cond.mp h with hq | hr
              · exact h1 hq
              · exact h2 hr
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]
      · rw [ite_eq_right hlt]
        exact houter_base a f hlt hfsize
  have hzero : ∀ (d : Nat) (k : Nat) (f : Array Int),
      nz.size - k = d → k ≤ nz.size → f.size = n * n →
      (Lower.NativeKernel.EarPureExt.zeroSymPivotLoop n p (p * n) nz k f).size = n * n ∧
      ∀ i j : Nat, i < n → j < n →
        (Lower.NativeKernel.EarPureExt.zeroSymPivotLoop n p (p * n) nz k f).getD (i * n + j) 0 =
          if (i = p ∧ inTail j k) ∨ (j = p ∧ inTail i k) then 0 else f.getD (i * n + j) 0 := by
    intro d
    induction d with
    | zero =>
      intro k f hd hk hfsize
      have hke : k = nz.size := by omega
      subst hke
      unfold Lower.NativeKernel.EarPureExt.zeroSymPivotLoop
      have hge : ¬(nz.size < nz.size) := Nat.lt_irrefl _
      rw [ite_eq_right hge]
      refine ⟨hfsize, fun i j _ _ => ?_⟩
      have hno : ¬((i = p ∧ inTail j nz.size) ∨ (j = p ∧ inTail i nz.size)) := by
        rintro (⟨_, ⟨k, hk1, hk2, _⟩⟩ | ⟨_, ⟨k, hk1, hk2, _⟩⟩) <;> omega
      rw [ite_eq_right hno]
    | succ d ih =>
      intro k f hd hk hfsize
      have hlt : k < nz.size := by omega
      unfold Lower.NativeKernel.EarPureExt.zeroSymPivotLoop
      rw [ite_eq_left hlt]
      dsimp only
      obtain ⟨hj_lt, hj_nep, _⟩ := hnz_get k hlt
      have hidx1 : p * n + (nz.getD k (0, 0)).1 < f.size := by rw [hfsize]; exact flat_idx_lt hp hj_lt
      have hidx2 : (nz.getD k (0, 0)).1 * n + p < (f.set! (p * n + (nz.getD k (0, 0)).1) 0).size := by
        rw [Array.size_set!, hfsize]; exact flat_idx_lt hj_lt hp
      have hsz2 : ((f.set! (p * n + (nz.getD k (0, 0)).1) 0).set! ((nz.getD k (0, 0)).1 * n + p) 0).size = n * n := by
        rw [Array.size_set!, Array.size_set!, hfsize]
      obtain ⟨ih1, ih2⟩ := ih (k + 1) _ (by omega) hlt hsz2
      refine ⟨ih1, fun i j hi hj => ?_⟩
      rw [ih2 i j hi hj]
      rw [flat_getD_set! _ (i * n + j) ((nz.getD k (0, 0)).1 * n + p) 0 hidx2]
      rw [flat_getD_set! f (i * n + j) (p * n + (nz.getD k (0, 0)).1) 0 hidx1]
      simp only [flat_idx_inj hj hp, flat_idx_inj hj hj_lt]
      have hstep_tail : ∀ u, inTail u k ↔ (u = (nz.getD k (0, 0)).1 ∨ inTail u (k + 1)) := by
        intro u; constructor
        · rintro ⟨m, hm1, hm2, hm3⟩
          by_cases hmk : m = k
          · left; rw [← hmk, hm3]
          · right; exact ⟨m, by omega, hm2, hm3⟩
        · rintro (rfl | ⟨m, hm1, hm2, hm3⟩)
          · exact ⟨k, le_rfl, hlt, rfl⟩
          · exact ⟨m, by omega, hm2, hm3⟩
      rw [hstep_tail j, hstep_tail i]
      by_cases h1 : i = (nz.getD k (0, 0)).1 ∧ j = p
      · rw [ite_eq_left h1, ite_self, ite_eq_left (Or.inr ⟨h1.2, Or.inl h1.1⟩)]
      · by_cases h2 : i = p ∧ j = (nz.getD k (0, 0)).1
        · rw [ite_eq_right h1, ite_eq_left h2, ite_self, ite_eq_left (Or.inl ⟨h2.1, Or.inl h2.2⟩)]
        · rw [ite_eq_right h1, ite_eq_right h2]
          have heq_cond :
              (i = p ∧ (j = (nz.getD k (0, 0)).1 ∨ inTail j (k + 1)) ∨
                j = p ∧ (i = (nz.getD k (0, 0)).1 ∨ inTail i (k + 1))) ↔
              (i = p ∧ inTail j (k + 1) ∨ j = p ∧ inTail i (k + 1)) := by
            constructor
            · rintro (⟨hp1, hj1 | hj2⟩ | ⟨hp2, hi1 | hi2⟩)
              · exact False.elim (h2 ⟨hp1, hj1⟩)
              · exact Or.inl ⟨hp1, hj2⟩
              · exact False.elim (h1 ⟨hi1, hp2⟩)
              · exact Or.inr ⟨hp2, hi2⟩
            · rintro (⟨hp1, hj2⟩ | ⟨hp2, hi2⟩)
              · exact Or.inl ⟨hp1, Or.inr hj2⟩
              · exact Or.inr ⟨hp2, Or.inr hi2⟩
          simp only [heq_cond]
  have hflat_sym : ∀ i j : Nat, i < n → j < n → flat.getD (i * n + j) 0 = flat.getD (j * n + i) 0 := by
    intro i j hi hj
    rw [hinv.2.2.2 i j hi hj, hinv.2.2.2 j i hj hi]
    simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using hinv.2.2.1.1 ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨hszo, hgeto⟩ := houter nz.size 0 flat (Nat.sub_zero _) (Nat.zero_le _) hinv.1 hflat_sym
  obtain ⟨hszz, hgetz⟩ := hzero nz.size 0 (Lower.NativeKernel.EarPureExt.schurSymOuterLoop n den nz 0 flat) (Nat.sub_zero _) (Nat.zero_le _) hszo
  refine ⟨hszz, hshape_step, hwf_step, fun i j hi hj => ?_⟩
  rw [hgetz i j hi hj, hgeto i j hi hj, localStep_getD t p den hp i j hi hj]
  have hmem0 : ∀ u, u < n → (inTail u 0 ↔ u ≠ p ∧ (t.getD p #[]).getD u 0 ≠ 0) := by
    intro u hu
    constructor
    · intro h; exact ⟨(hinTail_val u 0 h).2.1, (hinTail_val u 0 h).2.2⟩
    · rintro ⟨hup, hnz⟩
      obtain ⟨v, hv⟩ := hmem2 u hu hup hnz
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hv
      have hkt : k < nz.size := by simpa [nz, pair] using hk
      have hfst : (nz.getD k (0, 0)).1 = u := by
        have h1 : nz.getD k (0, 0) = nz.toList[k] := by
          rw [array_getD_eq nz k (0, 0) hkt, Array.getElem_toList]
        rw [h1]
        change ((Lower.NativeKernel.EarPureExt.collectSymNzLoop n p (p * n) 0 flat (Array.mkEmpty n) 0).1.toList[k]).1 = u
        rw [hgetk]
      exact ⟨k, Nat.zero_le _, hkt, hfst⟩
  by_cases hzp : i = p ∨ j = p ∨ i = j
  · rcases hzp with rfl | rfl | rfl
    · rw [ite_eq_left (Or.inl rfl)]
      by_cases h0 : (t.getD i #[]).getD j 0 = 0
      · have hno : ¬((i = i ∧ inTail j 0) ∨ (j = i ∧ inTail i 0)) := by
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact (hmem0 j hj).mp h |>.2 h0
          · exact (hmem0 i hi).mp h |>.1 rfl
        have hno2 : ¬(i ≠ j ∧ inTail i 0 ∧ inTail j 0) := fun h => (hmem0 i hi).mp h.2.1 |>.1 rfl
        rw [ite_eq_right hno, ite_eq_right hno2, add_zero, hinv.2.2.2 i j hi hj, h0]
      · have hij : j ≠ i := fun h => h0 (by rw [h]; simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using hinv.2.2.1.2 ⟨i, hi⟩)
        have hyes : (i = i ∧ inTail j 0) ∨ (j = i ∧ inTail i 0) := Or.inl ⟨rfl, (hmem0 j hj).mpr ⟨hij, h0⟩⟩
        rw [ite_eq_left hyes]
    · rw [ite_eq_left (Or.inr (Or.inl rfl))]
      by_cases h0 : (t.getD j #[]).getD i 0 = 0
      · have hsym0 : (t.getD i #[]).getD j 0 = 0 :=
          (by simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using hinv.2.2.1.1 ⟨i, hi⟩ ⟨j, hj⟩ :
            (t.getD i #[]).getD j 0 = (t.getD j #[]).getD i 0).trans h0
        have hno : ¬((i = j ∧ inTail j 0) ∨ (j = j ∧ inTail i 0)) := by
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact (hmem0 j hj).mp h |>.1 rfl
          · exact (hmem0 i hi).mp h |>.2 h0
        have hno2 : ¬(i ≠ j ∧ inTail i 0 ∧ inTail j 0) := fun h => (hmem0 j hj).mp h.2.2 |>.1 rfl
        rw [ite_eq_right hno, ite_eq_right hno2, add_zero, hinv.2.2.2 i j hi hj, hsym0]
      · have hij : i ≠ j := fun h => h0 (by rw [h]; simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using hinv.2.2.1.2 ⟨j, hj⟩)
        have hyes : (i = j ∧ inTail j 0) ∨ (j = j ∧ inTail i 0) := Or.inr ⟨rfl, (hmem0 i hi).mpr ⟨hij, h0⟩⟩
        rw [ite_eq_left hyes]
    · rw [ite_eq_left (Or.inr (Or.inr rfl))]
      have hno : ¬((i = p ∧ inTail i 0) ∨ (i = p ∧ inTail i 0)) := by
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact (hmem0 i hi).mp h |>.1 rfl
      have hno2 : ¬(i ≠ i ∧ inTail i 0 ∧ inTail i 0) := fun h => h.1 rfl
      rw [ite_eq_right hno, ite_eq_right hno2, add_zero, hinv.2.2.2 i i hi hi]
      simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using hinv.2.2.1.2 ⟨i, hi⟩
  · push Not at hzp
    have hzp' : ¬(i = p ∨ j = p ∨ i = j) := by
      rintro (h | h | h) <;> [exact hzp.1 h; exact hzp.2.1 h; exact hzp.2.2 h]
    rw [ite_eq_right hzp']
    have hno : ¬((i = p ∧ inTail j 0) ∨ (j = p ∧ inTail i 0)) := by
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hzp.1 h1; exact hzp.2.1 h1]
    rw [ite_eq_right hno, hinv.2.2.2 i j hi hj]
    have hsym_ip : (t.getD i #[]).getD p 0 = (t.getD p #[]).getD i 0 := by
      simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView] using hinv.2.2.1.1 ⟨i, hi⟩ ⟨p, hp⟩
    rw [hsym_ip]
    by_cases hnz : inTail i 0 ∧ inTail j 0
    · rw [ite_eq_left ⟨hzp.2.2, hnz.1, hnz.2⟩]
    · rw [ite_eq_right (fun h => hnz h.2)]
      have hzero_mul : (t.getD p #[]).getD i 0 * (t.getD p #[]).getD j 0 = 0 := by
        rw [not_and_or] at hnz
        rcases hnz with h | h
        · have : (t.getD p #[]).getD i 0 = 0 := by
            by_contra hc; exact h ((hmem0 i hi).mpr ⟨hzp.1, hc⟩)
          rw [this, Int.zero_mul]
        · have : (t.getD p #[]).getD j 0 = 0 := by
            by_contra hc; exact h ((hmem0 j hj).mpr ⟨hzp.2.1, hc⟩)
          rw [this, Int.mul_zero]
      rw [hzero_mul, Int.zero_ediv, add_zero]

private theorem unflattenTable_eq {n : Nat} {flat : Array Int} {t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table}
    (hinv : SymFlatInv n flat t) :
    Lower.NativeKernel.EarPureExt.unflattenTable n flat = t := by
  refine table_eq_of_tableView (n := n) ?_ hinv.2.1 ?_
  · unfold Lower.NativeKernel.EarPureExt.unflattenTable
    refine ⟨by simp, fun row hmem => ?_⟩
    rw [Array.toList_ofFn] at hmem
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hmem
    simp
  · unfold Lower.NativeKernel.EarPureExt.unflattenTable DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView
    funext i j
    rw [array_getD_ofFn _ _ i.val i.isLt, array_getD_ofFn _ _ j.val j.isLt]
    exact hinv.2.2.2 i.val j.val i.isLt j.isLt

private theorem runSymFlat_eq {n : Nat} (ps : List Nat) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table)
    (ht : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape n t)
    (hw : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) t)) :
    Lower.NativeKernel.EarPureExt.runSymFlat n ps t =
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.run (n := n) ps t := by
  rw [← DiskCovering.N29.Lower.Energy.SignedRoundedSchur.nativeRunLocal_eq ps t]
  have hloop : ∀ (ps : List Nat) (flat : Array Int) (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table),
      SymFlatInv n flat t →
      (Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop n ps flat).map
        (Lower.NativeKernel.EarPureExt.unflattenTable n) =
        Lower.NativeKernel.Schur.runLocal n ps t := by
    intro ps
    induction ps with
    | nil =>
      intro flat t hinv
      simp only [Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop, Option.map_some,
        Lower.NativeKernel.Schur.runLocal, unflattenTable_eq hinv]
    | cons p ps ih =>
      intro flat t hinv
      simp only [Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop, Lower.NativeKernel.Schur.runLocal]
      by_cases hp : p < n
      · rw [ite_eq_left hp, ite_eq_left hp]
        have hspec := collectSymNzLoop_spec n p flat t hp hinv
        have hden : (Lower.NativeKernel.EarPureExt.collectSymNzLoop n p (p * n) 0 flat (Array.mkEmpty n) 0).2 =
            Lower.NativeKernel.Schur.rowTotal (t.getD p #[]) n := hspec.2.2.2
        rw [hden]
        by_cases hd : 0 < Lower.NativeKernel.Schur.rowTotal (t.getD p #[]) n
        · rw [ite_eq_left hd, ite_eq_left hd]
          exact ih _ _ (schurSymStep_eq n p (Lower.NativeKernel.Schur.rowTotal (t.getD p #[]) n) flat t hp hinv)
        · rw [ite_eq_right hd, ite_eq_right hd]; rfl
      · have hnp : ¬(p < n) := hp
        rw [ite_eq_right hnp, ite_eq_right hnp]; rfl
  unfold Lower.NativeKernel.EarPureExt.runSymFlat
  have hm := hloop ps (Lower.NativeKernel.EarPureExt.flattenTableAux n t 0 (Array.mkEmpty (n * n))) t
    (flattenTableAux_inv n t ht hw)
  rw [← hm]
  cases Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop n ps
      (Lower.NativeKernel.EarPureExt.flattenTableAux n t 0 (Array.mkEmpty (n * n))) <;> rfl

private theorem schurSymRunFlatLoop_some {n : Nat} (ps : List Nat) (flat : Array Int)
    (t : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table) (hinv : SymFlatInv n flat t)
    {flat' : Array Int} (hsome : Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop n ps flat = some flat') :
    SymFlatInv n flat' (Lower.NativeKernel.EarPureExt.unflattenTable n flat') ∧
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.run (n := n) ps t = some (Lower.NativeKernel.EarPureExt.unflattenTable n flat') := by
  rw [← DiskCovering.N29.Lower.Energy.SignedRoundedSchur.nativeRunLocal_eq ps t]
  induction ps generalizing flat t with
  | nil =>
    simp only [Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop, Option.some.injEq] at hsome
    subst hsome
    refine ⟨?_, by simp [Lower.NativeKernel.Schur.runLocal, unflattenTable_eq hinv]⟩
    rw [unflattenTable_eq hinv]
    exact hinv
  | cons p ps ih =>
    simp only [Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop] at hsome
    simp only [Lower.NativeKernel.Schur.runLocal]
    by_cases hp : p < n
    · rw [ite_eq_left hp] at hsome ⊢
      have hspec := collectSymNzLoop_spec n p flat t hp hinv
      have hden : (Lower.NativeKernel.EarPureExt.collectSymNzLoop n p (p * n) 0 flat (Array.mkEmpty n) 0).2 =
          Lower.NativeKernel.Schur.rowTotal (t.getD p #[]) n := hspec.2.2.2
      rw [hden] at hsome
      by_cases hd : 0 < Lower.NativeKernel.Schur.rowTotal (t.getD p #[]) n
      · rw [ite_eq_left hd] at hsome ⊢
        exact ih _ _ (schurSymStep_eq n p _ flat t hp hinv) hsome
      · rw [ite_eq_right hd] at hsome; contradiction
    · rw [ite_eq_right hp] at hsome; contradiction

/-! #### Soundness of `checkSymInt2Sweep2` and `checkSymInt3Sweep` -/

private def prefSumArr (diffs : Array Int) (v : Nat) : Int :=
  ∑ w ∈ Finset.range (v + 1), diffs.getD w 0

private theorem prefSumArr_addDiffPair {n : Nat} (diffs : Array Int) (i j : Nat) (inc : Int)
    (hsz : diffs.size = n + 1) (hi : i < n) (hij : i < j) (v : Nat) (hv : v < n) :
    prefSumArr (Lower.NativeKernel.EarPureExt.addDiffPair diffs i (min j n) inc) v =
      prefSumArr diffs v + (if i ≤ v ∧ v < j then inc else 0) := by
  unfold Lower.NativeKernel.EarPureExt.addDiffPair prefSumArr
  by_cases hinc : inc = 0
  · subst hinc; simp
  · have hcond : (inc == 0) = false := beq_false_of_ne hinc
    simp only [hcond, Bool.false_eq_true, ite_false]
    have hi_sz : i < diffs.size := by rw [hsz]; omega
    have hj_sz : min j n < (diffs.set! i (diffs.getD i 0 + inc)).size := by
      rw [Array.size_set!, hsz]; omega
    have hne : i ≠ min j n := by omega
    have heq_sum : ∀ w ∈ Finset.range (v + 1),
        ((diffs.set! i (diffs.getD i 0 + inc)).set! (min j n)
          ((diffs.set! i (diffs.getD i 0 + inc)).getD (min j n) 0 - inc)).getD w 0 =
        diffs.getD w 0 + (if w = i then inc else 0) - (if w = min j n then inc else 0) := by
      intro w _
      rw [flat_getD_set! _ _ _ _ hj_sz, flat_getD_set! _ _ _ _ hi_sz,
          flat_getD_set! _ _ _ _ hi_sz]
      by_cases hwi : w = i
      · subst hwi; simp [hne]
      · by_cases hwj : w = min j n
        · subst hwj; simp [hne.symm]
        · simp [hwi, hwj]
    rw [Finset.sum_congr rfl heq_sum]
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    have h1 : i < v + 1 ↔ i ≤ v := by omega
    by_cases hle1 : i ≤ v <;> by_cases hle2 : v < j <;> simp [h1, hle1, hle2] <;> omega

private theorem addDiffPair_size {n : Nat} (diffs : Array Int) (i j : Nat) (inc : Int)
    (hsz : diffs.size = n + 1) :
    (Lower.NativeKernel.EarPureExt.addDiffPair diffs i (min j n) inc).size = n + 1 := by
  unfold Lower.NativeKernel.EarPureExt.addDiffPair
  split_ifs <;> simp [hsz]

private theorem checkPrefSweepLoop_sound (n minV : Nat) (base thresh : Int) (diffs : Array Int) :
    Lower.NativeKernel.EarPureExt.checkPrefSweepLoop n minV base thresh diffs 0 0 = true →
    ∀ w : Nat, w < n → minV ≤ w → thresh ≤ base + prefSumArr diffs w := by
  have hgen : ∀ (d : Nat) (v : Nat) (pref : Int),
      n - v = d → v ≤ n →
      pref = ∑ x ∈ Finset.range v, diffs.getD x 0 →
      Lower.NativeKernel.EarPureExt.checkPrefSweepLoop n minV base thresh diffs v pref = true →
      ∀ w : Nat, v ≤ w → w < n → minV ≤ w → thresh ≤ base + prefSumArr diffs w := by
    intro d
    induction d with
    | zero =>
      intro v pref hd hv hpref hloop w hvw hwn
      omega
    | succ d ih =>
      intro v pref hd hv hpref hloop
      have hlt : v < n := by omega
      unfold Lower.NativeKernel.EarPureExt.checkPrefSweepLoop at hloop
      rw [ite_eq_left hlt] at hloop
      dsimp only at hloop
      by_cases hbad : (decide (minV ≤ v) && decide (base + (pref + diffs.getD v 0) < thresh)) = true
      · rw [ite_eq_left hbad] at hloop
        simp at hloop
      · rw [ite_eq_right hbad] at hloop
        intro w hvw hwn hmw
        have hpref' : pref + diffs.getD v 0 = ∑ x ∈ Finset.range (v + 1), diffs.getD x 0 := by
          rw [hpref, Finset.sum_range_succ]
        by_cases hwv : w = v
        · subst hwv
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hbad
          rw [prefSumArr, ← hpref']
          exact hbad hmw
        · exact ih (v + 1) (pref + diffs.getD v 0) (by omega) (by omega) hpref' hloop w (by omega) hwn hmw
  intro hok w hwn hmw
  exact hgen n 0 0 (Nat.sub_zero n) (Nat.zero_le n) (by simp) hok w (Nat.zero_le w) hwn hmw

private def bucketSum (b : Array Nat) (f : Nat → Int) : Int :=
  ∑ idx ∈ Finset.range b.size, f (b.getD idx 0)

private theorem buildStartsEndsLoop_spec {α : Type} [Inhabited α] (n : Nat) (entries : Array α)
    (getIJ : α → Nat × Nat) :
    let pair := Lower.NativeKernel.EarPureExt.buildStartsEndsLoop n entries getIJ 0
      (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])
    pair.1.size = n + 1 ∧ pair.2.size = n + 1 ∧
    (∀ u < n, ∀ k ∈ (pair.1.getD u #[]).toList,
      k < entries.size ∧ (getIJ (entries.getD k default)).1 < (getIJ (entries.getD k default)).2 ∧ (getIJ (entries.getD k default)).1 = u) ∧
    (∀ u < n, ∀ k ∈ (pair.2.getD u #[]).toList,
      k < entries.size ∧ (getIJ (entries.getD k default)).1 < (getIJ (entries.getD k default)).2 ∧ (getIJ (entries.getD k default)).2 = u) ∧
    (∀ u < n, ∀ f : Nat → Int,
      bucketSum (pair.1.getD u #[]) f =
        ∑ k : Fin entries.size, if (getIJ entries[k]).1 < (getIJ entries[k]).2 ∧ (getIJ entries[k]).1 = u then f k.val else 0) ∧
    (∀ u < n, ∀ f : Nat → Int,
      bucketSum (pair.2.getD u #[]) f =
        ∑ k : Fin entries.size, if (getIJ entries[k]).1 < (getIJ entries[k]).2 ∧ (getIJ entries[k]).2 = u then f k.val else 0) := by
  have hgen : ∀ (d : Nat) (k : Nat) (starts ends : Array (Array Nat)),
      entries.size - k = d → k ≤ entries.size →
      starts.size = n + 1 → ends.size = n + 1 →
      (∀ u < n, ∀ idx ∈ (starts.getD u #[]).toList,
        idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧ (getIJ (entries.getD idx default)).1 = u) →
      (∀ u < n, ∀ idx ∈ (ends.getD u #[]).toList,
        idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧ (getIJ (entries.getD idx default)).2 = u) →
      (∀ u < n, ∀ f : Nat → Int,
        bucketSum (starts.getD u #[]) f =
          ∑ idx ∈ Finset.range k,
            if idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧
               (getIJ (entries.getD idx default)).1 = u then f idx else 0) →
      (∀ u < n, ∀ f : Nat → Int,
        bucketSum (ends.getD u #[]) f =
          ∑ idx ∈ Finset.range k,
            if idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧
               (getIJ (entries.getD idx default)).2 = u then f idx else 0) →
      let pair := Lower.NativeKernel.EarPureExt.buildStartsEndsLoop n entries getIJ k starts ends
      pair.1.size = n + 1 ∧ pair.2.size = n + 1 ∧
      (∀ u < n, ∀ idx ∈ (pair.1.getD u #[]).toList,
        idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧ (getIJ (entries.getD idx default)).1 = u) ∧
      (∀ u < n, ∀ idx ∈ (pair.2.getD u #[]).toList,
        idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧ (getIJ (entries.getD idx default)).2 = u) ∧
      (∀ u < n, ∀ f : Nat → Int,
        bucketSum (pair.1.getD u #[]) f =
          ∑ idx ∈ Finset.range entries.size,
            if idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧
               (getIJ (entries.getD idx default)).1 = u then f idx else 0) ∧
      (∀ u < n, ∀ f : Nat → Int,
        bucketSum (pair.2.getD u #[]) f =
          ∑ idx ∈ Finset.range entries.size,
            if idx < entries.size ∧ (getIJ (entries.getD idx default)).1 < (getIJ (entries.getD idx default)).2 ∧
               (getIJ (entries.getD idx default)).2 = u then f idx else 0) := by
    intro d
    induction d with
    | zero =>
      intro k starts ends hd hk hss hes hms hme hsb heb
      have hke : k = entries.size := by omega
      subst hke
      unfold Lower.NativeKernel.EarPureExt.buildStartsEndsLoop
      rw [dite_eq_right (lt_irrefl _)]
      exact ⟨hss, hes, hms, hme, hsb, heb⟩
    | succ d ih =>
      intro k starts ends hd hk hss hes hms hme hsb heb
      have hlt : k < entries.size := by omega
      unfold Lower.NativeKernel.EarPureExt.buildStartsEndsLoop
      rw [dite_eq_left hlt]
      dsimp only
      set i := (getIJ entries[k]).1
      set j := (getIJ entries[k]).2
      have hk_get : entries.getD k default = entries[k] := array_getD_eq entries k default hlt
      have hss' : (if i < j && i < n then starts.set! i ((starts.getD i #[]).push k) else starts).size = n + 1 := by
        split_ifs <;> simp [hss]
      have hes' : (if i < j && j < n then ends.set! j ((ends.getD j #[]).push k) else ends).size = n + 1 := by
        split_ifs <;> simp [hes]
      apply ih (k + 1) _ _ (by omega) (by omega) hss' hes'
      · intro u hu idx hmem
        split_ifs at hmem with hc
        · have hi_lt : i < n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have hij : i < j := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
          rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hmem
          by_cases hui : i = u
          · subst hui
            rw [ite_eq_left rfl, ite_eq_left (by rw [hss]; omega), Option.getD_some,
                Array.toList_push, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hmem | rfl
            · exact hms i hu idx hmem
            · exact ⟨hlt, by simpa [i, j, hk_get] using hij, by simp [i, hk_get]⟩
          · rw [ite_eq_right hui, ← Array.getD_eq_getD_getElem?] at hmem
            exact hms u hu idx hmem
        · exact hms u hu idx hmem
      · intro u hu idx hmem
        split_ifs at hmem with hc
        · have hj_lt : j < n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have hij : i < j := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
          rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hmem
          by_cases huj : j = u
          · subst huj
            rw [ite_eq_left rfl, ite_eq_left (by rw [hes]; omega), Option.getD_some,
                Array.toList_push, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hmem | rfl
            · exact hme j hu idx hmem
            · exact ⟨hlt, by simpa [i, j, hk_get] using hij, by simp [j, hk_get]⟩
          · rw [ite_eq_right huj, ← Array.getD_eq_getD_getElem?] at hmem
            exact hme u hu idx hmem
        · exact hme u hu idx hmem
      · intro u hu f
        rw [Finset.sum_range_succ, hk_get]
        by_cases hc1 : i < j ∧ i < n
        · rw [ite_eq_left (by simp [hc1])]
          rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          by_cases hui : i = u
          · subst hui
            rw [ite_eq_left rfl, ite_eq_left (by rw [hss]; omega), Option.getD_some,
                ite_eq_left ⟨hlt, by simpa [hk_get] using hc1.1, by simp [i]⟩]
            unfold bucketSum
            rw [Array.size_push, Finset.sum_range_succ, array_getD_push_eq]
            have hprev := hsb i hu f
            unfold bucketSum at hprev
            rw [← hprev]
            congr 1
            refine Finset.sum_congr rfl fun idx hidx => ?_
            have hidx' : idx < (starts.getD i #[]).size := Finset.mem_range.mp hidx
            rw [array_getD_push_lt _ _ _ _ hidx']
          · rw [ite_eq_right hui, ← Array.getD_eq_getD_getElem?, hsb u hu f,
                ite_eq_right (fun h => hui (by simpa [i, hk_get] using h.2.2)), add_zero]
        · rw [ite_eq_right (by simp [hc1]), hsb u hu f,
              ite_eq_right (fun h => hc1 ⟨by simpa [hk_get] using h.2.1, by simpa [i, hk_get, h.2.2] using hu⟩), add_zero]
      · intro u hu f
        rw [Finset.sum_range_succ, hk_get]
        by_cases hc1 : i < j ∧ j < n
        · rw [ite_eq_left (by simp [hc1])]
          rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          by_cases huj : j = u
          · subst huj
            rw [ite_eq_left rfl, ite_eq_left (by rw [hes]; omega), Option.getD_some,
                ite_eq_left ⟨hlt, by simpa [hk_get] using hc1.1, by simp [j]⟩]
            unfold bucketSum
            rw [Array.size_push, Finset.sum_range_succ, array_getD_push_eq]
            have hprev := heb j hu f
            unfold bucketSum at hprev
            rw [← hprev]
            congr 1
            refine Finset.sum_congr rfl fun idx hidx => ?_
            have hidx' : idx < (ends.getD j #[]).size := Finset.mem_range.mp hidx
            rw [array_getD_push_lt _ _ _ _ hidx']
          · rw [ite_eq_right huj, ← Array.getD_eq_getD_getElem?, heb u hu f,
                ite_eq_right (fun h => huj (by simpa [j, hk_get] using h.2.2)), add_zero]
        · rw [ite_eq_right (by simp [hc1]), heb u hu f,
              ite_eq_right (fun h => hc1 ⟨by simpa [hk_get] using h.2.1, by simpa [j, hk_get, h.2.2] using hu⟩), add_zero]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgen entries.size 0 (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])
    (Nat.sub_zero _) (Nat.zero_le _) (by simp) (by simp)
    (fun u hu idx hm => by simp [array_getD_replicate (n + 1) #[] #[] u (by omega : u < n + 1)] at hm)
    (fun u hu idx hm => by simp [array_getD_replicate (n + 1) #[] #[] u (by omega : u < n + 1)] at hm)
    (fun u hu f => by simp [bucketSum, array_getD_replicate (n + 1) #[] #[] u (by omega : u < n + 1)])
    (fun u hu f => by simp [bucketSum, array_getD_replicate (n + 1) #[] #[] u (by omega : u < n + 1)])
  refine ⟨h1, h2, h3, h4, fun u hu f => ?_, fun u hu f => ?_⟩
  · rw [h5 u hu f, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp [k.isLt, array_getD_eq entries k.val default k.isLt]
  · rw [h6 u hu f, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp [k.isLt, array_getD_eq entries k.val default k.isLt]

private theorem array_foldl_add_eq_sum {α : Type} [Inhabited α] (arr : Array α) (f : α → Int) :
    arr.foldl (fun s e => s + f e) 0 = ∑ k : Fin arr.size, f arr[k] := by
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List α) (init : Int),
      l.foldl (fun s e => s + f e) init = init + ∑ k : Fin l.length, f l[k] := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons, ih, List.length_cons, Fin.sum_univ_succ]
      simp [add_assoc]
  simpa [zero_add] using hgen arr.toList 0

private def term2 (e : Nat × Nat × Int × Int × Int) (u v : Nat) : Int :=
  let c := (if e.1 ≤ u && u < e.2.1 then 1 else 0) + (if e.1 ≤ v && v < e.2.1 then 1 else 0)
  if c == 0 then e.2.2.1 else if c == 1 then e.2.2.2.1 else e.2.2.2.2

private def state2 (e : Nat × Nat × Int × Int × Int) (s w : Nat) : Int :=
  let cs := e.1 < s ∧ s ≤ e.2.1
  let cw := e.1 ≤ w ∧ w < e.2.1
  if cs then (if cw then e.2.2.2.2 else e.2.2.2.1) else (if cw then e.2.2.2.1 else e.2.2.1)

private theorem step2_cell (e : Nat × Nat × Int × Int × Int) (u w : Nat) :
    state2 e u w +
      (if e.1 < e.2.1 ∧ e.1 = u then
          1 * (e.2.2.2.1 - e.2.2.1) + (if e.1 ≤ w ∧ w < e.2.1 then 1 * ((e.2.2.2.2 - e.2.2.2.1) - (e.2.2.2.1 - e.2.2.1)) else 0)
        else 0) +
      (if e.1 < e.2.1 ∧ e.2.1 = u then
          (-1) * (e.2.2.2.1 - e.2.2.1) + (if e.1 ≤ w ∧ w < e.2.1 then (-1) * ((e.2.2.2.2 - e.2.2.2.1) - (e.2.2.2.1 - e.2.2.1)) else 0)
        else 0) = term2 e u w := by
  dsimp only [state2, term2]
  by_cases hij : e.1 < e.2.1
  · by_cases hw : e.1 ≤ w ∧ w < e.2.1
    · rcases lt_trichotomy e.1 u with h1 | h1 | h1 <;> rcases lt_trichotomy u e.2.1 with h2 | h2 | h2 <;>
        simp [hij, hw, h1, h2, Nat.ne_of_lt, Nat.ne_of_gt, Nat.not_lt_of_ge, Nat.not_le_of_gt,
          Nat.le_of_lt, decide_eq_true_eq] <;>
        omega
    · rcases lt_trichotomy e.1 u with h1 | h1 | h1 <;> rcases lt_trichotomy u e.2.1 with h2 | h2 | h2 <;>
        simp [hij, hw, h1, h2, Nat.ne_of_lt, Nat.ne_of_gt, Nat.not_lt_of_ge, Nat.not_le_of_gt,
          Nat.le_of_lt, decide_eq_true_eq] <;>
        omega
  · have hn1 : ¬(e.1 ≤ u ∧ u < e.2.1) := by omega
    have hn2 : ¬(e.1 < u ∧ u ≤ e.2.1) := by omega
    have hn3 : ¬(e.1 ≤ w ∧ w < e.2.1) := by omega
    simp [hij, hn1, hn2, hn3]

private theorem term2_comm (e : Nat × Nat × Int × Int × Int) (u v : Nat) :
    term2 e u v = term2 e v u := by
  unfold term2
  have hcomm : (if e.1 ≤ u && u < e.2.1 then (1 : Nat) else 0) +
               (if e.1 ≤ v && v < e.2.1 then 1 else 0) =
               (if e.1 ≤ v && v < e.2.1 then 1 else 0) +
               (if e.1 ≤ u && u < e.2.1 then 1 else 0) := Nat.add_comm _ _
  rw [hcomm]

private theorem checkSymInt2Sweep2_sound (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int)) (thresh : Int)
    (h : Lower.NativeKernel.EarPureExt.checkSymInt2Sweep2 n entries thresh = true) (u v : Fin n) :
    thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 := by
  rw [show entries.foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 =
      ∑ k : Fin entries.size, term2 entries[k] u.val v.val from
      array_foldl_add_eq_sum entries (fun e => term2 e u.val v.val)]
  unfold Lower.NativeKernel.EarPureExt.checkSymInt2Sweep2 at h
  dsimp only at h
  obtain ⟨hss, hes, hms, hme, hsb, heb⟩ := buildStartsEndsLoop_spec n entries (fun e => (e.1, e.2.1))
  set starts := (Lower.NativeKernel.EarPureExt.buildStartsEndsLoop n entries (fun e => (e.1, e.2.1)) 0
    (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])).1
  set ends := (Lower.NativeKernel.EarPureExt.buildStartsEndsLoop n entries (fun e => (e.1, e.2.1)) 0
    (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])).2
  have hstate2_0 : ∀ e w, w < n → state2 e 0 w =
      e.2.2.1 + if e.1 < e.2.1 ∧ e.1 < n ∧ e.1 ≤ w ∧ w < e.2.1 then e.2.2.2.1 - e.2.2.1 else 0 := by
    intro e w hw
    dsimp only [state2]
    have hc0 : ¬(e.1 < 0 ∧ 0 ≤ e.2.1) := by omega
    rw [ite_eq_right hc0]
    by_cases h1 : e.1 ≤ w ∧ w < e.2.1
    · have h2 : e.1 < e.2.1 ∧ e.1 < n ∧ e.1 ≤ w ∧ w < e.2.1 := ⟨by omega, by omega, h1.1, h1.2⟩
      simp [h1, h2]
    · simp [h1]
  have hinit_spec : ∀ (d : Nat) (k : Nat) (base : Int) (diffs : Array Int),
      entries.size - k = d → k ≤ entries.size → diffs.size = n + 1 →
      (∀ w < n, base + prefSumArr diffs w = ∑ idx ∈ Finset.range k,
        if idx < entries.size then state2 (entries.getD idx (0, 0, 0, 0, 0)) 0 w else 0) →
      let res := Lower.NativeKernel.EarPureExt.initSym2Loop n entries k base diffs
      res.2.size = n + 1 ∧
      ∀ w < n, res.1 + prefSumArr res.2 w = ∑ idx : Fin entries.size, state2 entries[idx] 0 w := by
    intro d
    induction d with
    | zero =>
      intro k base diffs hd hk hdsz hinv
      have hke : k = entries.size := by omega
      subst hke
      unfold Lower.NativeKernel.EarPureExt.initSym2Loop
      rw [dite_eq_right (lt_irrefl _)]
      refine ⟨hdsz, fun w hw => ?_⟩
      rw [hinv w hw, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun idx _ => by
        simp [idx.isLt, array_getD_eq entries idx.val (0, 0, 0, 0, 0) idx.isLt]
    | succ d ih =>
      intro k base diffs hd hk hdsz hinv
      have hlt : k < entries.size := by omega
      unfold Lower.NativeKernel.EarPureExt.initSym2Loop
      rw [dite_eq_left hlt]
      dsimp only
      set e := entries[k]
      have hk_eq : entries.getD k (0, 0, 0, 0, 0) = e := array_getD_eq entries k (0, 0, 0, 0, 0) hlt
      have hdsz' : (if e.1 < e.2.1 && e.1 < n then Lower.NativeKernel.EarPureExt.addDiffPair diffs e.1 (min e.2.1 n) (e.2.2.2.1 - e.2.2.1) else diffs).size = n + 1 := by
        split_ifs with hc
        · exact addDiffPair_size diffs e.1 e.2.1 _ hdsz
        · exact hdsz
      apply ih (k + 1) (base + e.2.2.1) _ (by omega) (by omega) hdsz'
      intro w hw
      rw [Finset.sum_range_succ, ite_eq_left hlt, hk_eq, ← hinv w hw, hstate2_0 e w hw]
      by_cases hc : (e.1 < e.2.1 && e.1 < n) = true
      · rw [ite_eq_left hc]
        have hc1 : e.1 < e.2.1 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
        have hc2 : e.1 < n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
        rw [prefSumArr_addDiffPair diffs e.1 e.2.1 _ hdsz hc2 hc1 w hw]
        simp only [hc1, hc2, true_and]
        by_cases hxw : e.1 ≤ w ∧ w < e.2.1 <;> simp [hxw] <;> ring
      · rw [ite_eq_right hc]
        have hnot : ¬(e.1 < e.2.1 ∧ e.1 < n ∧ e.1 ≤ w ∧ w < e.2.1) := by
          intro hx; apply hc; simp [hx.1, hx.2.1]
        rw [ite_eq_right hnot, add_zero]; ring
  have happly : ∀ (d : Nat) (bucket : Array Nat) (sign : Int) (idx : Nat) (base : Int) (diffs : Array Int),
      bucket.size - idx = d → idx ≤ bucket.size → diffs.size = n + 1 →
      (∀ m ∈ bucket.toList, m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < n) →
      let res := Lower.NativeKernel.EarPureExt.applyBucket2Loop n entries bucket sign idx base diffs
      res.2.size = n + 1 ∧
      res.1 = base + ∑ p ∈ Finset.range (bucket.size - idx),
        (let e := entries.getD (bucket.getD (idx + p) 0) (0, 0, 0, 0, 0); sign * (e.2.2.2.1 - e.2.2.1)) ∧
      ∀ w < n, res.1 + prefSumArr res.2 w = base + prefSumArr diffs w +
        ∑ p ∈ Finset.range (bucket.size - idx),
          (let e := entries.getD (bucket.getD (idx + p) 0) (0, 0, 0, 0, 0)
           let d0 := e.2.2.2.1 - e.2.2.1
           let d1 := e.2.2.2.2 - e.2.2.2.1
           sign * d0 + (if e.1 ≤ w ∧ w < e.2.1 then sign * (d1 - d0) else 0)) := by
    intro d
    induction d with
    | zero =>
      intro bucket sign idx base diffs hd hidx hdsz hmem
      have hge : ¬(idx < bucket.size) := by omega
      unfold Lower.NativeKernel.EarPureExt.applyBucket2Loop
      rw [dite_eq_right hge]
      have hsub : bucket.size - idx = 0 := by omega
      simp [hsub, hdsz]
    | succ d ih =>
      intro bucket sign idx base diffs hd hidx hdsz hmem
      have hlt : idx < bucket.size := by omega
      unfold Lower.NativeKernel.EarPureExt.applyBucket2Loop
      rw [dite_eq_left hlt]
      dsimp only
      set m := bucket[idx]
      have hm_get : bucket.getD idx 0 = m := array_getD_eq bucket idx 0 hlt
      set e := entries.getD m (0, 0, 0, 0, 0)
      have hm_mem : m ∈ bucket.toList := Array.getElem_mem_toList hlt
      obtain ⟨hm_lt, hm_ij, hm_in⟩ := hmem m hm_mem
      have hi_lt : e.1 < n := hm_in
      have hij : e.1 < e.2.1 := hm_ij
      obtain ⟨ih1, ih2, ih3⟩ := ih bucket sign (idx + 1) _ _ (by omega) hlt
        (addDiffPair_size diffs e.1 e.2.1 _ hdsz) hmem
      refine ⟨ih1, ?_, ?_⟩
      · rw [ih2]
        have hlen : bucket.size - idx = (bucket.size - (idx + 1)) + 1 := by omega
        rw [hlen, Finset.sum_range_succ']
        have hm_get0 : bucket.getD (idx + 0) 0 = m := hm_get
        have hshift : ∀ p, bucket.getD (idx + 1 + p) 0 = bucket.getD (idx + (p + 1)) 0 := fun p => by
          congr 1; omega
        simp_rw [hm_get0, hshift]
        ring
      · intro w hw
        rw [ih3 w hw, prefSumArr_addDiffPair diffs e.1 e.2.1 _ hdsz hi_lt hij w hw]
        have hlen : bucket.size - idx = (bucket.size - (idx + 1)) + 1 := by omega
        rw [hlen, Finset.sum_range_succ']
        have hm_get0 : bucket.getD (idx + 0) 0 = m := hm_get
        have hshift : ∀ p, bucket.getD (idx + 1 + p) 0 = bucket.getD (idx + (p + 1)) 0 := fun p => by
          congr 1; omega
        simp_rw [hm_get0, hshift]
        ring
  have happly0 : ∀ (bucket : Array Nat) (sign : Int) (base : Int) (diffs : Array Int),
      diffs.size = n + 1 →
      (∀ m ∈ bucket.toList, m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < n) →
      let res := Lower.NativeKernel.EarPureExt.applyBucket2Loop n entries bucket sign 0 base diffs
      res.2.size = n + 1 ∧
      ∀ w < n, res.1 + prefSumArr res.2 w = base + prefSumArr diffs w +
        bucketSum bucket (fun k =>
          let e := entries.getD k (0, 0, 0, 0, 0)
          let d0 := e.2.2.2.1 - e.2.2.1
          let d1 := e.2.2.2.2 - e.2.2.2.1
          sign * d0 + (if e.1 ≤ w ∧ w < e.2.1 then sign * (d1 - d0) else 0)) := by
    intro bucket sign base diffs hdsz hmem
    obtain ⟨h1, _, h3⟩ := happly bucket.size bucket sign 0 base diffs (Nat.sub_zero _) (Nat.zero_le _) hdsz hmem
    refine ⟨h1, fun w hw => ?_⟩
    rw [h3 w hw]
    simp only [Nat.sub_zero, zero_add, bucketSum]
  have hstep2 : ∀ (u : Nat) (hu : u < n) (base : Int) (diffs : Array Int),
      diffs.size = n + 1 →
      (∀ w < n, base + prefSumArr diffs w = ∑ k : Fin entries.size, state2 entries[k] u w) →
      let p1 := Lower.NativeKernel.EarPureExt.applyBucket2Loop n entries (starts.getD u #[]) 1 0 base diffs
      let p2 := Lower.NativeKernel.EarPureExt.applyBucket2Loop n entries (ends.getD u #[]) (-1) 0 p1.1 p1.2
      p2.2.size = n + 1 ∧
      ∀ w < n, p2.1 + prefSumArr p2.2 w = ∑ k : Fin entries.size, term2 entries[k] u w := by
    intro u hu base diffs hdsz hinv
    have hmem_s : ∀ m ∈ (starts.getD u #[]).toList,
        m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < n := by
      intro m hm
      have h123 := hms u hu m hm
      change m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0)).1 = u at h123
      exact ⟨h123.1, h123.2.1, by rw [h123.2.2]; exact hu⟩
    have hmem_e : ∀ m ∈ (ends.getD u #[]).toList,
        m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < n := by
      intro m hm
      have h123 := hme u hu m hm
      change m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0)).2.1 = u at h123
      exact ⟨h123.1, h123.2.1, by omega⟩
    obtain ⟨h1, hp1⟩ := happly0 (starts.getD u #[]) 1 base diffs hdsz hmem_s
    obtain ⟨h2, hp2⟩ := happly0 (ends.getD u #[]) (-1) _ _ h1 hmem_e
    refine ⟨h2, fun w hw => ?_⟩
    rw [hp2 w hw, hp1 w hw, hinv w hw, hsb u hu, heb u hu]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : entries.getD k.val (0, 0, 0, 0, 0) = entries[k] :=
      array_getD_eq entries k.val (0, 0, 0, 0, 0) k.isLt
    rw [hk_eq]
    exact step2_cell entries[k] u w
  have hstate_succ : ∀ e u w, state2 e (u + 1) w = term2 e u w := by
    intro e u w
    dsimp only [state2, term2]
    by_cases hu1 : e.1 ≤ u ∧ u < e.2.1
    · have hu2 : e.1 < u + 1 ∧ u + 1 ≤ e.2.1 := by omega
      rw [ite_eq_left hu2, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hu1.1, decide_eq_true hu1.2⟩)]
      by_cases hw1 : e.1 ≤ w ∧ w < e.2.1 <;> simp [hw1]
    · have hu2 : ¬(e.1 < u + 1 ∧ u + 1 ≤ e.2.1) := by omega
      have hbu : ¬((e.1 ≤ u && u < e.2.1) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hu1
      rw [ite_eq_right hu2, ite_eq_right hbu]
      by_cases hw1 : e.1 ≤ w ∧ w < e.2.1 <;> simp [hw1]
  have hsweep : ∀ (d : Nat) (u0 : Nat) (base : Int) (diffs : Array Int),
      n - u0 = d → u0 ≤ n → diffs.size = n + 1 →
      (∀ w < n, base + prefSumArr diffs w = ∑ k : Fin entries.size, state2 entries[k] u0 w) →
      Lower.NativeKernel.EarPureExt.sweepSym2ULoop n entries starts ends thresh u0 base diffs = true →
      ∀ a b : Fin n, u0 ≤ a.val → a.val ≤ b.val →
        thresh ≤ ∑ k : Fin entries.size, term2 entries[k] a.val b.val := by
    intro d
    induction d with
    | zero =>
      intro u0 base diffs hd hu0 hdsz hinv hloop a b hua
      omega
    | succ d ih =>
      intro u0 base diffs hd hu0 hdsz hinv hloop
      have hlt : u0 < n := by omega
      unfold Lower.NativeKernel.EarPureExt.sweepSym2ULoop at hloop
      rw [ite_eq_left hlt] at hloop
      dsimp only at hloop
      split_ifs at hloop with hpref
      · obtain ⟨hdsz2, hp2⟩ := hstep2 u0 hlt base diffs hdsz hinv
        have hrest := ih (u0 + 1) _ _ (by omega) hlt hdsz2
          (fun w hw => by simp_rw [hstate_succ]; exact hp2 w hw) hloop
        intro a b hua hab
        by_cases hau : a.val = u0
        · rw [hau]
          have hcheck := checkPrefSweepLoop_sound n u0 _ thresh _ hpref b.val b.isLt (by omega)
          rw [hp2 b.val b.isLt] at hcheck
          exact hcheck
        · exact hrest a b (by omega) hab
  obtain ⟨hi_sz, hi_eq⟩ := hinit_spec entries.size 0 0 (Array.replicate (n + 1) 0) (Nat.sub_zero _) (Nat.zero_le _) (by simp)
    (fun w hw => by
      have h0 : ∀ x ∈ Finset.range (w + 1), (Array.replicate (n + 1) (0 : Int)).getD x 0 = 0 := fun x hx =>
        array_getD_replicate (n + 1) 0 0 x (by have := Finset.mem_range.mp hx; omega)
      rw [prefSumArr, Finset.sum_congr rfl h0]; simp)
  have hall := hsweep n 0 _ _ (Nat.sub_zero _) (Nat.zero_le _) hi_sz hi_eq h
  by_cases huv : u.val ≤ v.val
  · exact hall u v (Nat.zero_le _) huv
  · have hvu : v.val ≤ u.val := by omega
    have h1 := hall v u (Nat.zero_le _) hvu
    simpa only [term2_comm] using h1

private def term3 (e : Nat × Nat × Int × Int × Int × Int) (u v w : Nat) : Int :=
  let c := (if e.1 ≤ u && u < e.2.1 then 1 else 0) +
           (if e.1 ≤ v && v < e.2.1 then 1 else 0) +
           (if e.1 ≤ w && w < e.2.1 then 1 else 0)
  if c == 0 then e.2.2.1 else if c == 1 then e.2.2.2.1 else if c == 2 then e.2.2.2.2.1 else e.2.2.2.2.2

private def state3 (e : Nat × Nat × Int × Int × Int × Int) (u0 s x : Nat) : Int :=
  let c := (if e.1 ≤ u0 ∧ u0 < e.2.1 then 1 else 0) +
           (if e.1 < s ∧ s ≤ e.2.1 then 1 else 0) +
           (if e.1 ≤ x ∧ x < e.2.1 then 1 else 0)
  if c == 0 then e.2.2.1 else if c == 1 then e.2.2.2.1 else if c == 2 then e.2.2.2.2.1 else e.2.2.2.2.2

private theorem step3_cell (e : Nat × Nat × Int × Int × Int × Int) (u0 v0 x : Nat) :
    state3 e u0 v0 x +
      (if e.1 < e.2.1 ∧ e.1 = v0 then
          1 * ((if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.1 else e.2.2.2.1) -
               (if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.1 else e.2.2.1)) +
          (if e.1 ≤ x ∧ x < e.2.1 then
            1 * (((if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.2 else e.2.2.2.2.1) -
                  (if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.1 else e.2.2.2.1)) -
                 ((if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.1 else e.2.2.2.1) -
                  (if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.1 else e.2.2.1)))
          else 0)
        else 0) +
      (if e.1 < e.2.1 ∧ e.2.1 = v0 then
          (-1) * ((if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.1 else e.2.2.2.1) -
                  (if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.1 else e.2.2.1)) +
          (if e.1 ≤ x ∧ x < e.2.1 then
            (-1) * (((if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.2 else e.2.2.2.2.1) -
                     (if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.1 else e.2.2.2.1)) -
                    ((if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.2.1 else e.2.2.2.1) -
                     (if (e.1 ≤ u0 && u0 < e.2.1) = true then e.2.2.2.1 else e.2.2.1)))
          else 0)
        else 0) = term3 e u0 v0 x := by
  dsimp only [state3, term3]
  by_cases hij : e.1 < e.2.1
  · by_cases hcu : e.1 ≤ u0 ∧ u0 < e.2.1 <;> by_cases hx : e.1 ≤ x ∧ x < e.2.1
    all_goals
      simp only [hij, hcu, hx, Bool.and_eq_true, decide_eq_true_eq, ite_false]
      rcases lt_trichotomy v0 e.1 with h1 | h1 | h1
      · have hne1 : ¬(e.1 = v0) := by omega
        have hne2 : ¬(e.2.1 = v0) := by omega
        have hne3 : ¬(e.1 < v0 ∧ v0 ≤ e.2.1) := by omega
        have hne4 : ¬(e.1 ≤ v0 ∧ v0 < e.2.1) := by omega
        simp [hne1, hne2, hne3, hne4]
      · have hok1 : e.1 = v0 := h1.symm
        have hne2 : ¬(e.2.1 = v0) := by omega
        have hok4 : e.1 ≤ v0 ∧ v0 < e.2.1 := by omega
        simp [hok1, hne2, hok4]
      · rcases lt_trichotomy v0 e.2.1 with h2 | h2 | h2
        · have hne1 : ¬(e.1 = v0) := by omega
          have hne2 : ¬(e.2.1 = v0) := by omega
          have hok3 : e.1 < v0 ∧ v0 ≤ e.2.1 := ⟨h1, le_of_lt h2⟩
          have hok4 : e.1 ≤ v0 ∧ v0 < e.2.1 := ⟨le_of_lt h1, h2⟩
          simp [hne1, hne2, hok3, hok4]
        · have hne1 : ¬(e.1 = v0) := by omega
          have hok2 : e.2.1 = v0 := h2.symm
          have hok3 : e.1 < v0 ∧ v0 ≤ e.2.1 := by omega
          simp [hne1, hok2, hok3]; first | done | ring
        · have hne1 : ¬(e.1 = v0) := by omega
          have hne2 : ¬(e.2.1 = v0) := by omega
          have hne3 : ¬(e.1 < v0 ∧ v0 ≤ e.2.1) := by omega
          have hne4 : ¬(e.1 ≤ v0 ∧ v0 < e.2.1) := by omega
          simp [hne1, hne2, hne3, hne4]
  · have hn1 : ¬(e.1 ≤ v0 ∧ v0 < e.2.1) := by omega
    have hn2 : ¬(e.1 < v0 ∧ v0 ≤ e.2.1) := by omega
    have hn3 : ¬(e.1 ≤ x ∧ x < e.2.1) := by omega
    simp [hij, hn1, hn2, hn3]

private theorem term3_perm (e : Nat × Nat × Int × Int × Int × Int) {u v w u' v' w' : Nat}
    (hc : (if e.1 ≤ u && u < e.2.1 then 1 else 0) +
          (if e.1 ≤ v && v < e.2.1 then 1 else 0) +
          (if e.1 ≤ w && w < e.2.1 then 1 else 0) =
          (if e.1 ≤ u' && u' < e.2.1 then 1 else 0) +
          (if e.1 ≤ v' && v' < e.2.1 then 1 else 0) +
          (if e.1 ≤ w' && w' < e.2.1 then 1 else 0)) :
    term3 e u v w = term3 e u' v' w' := by
  unfold term3; rw [hc]

private theorem checkSymInt3Sweep_sound (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int)) (thresh : Int)
    (h : Lower.NativeKernel.EarPureExt.checkSymInt3Sweep n entries thresh = true) (u v w : Fin n) :
    thresh ≤ entries.foldl (fun s (i, j, v0, v1, v2, v3) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0 := by
  rw [show entries.foldl (fun s (i, j, v0, v1, v2, v3) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0 =
      ∑ k : Fin entries.size, term3 entries[k] u.val v.val w.val from
      array_foldl_add_eq_sum entries (fun e => term3 e u.val v.val w.val)]
  unfold Lower.NativeKernel.EarPureExt.checkSymInt3Sweep at h
  dsimp only at h
  obtain ⟨hss, hes, hms, hme, hsb, heb⟩ := buildStartsEndsLoop_spec n entries (fun e => (e.1, e.2.1))
  set starts := (Lower.NativeKernel.EarPureExt.buildStartsEndsLoop n entries (fun e => (e.1, e.2.1)) 0
    (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])).1
  set ends := (Lower.NativeKernel.EarPureExt.buildStartsEndsLoop n entries (fun e => (e.1, e.2.1)) 0
    (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])).2
  have hinit3 : ∀ (d : Nat) (u0 : Nat) (k : Nat) (base : Int) (diffs : Array Int),
      entries.size - k = d → k ≤ entries.size → diffs.size = n + 1 →
      (∀ x < n, base + prefSumArr diffs x = ∑ idx ∈ Finset.range k,
        if idx < entries.size then state3 (entries.getD idx (0, 0, 0, 0, 0, 0)) u0 0 x else 0) →
      let res := Lower.NativeKernel.EarPureExt.initSym3Loop n u0 entries k base diffs
      res.2.size = n + 1 ∧
      ∀ x < n, res.1 + prefSumArr res.2 x = ∑ idx : Fin entries.size, state3 entries[idx] u0 0 x := by
    intro d
    induction d with
    | zero =>
      intro u0 k base diffs hd hk hdsz hinv
      have hke : k = entries.size := by omega
      subst hke
      unfold Lower.NativeKernel.EarPureExt.initSym3Loop
      rw [dite_eq_right (lt_irrefl _)]
      refine ⟨hdsz, fun x hx => ?_⟩
      rw [hinv x hx, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun idx _ => by
        simp [idx.isLt, array_getD_eq entries idx.val (0, 0, 0, 0, 0, 0) idx.isLt]
    | succ d ih =>
      intro u0 k base diffs hd hk hdsz hinv
      have hlt : k < entries.size := by omega
      unfold Lower.NativeKernel.EarPureExt.initSym3Loop
      rw [dite_eq_left hlt]
      dsimp only
      set e := entries[k]
      have hk_eq : entries.getD k (0, 0, 0, 0, 0, 0) = e := array_getD_eq entries k (0, 0, 0, 0, 0, 0) hlt
      set cu := e.1 ≤ u0 && u0 < e.2.1
      set val : Int := if cu then e.2.2.2.1 else e.2.2.1
      set nxt : Int := if cu then e.2.2.2.2.1 else e.2.2.2.1
      have hdsz' : (if e.1 < e.2.1 && e.1 < n then Lower.NativeKernel.EarPureExt.addDiffPair diffs e.1 (min e.2.1 n) (nxt - val) else diffs).size = n + 1 := by
        split_ifs
        · exact addDiffPair_size diffs e.1 e.2.1 _ hdsz
        · exact hdsz
      apply ih u0 (k + 1) (base + val) _ (by omega) (by omega) hdsz'
      intro x hx
      rw [Finset.sum_range_succ, ite_eq_left hlt, hk_eq, ← hinv x hx]
      have hstate_eq : state3 e u0 0 x = val +
          if e.1 < e.2.1 ∧ e.1 < n ∧ e.1 ≤ x ∧ x < e.2.1 then nxt - val else 0 := by
        dsimp only [state3, val, nxt, cu]
        have hs0 : ¬(e.1 < 0 ∧ 0 ≤ e.2.1) := by omega
        rw [ite_eq_right hs0]
        by_cases hxu : e.1 ≤ u0 ∧ u0 < e.2.1 <;> by_cases hxx : e.1 ≤ x ∧ x < e.2.1
        · have hxok : e.1 < e.2.1 ∧ e.1 < n ∧ e.1 ≤ x ∧ x < e.2.1 := ⟨by omega, by omega, hxx.1, hxx.2⟩
          simp [hxu, hxx, hxok]
        · simp [hxu, hxx]
        · have hxok : e.1 < e.2.1 ∧ e.1 < n ∧ e.1 ≤ x ∧ x < e.2.1 := ⟨by omega, by omega, hxx.1, hxx.2⟩
          simp [hxu, hxx, hxok]
        · simp [hxu, hxx]
      rw [hstate_eq]
      by_cases hc : (e.1 < e.2.1 && e.1 < n) = true
      · rw [ite_eq_left hc]
        have hc1 : e.1 < e.2.1 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
        have hc2 : e.1 < n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
        rw [prefSumArr_addDiffPair diffs e.1 e.2.1 _ hdsz hc2 hc1 x hx]
        simp only [hc1, hc2, true_and]
        by_cases hxx : e.1 ≤ x ∧ x < e.2.1 <;> simp [hxx] <;> ring
      · rw [ite_eq_right hc]
        have hnot : ¬(e.1 < e.2.1 ∧ e.1 < n ∧ e.1 ≤ x ∧ x < e.2.1) := by
          intro hq; apply hc; simp [hq.1, hq.2.1]
        rw [ite_eq_right hnot, add_zero]; ring
  have happly3 : ∀ (d : Nat) (u0 : Nat) (bucket : Array Nat) (sign : Int) (idx : Nat) (base : Int) (diffs : Array Int),
      bucket.size - idx = d → idx ≤ bucket.size → diffs.size = n + 1 →
      (∀ m ∈ bucket.toList, m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < n) →
      let res := Lower.NativeKernel.EarPureExt.applyBucket3Loop n u0 entries bucket sign idx base diffs
      res.2.size = n + 1 ∧
      ∀ x < n, res.1 + prefSumArr res.2 x = base + prefSumArr diffs x +
        ∑ p ∈ Finset.range (bucket.size - idx),
          (let e := entries.getD (bucket.getD (idx + p) 0) (0, 0, 0, 0, 0, 0)
           let cu := e.1 ≤ u0 && u0 < e.2.1
           let a0 : Int := if cu then e.2.2.2.1 else e.2.2.1
           let a1 : Int := if cu then e.2.2.2.2.1 else e.2.2.2.1
           let a2 : Int := if cu then e.2.2.2.2.2 else e.2.2.2.2.1
           let d0 := a1 - a0
           let d1 := a2 - a1
           sign * d0 + (if e.1 ≤ x ∧ x < e.2.1 then sign * (d1 - d0) else 0)) := by
    intro d
    induction d with
    | zero =>
      intro u0 bucket sign idx base diffs hd hidx hdsz hmem
      have hge : ¬(idx < bucket.size) := by omega
      unfold Lower.NativeKernel.EarPureExt.applyBucket3Loop
      rw [dite_eq_right hge]
      have hsub : bucket.size - idx = 0 := by omega
      simp [hsub, hdsz]
    | succ d ih =>
      intro u0 bucket sign idx base diffs hd hidx hdsz hmem
      have hlt : idx < bucket.size := by omega
      unfold Lower.NativeKernel.EarPureExt.applyBucket3Loop
      rw [dite_eq_left hlt]
      dsimp only
      set m := bucket[idx]
      have hm_get : bucket.getD idx 0 = m := array_getD_eq bucket idx 0 hlt
      set e := entries.getD m (0, 0, 0, 0, 0, 0)
      have hm_mem : m ∈ bucket.toList := Array.getElem_mem_toList hlt
      obtain ⟨hm_lt, hm_ij, hm_in⟩ := hmem m hm_mem
      have hi_lt : e.1 < n := hm_in
      have hij : e.1 < e.2.1 := hm_ij
      obtain ⟨ih1, ih2⟩ := ih u0 bucket sign (idx + 1) _ _ (by omega) hlt
        (addDiffPair_size diffs e.1 e.2.1 _ hdsz) hmem
      refine ⟨ih1, fun x hx => ?_⟩
      rw [ih2 x hx, prefSumArr_addDiffPair diffs e.1 e.2.1 _ hdsz hi_lt hij x hx]
      have hlen : bucket.size - idx = (bucket.size - (idx + 1)) + 1 := by omega
      rw [hlen, Finset.sum_range_succ']
      have hm_get0 : bucket.getD (idx + 0) 0 = m := hm_get
      have hshift : ∀ p, bucket.getD (idx + 1 + p) 0 = bucket.getD (idx + (p + 1)) 0 := fun p => by
        congr 1; omega
      simp_rw [hm_get0, hshift]
      ring
  have happly3_0 : ∀ (u0 : Nat) (bucket : Array Nat) (sign : Int) (base : Int) (diffs : Array Int),
      diffs.size = n + 1 →
      (∀ m ∈ bucket.toList, m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < n) →
      let res := Lower.NativeKernel.EarPureExt.applyBucket3Loop n u0 entries bucket sign 0 base diffs
      res.2.size = n + 1 ∧
      ∀ x < n, res.1 + prefSumArr res.2 x = base + prefSumArr diffs x +
        bucketSum bucket (fun k =>
          let e := entries.getD k (0, 0, 0, 0, 0, 0)
          let cu := e.1 ≤ u0 && u0 < e.2.1
          let a0 : Int := if cu then e.2.2.2.1 else e.2.2.1
          let a1 : Int := if cu then e.2.2.2.2.1 else e.2.2.2.1
          let a2 : Int := if cu then e.2.2.2.2.2 else e.2.2.2.2.1
          let d0 := a1 - a0
          let d1 := a2 - a1
          sign * d0 + (if e.1 ≤ x ∧ x < e.2.1 then sign * (d1 - d0) else 0)) := by
    intro u0 bucket sign base diffs hdsz hmem
    obtain ⟨h1, h2⟩ := happly3 bucket.size u0 bucket sign 0 base diffs (Nat.sub_zero _) (Nat.zero_le _) hdsz hmem
    exact ⟨h1, fun x hx => by simpa only [Nat.sub_zero, zero_add, bucketSum] using h2 x hx⟩
  have hstep3 : ∀ (u0 v0 : Nat) (hv0 : v0 < n) (base : Int) (diffs : Array Int),
      diffs.size = n + 1 →
      (∀ x < n, base + prefSumArr diffs x = ∑ k : Fin entries.size, state3 entries[k] u0 v0 x) →
      let p1 := Lower.NativeKernel.EarPureExt.applyBucket3Loop n u0 entries (starts.getD v0 #[]) 1 0 base diffs
      let p2 := Lower.NativeKernel.EarPureExt.applyBucket3Loop n u0 entries (ends.getD v0 #[]) (-1) 0 p1.1 p1.2
      p2.2.size = n + 1 ∧
      ∀ x < n, p2.1 + prefSumArr p2.2 x = ∑ k : Fin entries.size, term3 entries[k] u0 v0 x := by
    intro u0 v0 hv0 base diffs hdsz hinv
    have hmem_s : ∀ m ∈ (starts.getD v0 #[]).toList,
        m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < n := by
      intro m hm
      have h123 := hms v0 hv0 m hm
      change m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 = v0 at h123
      exact ⟨h123.1, h123.2.1, by rw [h123.2.2]; exact hv0⟩
    have hmem_e : ∀ m ∈ (ends.getD v0 #[]).toList,
        m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < n := by
      intro m hm
      have h123 := hme v0 hv0 m hm
      change m < entries.size ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).1 < (entries.getD m (0, 0, 0, 0, 0, 0)).2.1 ∧ (entries.getD m (0, 0, 0, 0, 0, 0)).2.1 = v0 at h123
      exact ⟨h123.1, h123.2.1, by omega⟩
    obtain ⟨h1, hp1⟩ := happly3_0 u0 (starts.getD v0 #[]) 1 base diffs hdsz hmem_s
    obtain ⟨h2, hp2⟩ := happly3_0 u0 (ends.getD v0 #[]) (-1) _ _ h1 hmem_e
    refine ⟨h2, fun x hx => ?_⟩
    rw [hp2 x hx, hp1 x hx, hinv x hx, hsb v0 hv0, heb v0 hv0]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : entries.getD k.val (0, 0, 0, 0, 0, 0) = entries[k] :=
      array_getD_eq entries k.val (0, 0, 0, 0, 0, 0) k.isLt
    rw [hk_eq]
    exact step3_cell entries[k] u0 v0 x
  have hstate3_succ : ∀ e u0 v0 x, state3 e u0 (v0 + 1) x = term3 e u0 v0 x := by
    intro e u0 v0 x
    dsimp only [state3, term3]
    by_cases h1 : e.1 ≤ v0 ∧ v0 < e.2.1
    · have h2 : e.1 < v0 + 1 ∧ v0 + 1 ≤ e.2.1 := by omega
      rw [ite_eq_left h2, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1.1, decide_eq_true h1.2⟩)]
      by_cases hu : e.1 ≤ u0 ∧ u0 < e.2.1 <;> by_cases hx : e.1 ≤ x ∧ x < e.2.1 <;> simp [hu, hx]
    · have h2 : ¬(e.1 < v0 + 1 ∧ v0 + 1 ≤ e.2.1) := by omega
      have hbv : ¬((e.1 ≤ v0 && v0 < e.2.1) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1
      rw [ite_eq_right h2, ite_eq_right hbv]
      by_cases hu : e.1 ≤ u0 ∧ u0 < e.2.1 <;> by_cases hx : e.1 ≤ x ∧ x < e.2.1 <;> simp [hu, hx]
  have hsweepV : ∀ (d : Nat) (u0 v0 : Nat) (base : Int) (diffs : Array Int),
      n - v0 = d → v0 ≤ n → diffs.size = n + 1 →
      (∀ x < n, base + prefSumArr diffs x = ∑ k : Fin entries.size, state3 entries[k] u0 v0 x) →
      Lower.NativeKernel.EarPureExt.sweepSym3VLoop n u0 entries starts ends thresh v0 base diffs = true →
      ∀ b c : Fin n, u0 ≤ b.val → v0 ≤ b.val → b.val ≤ c.val →
        thresh ≤ ∑ k : Fin entries.size, term3 entries[k] u0 b.val c.val := by
    intro d
    induction d with
    | zero =>
      intro u0 v0 base diffs hd hv0 hdsz hinv hloop b c _ hvb
      omega
    | succ d ih =>
      intro u0 v0 base diffs hd hv0 hdsz hinv hloop
      have hlt : v0 < n := by omega
      unfold Lower.NativeKernel.EarPureExt.sweepSym3VLoop at hloop
      rw [ite_eq_left hlt] at hloop
      dsimp only at hloop
      obtain ⟨hdsz2, hp2⟩ := hstep3 u0 v0 hlt base diffs hdsz hinv
      by_cases huv : u0 ≤ v0
      · rw [ite_eq_left huv] at hloop
        split_ifs at hloop with hok
        · have hrest := ih u0 (v0 + 1) _ _ (by omega) hlt hdsz2
            (fun x hx => by simp_rw [hstate3_succ]; exact hp2 x hx) hloop
          intro b c hub hvb hbc
          by_cases hbv : b.val = v0
          · rw [hbv]
            have hc := checkPrefSweepLoop_sound n v0 _ thresh _ hok c.val c.isLt (by rw [← hbv]; exact hbc)
            rw [hp2 c.val c.isLt] at hc
            exact hc
          · exact hrest b c hub (by omega) hbc
      · rw [ite_eq_right huv, ite_eq_left rfl] at hloop
        have hrest := ih u0 (v0 + 1) _ _ (by omega) hlt hdsz2
          (fun x hx => by simp_rw [hstate3_succ]; exact hp2 x hx) hloop
        intro b c hub hvb hbc
        have hne : b.val ≠ v0 := fun hbv => huv (hbv ▸ hub)
        exact hrest b c hub (by omega) hbc
  have hsweepU : ∀ (d : Nat) (u0 : Nat), n - u0 = d → u0 ≤ n →
      Lower.NativeKernel.EarPureExt.sweepSym3ULoop n entries starts ends thresh u0 = true →
      ∀ a b c : Fin n, u0 ≤ a.val → a.val ≤ b.val → b.val ≤ c.val →
        thresh ≤ ∑ k : Fin entries.size, term3 entries[k] a.val b.val c.val := by
    intro d
    induction d with
    | zero =>
      intro u0 hd hu0 hloop a _ _ hua
      omega
    | succ d ih =>
      intro u0 hd hu0 hloop
      have hlt : u0 < n := by omega
      unfold Lower.NativeKernel.EarPureExt.sweepSym3ULoop at hloop
      rw [ite_eq_left hlt] at hloop
      dsimp only at hloop
      split_ifs at hloop with hok
      · obtain ⟨hi_sz, hi_eq⟩ := hinit3 entries.size u0 0 0 (Array.replicate (n + 1) 0) (Nat.sub_zero _) (Nat.zero_le _) (by simp)
          (fun x hx => by
            have h0 : ∀ y ∈ Finset.range (x + 1), (Array.replicate (n + 1) (0 : Int)).getD y 0 = 0 := fun y hy =>
              array_getD_replicate (n + 1) 0 0 y (by have := Finset.mem_range.mp hy; omega)
            rw [prefSumArr, Finset.sum_congr rfl h0]; simp)
        have hU := hsweepV n u0 0 _ _ (Nat.sub_zero _) (Nat.zero_le _) hi_sz hi_eq hok
        have hrest := ih (u0 + 1) (by omega) hlt hloop
        intro a b c hua hab hbc
        by_cases hau : a.val = u0
        · rw [hau]
          exact hU b c (hau ▸ hab) (Nat.zero_le _) hbc
        · exact hrest a b c (by omega) hab hbc
  have hall := hsweepU n 0 (Nat.sub_zero _) (Nat.zero_le _) h
  have hperm : ∀ a b c : Fin n,
      a.val ≤ b.val ∧ b.val ≤ c.val →
      (∑ k : Fin entries.size, term3 entries[k] u.val v.val w.val) =
      (∑ k : Fin entries.size, term3 entries[k] a.val b.val c.val) →
      thresh ≤ ∑ k : Fin entries.size, term3 entries[k] u.val v.val w.val := by
    intro a b c ⟨hab, hbc⟩ heq
    rw [heq]
    exact hall a b c (Nat.zero_le _) hab hbc
  by_cases huv : u.val ≤ v.val
  · by_cases hvw : v.val ≤ w.val
    · exact hall u v w (Nat.zero_le _) huv hvw
    · by_cases huw : u.val ≤ w.val
      · exact hperm u w v ⟨huw, by omega⟩ (Finset.sum_congr rfl fun k _ => term3_perm entries[k] (by omega))
      · exact hperm w u v ⟨by omega, huv⟩ (Finset.sum_congr rfl fun k _ => term3_perm entries[k] (by omega))
  · by_cases huw : u.val ≤ w.val
    · exact hperm v u w ⟨by omega, huw⟩ (Finset.sum_congr rfl fun k _ => term3_perm entries[k] (by omega))
    · by_cases hvw : v.val ≤ w.val
      · exact hperm v w u ⟨hvw, by omega⟩ (Finset.sum_congr rfl fun k _ => term3_perm entries[k] (by omega))
      · exact hperm w v u ⟨by omega, by omega⟩ (Finset.sum_congr rfl fun k _ => term3_perm entries[k] (by omega))

/-! #### Fast `checkFast` and `allFast` with sound implications -/

private def sumToNatAux (v : Array ℤ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sumToNatAux v k (acc + (v.getD k 0).toNat)

private def unitBudget : ℚ := (graphScale : ℚ) * Root.cap ^ 2

private def budgetFast (v : Array ℤ) : ℚ :=
  ((sumToNatAux v 112 0 : ℕ) : ℚ) * unitBudget

private theorem sumToNatAux_eq (v : Array ℤ) (k acc : ℕ) :
    sumToNatAux v k acc = acc + ∑ i ∈ Finset.range k, (v.getD i 0).toNat := by
  induction k generalizing acc with
  | zero => simp [sumToNatAux]
  | succ k ih =>
    rw [sumToNatAux, ih, Finset.sum_range_succ]
    omega

private theorem budgetFast_eq (v : Array ℤ) : budgetFast v = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget (weights v) := by
  unfold budgetFast unitBudget DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled weights
  rw [sumToNatAux_eq v 112 0, zero_add]
  have hnat : ∑ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod, (Vector.ofFn (fun i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod => (v.getD i.val 0).toNat)).get e * graphScale =
      (∑ i ∈ Finset.range 112, (v.getD i 0).toNat) * graphScale := by
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hve : (Vector.ofFn (fun i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod => (v.getD i.val 0).toNat)).get e = (v.getD e.val 0).toNat := by
      change (Vector.ofFn (fun i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod => (v.getD i.val 0).toNat))[e.val] = _
      rw [Vector.getElem_ofFn]
    rw [hve]
  have hcast : ∑ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod, ((((Vector.ofFn (fun i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod => (v.getD i.val 0).toNat)).get e * graphScale : ℕ) : ℤ) : ℚ) =
      ((∑ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod, (Vector.ofFn (fun i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod => (v.getD i.val 0).toNat)).get e * graphScale : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast, hnat]
  push_cast; ring

@[no_expose] private def signedCoeffStatusFast (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (limit : ℚ) : Bool :=
  let thresh := Int.ceil ((limit + 1) * signedScale)
  match k with
  | .gram => Lower.NativeKernel.EarPureExt.checkSymInt2Sweep2 17 (signedGramEntries17 a) thresh
  | .cubic => Lower.NativeKernel.EarPureExt.checkSymInt3Sweep 17 (signedCubicEntries17 a) thresh
  | .quartic => Lower.NativeKernel.Simplex.checkSymInt4 17 (signedQuarticEntries17 a) thresh

private theorem signedCoeffStatusFast_sound (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (limit : ℚ)
    (h : signedCoeffStatusFast k a limit = true) :
    signedCoeffStatus k a limit = true := by
  rw [signedCoeffStatus_eq_native]
  unfold signedCoeffStatusFast at h
  unfold signedCoeffStatusNative
  cases k with
  | gram =>
    dsimp only at h ⊢
    exact (Lower.Classification.NativeBridge.checkSymInt2_iff _ _ _).mpr
      (checkSymInt2Sweep2_sound 17 (signedGramEntries17 a) _ h)
  | cubic =>
    dsimp only at h ⊢
    exact (Lower.Classification.NativeBridge.checkSymInt3_iff _ _ _).mpr
      (checkSymInt3Sweep_sound 17 (signedCubicEntries17 a) _ h)
  | quartic => exact h

def check (w : Slot→ℕ) (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (v : Array ℤ) : Bool :=
  let f:=triangles w
  let t:=graphTable f
  let c:=weights v
  let a:=terminal t c
  decide (v.size=112 ∧ (∀ j : Fin v.size,0<v[j.val]) ∧ f.size=26 ∧ (∀ j,row (t.get j)∈annulus w)) &&
    (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (certificate t c a) &&
      signedCoeffStatus k a (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget c))

@[no_expose] private def upperPairsFlat17 : Array (Nat × Nat × Nat) :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.map fun p => (p.1.val, p.2.val, (Bridge.Receiver.BridgeLeaf.Ring.mode p).val)

private theorem upperPairsFlat17_size : upperPairsFlat17.size = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17.size := by
  simp [upperPairsFlat17]

private theorem addFlatSym_spec (n : Nat) (flat : Array Int) (a b : Nat) (inc : Int)
    (hsz : flat.size = n * n) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    let flat' := Lower.NativeKernel.EarPureExt.addFlatSym n flat a b inc
    flat'.size = n * n ∧
    ∀ i j : Nat, i < n → j < n →
      flat'.getD (i * n + j) 0 =
        flat.getD (i * n + j) 0 + if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then inc else 0 := by
  dsimp only [Lower.NativeKernel.EarPureExt.addFlatSym]
  have hab_lt : a * n + b < flat.size := by rw [hsz]; exact flat_idx_lt ha hb
  have hba_lt : b * n + a < (flat.set! (a * n + b) (flat.getD (a * n + b) 0 + inc)).size := by
    rw [Array.size_set!, hsz]; exact flat_idx_lt hb ha
  have hsz' : ((flat.set! (a * n + b) (flat.getD (a * n + b) 0 + inc)).set! (b * n + a)
      ((flat.set! (a * n + b) (flat.getD (a * n + b) 0 + inc)).getD (b * n + a) 0 + inc)).size = n * n := by
    rw [Array.size_set!, Array.size_set!, hsz]
  refine ⟨hsz', fun i j hi hj => ?_⟩
  rw [flat_getD_set! _ (i * n + j) (b * n + a) _ hba_lt]
  rw [flat_getD_set! _ (b * n + a) (a * n + b) _ hab_lt]
  rw [flat_getD_set! _ (i * n + j) (a * n + b) _ hab_lt]
  have hba_ne_ab : b * n + a ≠ a * n + b := by
    intro h
    have heq := (flat_idx_inj ha hb).mp h
    exact hab heq.1.symm
  rw [ite_eq_right hba_ne_ab]
  have heq1 : (i * n + j = a * n + b) ↔ (i = a ∧ j = b) := flat_idx_inj hj hb
  have heq2 : (i * n + j = b * n + a) ↔ (i = b ∧ j = a) := flat_idx_inj hj ha
  by_cases h1 : i = a ∧ j = b
  · have h2 : ¬(i = b ∧ j = a) := fun h => hab (h1.1.symm.trans h.1)
    have h1' : i * n + j = a * n + b := heq1.mpr h1
    have h2' : i * n + j ≠ b * n + a := fun h => h2 (heq2.mp h)
    rcases h1 with ⟨rfl, rfl⟩
    rw [ite_eq_right h2', ite_eq_left h1', ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
  · by_cases h2 : i = b ∧ j = a
    · have h2' : i * n + j = b * n + a := heq2.mpr h2
      rcases h2 with ⟨rfl, rfl⟩
      rw [ite_eq_left h2', ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
    · have h1' : i * n + j ≠ a * n + b := fun h => h1 (heq1.mp h)
      have h2' : i * n + j ≠ b * n + a := fun h => h2 (heq2.mp h)
      rw [ite_eq_right h2', ite_eq_right h1', ite_eq_right (by rintro (h | h) <;> [exact h1 h; exact h2 h]), add_zero]

private theorem getD_eq_getInternal {α : Type _} (a : Array α) (i : Nat) (d : α) :
    (if h : i < a.size then a.getInternal i h else d) = a.getD i d := rfl

private theorem buildInputFlat_inv (w : Slot → ℕ) (hf : (triangles w).size = 26) (v : Array ℤ) :
    let tbl := (triangles w).map fun tr => (tr.1.val, tr.2.1.val, tr.2.2.val)
    SymFlatInv 69 (Lower.NativeKernel.EarPureExt.buildInputFlat tbl v)
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input (graphTable (triangles w)) (weights v)) := by
  intro tbl
  let t := graphTable (triangles w)
  let c := weights v
  let sc : Int := graphScale
  let termVal : Nat → Nat → Nat → Int := fun i j e =>
    if he : e < 112 then
      let ed := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, he⟩
      if ed.1 ≠ ed.2 then
        if (ed.1.val = i ∧ ed.2.val = j) ∨ (ed.2.val = i ∧ ed.1.val = j) then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled c ⟨e, he⟩ else 0
      else 0
    else 0
  have htbl_sz : tbl.size = 26 := by simp [tbl, hf]
  have hloop1 : ∀ (d : Nat) (e : Nat) (flat : Array Int),
      78 - e = d → e ≤ 78 → flat.size = 69 * 69 →
      (∀ i j : Nat, i < 69 → j < 69 →
        flat.getD (i * 69 + j) 0 = ∑ k ∈ Finset.range e, termVal i j k) →
      (Lower.NativeKernel.EarPureExt.buildInputFlatLoop1 tbl v sc e flat).size = 69 * 69 ∧
      ∀ i j : Nat, i < 69 → j < 69 →
        (Lower.NativeKernel.EarPureExt.buildInputFlatLoop1 tbl v sc e flat).getD (i * 69 + j) 0 =
          ∑ k ∈ Finset.range 78, termVal i j k := by
    intro d
    induction d with
    | zero =>
      intro e flat hd he hsz hget
      have hee : e = 78 := by omega
      unfold Lower.NativeKernel.EarPureExt.buildInputFlatLoop1
      rw [ite_eq_right (by omega : ¬(e < 78))]
      subst hee
      exact ⟨hsz, hget⟩
    | succ d ih =>
      intro e flat hd he hsz hget
      have hlt : e < 78 := by omega
      unfold Lower.NativeKernel.EarPureExt.buildInputFlatLoop1
      rw [ite_eq_left hlt]
      dsimp only
      rw [getD_eq_getInternal tbl (e / 3) (0, 0, 0)]
      have hj : e / 3 < 26 := by omega
      have htr : tbl.getD (e / 3) (0, 0, 0) =
          ((triangles w)[e / 3].1.val, (triangles w)[e / 3].2.1.val, (triangles w)[e / 3].2.2.val) := by
        rw [array_getD_eq tbl (e / 3) (0, 0, 0) (by rw [htbl_sz]; exact hj)]
        simp [tbl]
      have hget_t : t.get ⟨e / 3, hj⟩ = (triangles w)[e / 3] := by
        change (Vector.ofFn fun i : Fin 26 => (triangles w).getD i.val (0, 0, 0))[e / 3] = _
        rw [Vector.getElem_ofFn, array_getD_eq _ _ _ (by rw [hf]; exact hj)]
      have hed : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, by omega⟩ =
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.center (faceSite t ⟨e / 3, hj⟩ ((e : ℕ) : Fin 3)), DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.witness ⟨e / 3, hj⟩) := by
        simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge, hlt]
      have he1_val : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, by omega⟩).1.val =
          17 + if e % 3 == 0 then (triangles w)[e / 3].1.val
               else if e % 3 == 1 then (triangles w)[e / 3].2.1.val
               else (triangles w)[e / 3].2.2.val := by
        rw [hed, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.center, faceSite, hget_t]
        dsimp only
        have hfin : ((e : ℕ) : Fin 3).val = e % 3 := Fin.val_natCast e 3
        rcases Nat.mod_lt e (by decide : 0 < 3) with hmod
        have hcases : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
        rcases hcases with hm | hm | hm
        · have h0 : ((e : ℕ) : Fin 3) = 0 := Fin.ext (by simpa [hfin] using hm)
          simp [h0, hm]
        · have h1 : ((e : ℕ) : Fin 3) = 1 := Fin.ext (by simpa [hfin] using hm)
          simp [h1, hm]
        · have h2 : ((e : ℕ) : Fin 3) = 2 := Fin.ext (by simpa [hfin] using hm)
          simp [h2, hm]
      have he2_val : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, by omega⟩).2.val = 43 + e / 3 := by
        rw [hed]; rfl
      have hc_lt : (if e % 3 == 0 then (triangles w)[e / 3].1.val
                    else if e % 3 == 1 then (triangles w)[e / 3].2.1.val
                    else (triangles w)[e / 3].2.2.val) < 26 := by
        split_ifs
        · exact (triangles w)[e / 3].1.isLt
        · exact (triangles w)[e / 3].2.1.isLt
        · exact (triangles w)[e / 3].2.2.isLt
      have ha_lt : 17 + (if e % 3 == 0 then (triangles w)[e / 3].1.val
                         else if e % 3 == 1 then (triangles w)[e / 3].2.1.val
                         else (triangles w)[e / 3].2.2.val) < 69 := by omega
      have hb_lt : 43 + e / 3 < 69 := by omega
      have hab_ne : 17 + (if e % 3 == 0 then (triangles w)[e / 3].1.val
                          else if e % 3 == 1 then (triangles w)[e / 3].2.1.val
                          else (triangles w)[e / 3].2.2.val) ≠ 43 + e / 3 := by omega
      have hed_ne : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, by omega⟩).1 ≠ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, by omega⟩).2 := by
        intro heq
        exact hab_ne (by simpa only [he1_val, he2_val] using congrArg (fun x : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Node => x.val) heq)
      have hc_eq : (c.get ⟨e, by omega⟩ : Nat) = (v.getD e 0).toNat := by
        change (Vector.ofFn fun i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod => (v.getD i.val 0).toNat)[e] = _
        rw [Vector.getElem_ofFn]
      have hsc_eq : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled c ⟨e, by omega⟩ = ((v.getD e 0).toNat : Int) * sc := by
        unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled
        rw [hc_eq]
        rfl
      by_cases hw0 : ((v.getD e 0).toNat == 0) = true
      · rw [ite_eq_left hw0]
        have hw0' : (v.getD e 0).toNat = 0 := beq_iff_eq.mp hw0
        apply ih (e + 1) flat (by omega) (by omega) hsz
        intro i j hi hj
        rw [Finset.sum_range_succ, hget i j hi hj]
        have hterm0 : termVal i j e = 0 := by
          simp only [termVal, show e < 112 by omega, dite_true, hed_ne, ne_eq, not_false_eq_true, hsc_eq, hw0']
          simp
        rw [hterm0, add_zero]
      · rw [ite_eq_right hw0]
        rw [htr]
        dsimp only
        set ca := if e % 3 == 0 then (triangles w)[e / 3].1.val
                  else if e % 3 == 1 then (triangles w)[e / 3].2.1.val
                  else (triangles w)[e / 3].2.2.val
        obtain ⟨hsz', hget'⟩ := addFlatSym_spec 69 flat (17 + ca) (43 + e / 3)
          (((v.getD e 0).toNat : Int) * sc) hsz ha_lt hb_lt hab_ne
        apply ih (e + 1) _ (by omega) (by omega) hsz'
        intro i j hi hj
        rw [hget' i j hi hj, hget i j hi hj, Finset.sum_range_succ]
        have hterm1 : termVal i j e =
            if i = 17 + ca ∧ j = 43 + e / 3 ∨ i = 43 + e / 3 ∧ j = 17 + ca then
              ((v.getD e 0).toNat : Int) * sc
            else 0 := by
          simp only [termVal, show e < 112 by omega, dite_true, hed_ne, ne_eq, not_false_eq_true, ite_true,
            he1_val, he2_val, hsc_eq]
          simp only [eq_comm]
        rw [hterm1]
  have hloop2 : ∀ (d : Nat) (s : Nat) (flat : Array Int),
      34 - s = d → s ≤ 34 → flat.size = 69 * 69 →
      (∀ i j : Nat, i < 69 → j < 69 →
        flat.getD (i * 69 + j) 0 = ∑ k ∈ Finset.range (78 + s), termVal i j k) →
      (Lower.NativeKernel.EarPureExt.buildInputFlatLoop2 v sc s flat).size = 69 * 69 ∧
      ∀ i j : Nat, i < 69 → j < 69 →
        (Lower.NativeKernel.EarPureExt.buildInputFlatLoop2 v sc s flat).getD (i * 69 + j) 0 =
          ∑ k ∈ Finset.range 112, termVal i j k := by
    intro d
    induction d with
    | zero =>
      intro s flat hd hs hsz hget
      have hse : s = 34 := by omega
      unfold Lower.NativeKernel.EarPureExt.buildInputFlatLoop2
      rw [dite_eq_right (by omega : ¬(s < 34))]
      subst hse
      exact ⟨hsz, hget⟩
    | succ d ih =>
      intro s flat hd hs hsz hget
      have hlt : s < 34 := by omega
      unfold Lower.NativeKernel.EarPureExt.buildInputFlatLoop2
      rw [dite_eq_left hlt]
      dsimp only
      set e := 78 + s
      have he_lt : e < 112 := by omega
      have hsub : e - 78 = s := by omega
      have hho : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.handover ⟨e, he_lt⟩).val = s / 2 := by
        simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.handover, hsub]
        change ((s / 2 : Nat) % 17) = s / 2
        exact Nat.mod_eq_of_lt (by omega)
      have hnear : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.nearOwner ⟨e, he_lt⟩).val =
          if s % 2 == 0 then s / 2 else (s / 2 + 1) % 17 := by
        simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.nearOwner, hsub]
        by_cases hm : s % 2 = 0
        · simp [hm, hho]
        · have hm' : (s % 2 == 0) = false := beq_false_of_ne hm
          simp only [hm, hm', ite_false, Bool.false_eq_true]
          change ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.handover ⟨e, he_lt⟩).val + (1 : Slot).val) % 17 = _
          rw [hho]
          rfl
      have hed : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, he_lt⟩ =
          (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.center (originalOwner (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.nearOwner ⟨e, he_lt⟩)),
           DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qNode (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.handover ⟨e, he_lt⟩)) := by
        simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge, show ¬(e < 78) by omega]
      have he1_val : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, he_lt⟩).1.val =
          26 + if s % 2 == 0 then s / 2 else (s / 2 + 1) % 17 := by
        rw [hed]
        change 17 + (9 + (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.nearOwner ⟨e, he_lt⟩).val) = _
        rw [hnear]; omega
      have he2_val : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, he_lt⟩).2.val = s / 2 := by
        rw [hed]; exact hho
      have ha_lt : 26 + (if s % 2 == 0 then s / 2 else (s / 2 + 1) % 17) < 69 := by
        split_ifs
        · omega
        · have := Nat.mod_lt (s / 2 + 1) (by decide : 0 < 17); omega
      have hb_lt : s / 2 < 69 := by omega
      have hab_ne : 26 + (if s % 2 == 0 then s / 2 else (s / 2 + 1) % 17) ≠ s / 2 := by omega
      have hed_ne : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, he_lt⟩).1 ≠ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨e, he_lt⟩).2 := by
        intro heq
        exact hab_ne (by simpa only [he1_val, he2_val] using congrArg (fun x : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Node => x.val) heq)
      have hc_eq : (c.get ⟨e, he_lt⟩ : Nat) = (v.getD e 0).toNat := by
        change (Vector.ofFn fun i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod => (v.getD i.val 0).toNat)[e] = _
        rw [Vector.getElem_ofFn]
      have hsc_eq : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled c ⟨e, he_lt⟩ = ((v.getD e 0).toNat : Int) * sc := by
        unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled
        rw [hc_eq]; rfl
      by_cases hw0 : ((v.getD e 0).toNat == 0) = true
      · rw [ite_eq_left hw0]
        have hw0' : (v.getD e 0).toNat = 0 := beq_iff_eq.mp hw0
        apply ih (s + 1) flat (by omega) (by omega) hsz
        intro i j hi hj
        rw [show 78 + (s + 1) = e + 1 by omega, Finset.sum_range_succ, hget i j hi hj]
        have hterm0 : termVal i j e = 0 := by
          simp only [termVal, he_lt, dite_true, hed_ne, ne_eq, not_false_eq_true, hsc_eq, hw0']
          simp
        rw [hterm0, add_zero]
      · rw [ite_eq_right hw0]
        set near := if s % 2 == 0 then s / 2 else (s / 2 + 1) % 17
        obtain ⟨hsz', hget'⟩ := addFlatSym_spec 69 flat (26 + near) (s / 2)
          (((v.getD e 0).toNat : Int) * sc) hsz ha_lt hb_lt hab_ne
        apply ih (s + 1) _ (by omega) (by omega) hsz'
        intro i j hi hj
        rw [show 78 + (s + 1) = e + 1 by omega, Finset.sum_range_succ, hget' i j hi hj, hget i j hi hj]
        have hterm2 : termVal i j e =
            if i = 26 + near ∧ j = s / 2 ∨ i = s / 2 ∧ j = 26 + near then
              ((v.getD e 0).toNat : Int) * sc
            else 0 := by
          simp only [termVal, he_lt, dite_true, hed_ne, ne_eq, not_false_eq_true, ite_true,
            he1_val, he2_val, hsc_eq]
          simp only [eq_comm]
        rw [hterm2]
  obtain ⟨hsz1, hget1⟩ := hloop1 (78 - 0) 0 (Array.replicate (69 * 69) 0) rfl (by omega) (by simp)
    (fun i j hi hj => by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact array_getD_replicate (69 * 69) 0 0 (i * 69 + j) (flat_idx_lt hi hj))
  obtain ⟨hsz2, hget2⟩ := hloop2 (34 - 0) 0 _ rfl (by omega) hsz1
    (fun i j hi hj => by simpa using hget1 i j hi hj)
  refine ⟨hsz2, tableShape_tableOfMatrix _, input_wellFormed t c, fun i j hi hj => ?_⟩
  change (Lower.NativeKernel.EarPureExt.buildInputFlatLoop2 v sc 0
    (Lower.NativeKernel.EarPureExt.buildInputFlatLoop1 tbl v sc 0 (Array.replicate (69 * 69) 0))).getD (i * 69 + j) 0 = _
  rw [hget2 i j hi hj]
  have hinp : ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input t c).getD i #[]).getD j 0 =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled c) ⟨i, hi⟩ ⟨j, hj⟩ :=
    tableOfMatrix_getD (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.scaled c)) ⟨i, hi⟩ ⟨j, hj⟩
  rw [hinp, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.network, ← Fin.sum_univ_eq_sum_range (fun k => termVal i j k) 112]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk'⟩
  simp only [termVal, hk', dite_true]
  by_cases hed : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1 ≠ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2
  · rw [ite_eq_left hed, ite_eq_left hed]
    have hdisj : ¬((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1.val = i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2.val = j ∧
        (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2.val = i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1.val = j) := by
      rintro ⟨h1, _, h3, _⟩
      exact hed (Fin.ext (h1.trans h3.symm))
    have hc1 : ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1 = ⟨i, hi⟩ ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2 = ⟨j, hj⟩) ↔
        ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1.val = i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2.val = j) := by
      simp [Fin.ext_iff]
    have hc2 : ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1 = ⟨j, hj⟩ ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2 = ⟨i, hi⟩) ↔
        ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2.val = i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1.val = j) := by
      simp [Fin.ext_iff, and_comm]
    simp only [hc1, hc2]
    by_cases hA : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1.val = i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2.val = j
    · have hB : ¬((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2.val = i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1.val = j) :=
        fun h => hdisj ⟨hA.1, hA.2, h.1, h.2⟩
      rw [ite_eq_left (Or.inl hA), ite_eq_left hA, ite_eq_right hB, add_zero]
    · by_cases hB : (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).2.val = i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.edge t ⟨k, hk'⟩).1.val = j
      · rw [ite_eq_left (Or.inr hB), ite_eq_right hA, ite_eq_left hB, zero_add]
      · rw [ite_eq_right (by rintro (h | h) <;> [exact hA h; exact hB h]), ite_eq_right hA, ite_eq_right hB, add_zero]
  · rw [ite_eq_right hed, ite_eq_right hed]

private theorem checkFlatShapeWellFormedSupported_supported (n b : Nat) (flat : Array Int)
    (a : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table) (hinv : SymFlatInv n flat a)
    (hchk : Lower.NativeKernel.EarPureExt.checkFlatShapeWellFormedSupported n b flat = true) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported b (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := n) a) := by
  unfold Lower.NativeKernel.EarPureExt.checkFlatShapeWellFormedSupported at hchk
  obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hchk
  have hrow : ∀ i : Nat, i < n → ∀ j : Nat, j < n →
      Lower.NativeKernel.EarPureExt.checkFlatRowLoop n b i j flat = true →
      ∀ col, j ≤ col → col < n →
        (b ≤ i ∨ b ≤ col → flat.getD (i * n + col) 0 = 0) := by
    intro i _ j hj hrl
    have hgen : ∀ (d : Nat) (col : Nat), n - col = d → col ≤ n →
        Lower.NativeKernel.EarPureExt.checkFlatRowLoop n b i col flat = true →
        ∀ x, col ≤ x → x < n → (b ≤ i ∨ b ≤ x → flat.getD (i * n + x) 0 = 0) := by
      intro d
      induction d with
      | zero => intro col hd hc _ x hx1 hx2; omega
      | succ d ih =>
        intro col hd hc hloop x hx1 hx2
        have hlt : col < n := by omega
        unfold Lower.NativeKernel.EarPureExt.checkFlatRowLoop at hloop
        rw [dite_eq_left hlt] at hloop
        by_cases hok : (if (decide (b ≤ i) || decide (b ≤ col)) = true then
            flat.getD (i * n + col) 0 == 0
          else decide (0 ≤ flat.getD (i * n + col) 0) &&
            (flat.getD (i * n + col) 0 == flat.getD (col * n + i) 0)) = true
        · have hloop' : Lower.NativeKernel.EarPureExt.checkFlatRowLoop n b i (col + 1) flat = true := by
            simpa only [ite_eq_left hok] using hloop
          have hrest := ih (col + 1) (by omega) (by omega) hloop'
          by_cases hxc : x = col
          · subst hxc
            intro hbound
            have hb : (decide (b ≤ i) || decide (b ≤ x)) = true := by
              rcases hbound with hb' | hb' <;> simp [hb']
            rw [ite_eq_left hb] at hok
            exact beq_iff_eq.mp hok
          · exact hrest x (by omega) hx2
        · exfalso
          exact absurd hloop (by simpa only [ite_eq_right hok] using Bool.false_ne_true)
    exact hgen (n - j) j rfl (Nat.le_of_lt hj) hrl
  have hall_spec : ∀ (d : Nat) (i : Nat), n - i = d → i ≤ n →
      Lower.NativeKernel.EarPureExt.checkFlatAllLoop n b i flat = true →
      ∀ row col : Nat, i ≤ row → row < n → col < n →
        (b ≤ row ∨ b ≤ col → flat.getD (row * n + col) 0 = 0) := by
    intro d
    induction d with
    | zero => intro i hd hi _ row _ h1 h2; omega
    | succ d ih =>
      intro i hd hi hloop row col h1 h2 h3
      have hlt : i < n := by omega
      unfold Lower.NativeKernel.EarPureExt.checkFlatAllLoop at hloop
      rw [dite_eq_left hlt] at hloop
      cases hrl : Lower.NativeKernel.EarPureExt.checkFlatRowLoop n b i 0 flat <;> rw [hrl] at hloop
      · simp at hloop
      · simp only [ite_true] at hloop
        by_cases hri : row = i
        · subst hri
          exact hrow row hlt 0 (by omega) hrl col (Nat.zero_le _) h3
        · exact ih (i + 1) (by omega) (by omega) hloop row col (by omega) h2 h3
  intro i j hij
  have hz := hall_spec n 0 (Nat.sub_zero n) (Nat.zero_le n) hall i.val j.val (Nat.zero_le _) i.isLt j.isLt hij
  simpa [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView, hinv.2.2.2 i.val j.val i.isLt j.isLt] using hz

private theorem signedPriceIntFlat_gram (pos : Bool) (m : Fin 16) (b : ℕ) :
    Lower.NativeKernel.EarPureExt.signedPriceIntFlat 0 pos m.val b
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked = signedPriceInt .gram pos m b := by
  cases pos <;> rfl

private theorem signedPriceIntFlat_cubic (pos : Bool) (m : Fin 16) (b : ℕ) :
    Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m.val b
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked = signedPriceInt .cubic pos m b := by
  cases pos <;> rfl

private theorem mkEmpty_eq_empty {α : Type _} (n : Nat) : Array.mkEmpty (α := α) n = #[] := rfl

private theorem gram_entry_flat_eq (flat : Array Int) (a : Array (Array ℤ))
    (hinv : SymFlatInv 69 flat a) (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) :
    let val := flat.getD (p.1.val * 69 + p.2.val) 0
    let c : Int := 2 * (val.natAbs : Int)
    let pos := decide (0 ≤ val)
    let m := (Bridge.Receiver.BridgeLeaf.Ring.mode p).val
    (p.1.val, p.2.val,
      c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 0 pos m 0 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
      c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 0 pos m 1 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
      c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 0 pos m 2 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked) =
    (let v := (a.getD p.1.val #[]).getD p.2.val 0
     let c := 2 * (v.natAbs : ℤ)
     let pos := decide (0 ≤ v)
     let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
     (p.1.val, p.2.val, c * signedPriceInt .gram pos m 0,
       c * signedPriceInt .gram pos m 1, c * signedPriceInt .gram pos m 2)) := by
  have hp1 : p.1.val < 69 := by have := p.1.isLt; omega
  have hp2 : p.2.val < 69 := by have := p.2.isLt; omega
  have hval : flat.getD (p.1.val * 69 + p.2.val) 0 = (a.getD p.1.val #[]).getD p.2.val 0 :=
    hinv.2.2.2 p.1.val p.2.val hp1 hp2
  dsimp only
  rw [hval, signedPriceIntFlat_gram, signedPriceIntFlat_gram, signedPriceIntFlat_gram]

private theorem cubic_entry_flat_eq (flat : Array Int) (a : Array (Array ℤ))
    (hinv : SymFlatInv 69 flat a) (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) :
    let val := flat.getD (p.1.val * 69 + p.2.val) 0
    let c : Int := 2 * (val.natAbs : Int)
    let pos := decide (0 ≤ val)
    let m := (Bridge.Receiver.BridgeLeaf.Ring.mode p).val
    (p.1.val, p.2.val,
      c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 0 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
      c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 1 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
      c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 2 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
      c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 3 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked) =
    (let v := (a.getD p.1.val #[]).getD p.2.val 0
     let c := 2 * (v.natAbs : ℤ)
     let pos := decide (0 ≤ v)
     let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
     (p.1.val, p.2.val, c * signedPriceInt .cubic pos m 0, c * signedPriceInt .cubic pos m 1,
       c * signedPriceInt .cubic pos m 2, c * signedPriceInt .cubic pos m 3)) := by
  have hp1 : p.1.val < 69 := by have := p.1.isLt; omega
  have hp2 : p.2.val < 69 := by have := p.2.isLt; omega
  have hval : flat.getD (p.1.val * 69 + p.2.val) 0 = (a.getD p.1.val #[]).getD p.2.val 0 :=
    hinv.2.2.2 p.1.val p.2.val hp1 hp2
  dsimp only
  rw [hval, signedPriceIntFlat_cubic, signedPriceIntFlat_cubic, signedPriceIntFlat_cubic, signedPriceIntFlat_cubic]

private theorem signedGramEntriesFlatLoop_general (flat : Array Int) (a : Array (Array ℤ))
    (hinv : SymFlatInv 69 flat a) (arr : Array Bridge.Receiver.BridgeLeaf.Ring.Pair) :
    let up := arr.map fun p => (p.1.val, p.2.val, (Bridge.Receiver.BridgeLeaf.Ring.mode p).val)
    Lower.NativeKernel.EarPureExt.signedGramEntriesFlatLoop 69 flat
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked up 0 #[] =
    arr.map (fun p =>
      let v := (a.getD p.1.val #[]).getD p.2.val 0
      let c := 2 * (v.natAbs : ℤ)
      let pos := decide (0 ≤ v)
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      (p.1.val, p.2.val, c * signedPriceInt .gram pos m 0,
        c * signedPriceInt .gram pos m 1, c * signedPriceInt .gram pos m 2)) := by
  intro up
  let tgt := arr.map (fun p =>
    let v := (a.getD p.1.val #[]).getD p.2.val 0
    let c := 2 * (v.natAbs : ℤ)
    let pos := decide (0 ≤ v)
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, c * signedPriceInt .gram pos m 0,
      c * signedPriceInt .gram pos m 1, c * signedPriceInt .gram pos m 2))
  have hup_sz : up.size = arr.size := by simp [up]
  have htgt_sz : tgt.size = arr.size := by simp [tgt]
  have hgen : ∀ (d : Nat) (k : Nat) (acc : Array (Nat × Nat × Int × Int × Int)),
      up.size - k = d → k ≤ up.size → acc.size = k →
      (∀ idx (h1 : idx < acc.size) (h2 : idx < tgt.size), acc[idx]'h1 = tgt[idx]'h2) →
      let res := Lower.NativeKernel.EarPureExt.signedGramEntriesFlatLoop 69 flat
        Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked up k acc
      res.size = tgt.size ∧
      ∀ idx (h1 : idx < res.size) (h2 : idx < tgt.size), res[idx]'h1 = tgt[idx]'h2 := by
    intro d
    induction d with
    | zero =>
      intro k acc hd hk hasz hacc
      have hke : k = up.size := by omega
      unfold Lower.NativeKernel.EarPureExt.signedGramEntriesFlatLoop
      rw [dite_eq_right (by omega : ¬(k < up.size))]
      exact ⟨by rw [hasz, hke, hup_sz, ← htgt_sz], hacc⟩
    | succ d ih =>
      intro k acc hd hk hasz hacc
      have hlt : k < up.size := by omega
      unfold Lower.NativeKernel.EarPureExt.signedGramEntriesFlatLoop
      rw [dite_eq_left hlt]
      dsimp only
      have hk_b : k < arr.size := by simpa only [hup_sz] using hlt
      have hup_k : up[k]'hlt = (arr[k].1.val, arr[k].2.val, (Bridge.Receiver.BridgeLeaf.Ring.mode arr[k]).val) := by
        simp [up]
      have htgt_k : tgt[k]'(by rw [htgt_sz]; exact hk_b) =
          (let v := (a.getD arr[k].1.val #[]).getD arr[k].2.val 0
           let c := 2 * (v.natAbs : ℤ)
           let pos := decide (0 ≤ v)
           let m := Bridge.Receiver.BridgeLeaf.Ring.mode arr[k]
           (arr[k].1.val, arr[k].2.val, c * signedPriceInt .gram pos m 0,
             c * signedPriceInt .gram pos m 1, c * signedPriceInt .gram pos m 2)) := by
        simp [tgt]
      have hentry_eq : (let (i, j, m) := up[k]'hlt
          let val := flat.getD (i * 69 + j) 0
          let c : Int := 2 * (val.natAbs : Int)
          let pos := decide (0 ≤ val)
          (i, j,
            c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 0 pos m 0 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
            c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 0 pos m 1 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
            c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 0 pos m 2 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked)) =
          tgt[k]'(by rw [htgt_sz]; exact hk_b) := by
        rw [hup_k, htgt_k]
        exact gram_entry_flat_eq flat a hinv arr[k]
      apply ih (k + 1) _ (by omega) (by omega) (by rw [Array.size_push, hasz])
      intro idx hidx1 hidx2
      by_cases hi : idx < k
      · have hi_acc : idx < acc.size := by omega
        rw [Array.getElem_push_lt hi_acc]
        exact hacc idx hi_acc hidx2
      · have hiek : idx = k := by
          have : idx < acc.size + 1 := by simpa only [Array.size_push] using hidx1
          omega
        subst hiek
        have hsz_eq : idx = acc.size := hasz.symm
        subst hsz_eq
        simp only [Array.getElem_push_eq]
        exact hentry_eq
  obtain ⟨hsz, hget⟩ := hgen up.size 0 #[] (Nat.sub_zero _)
    (Nat.zero_le _) (by simp) (fun idx h1 _ => by simp at h1)
  apply Array.ext hsz
  intro i hi1 hi2
  exact hget i hi1 hi2

private theorem signedGramEntriesFlatLoop_eq (flat : Array Int) (a : Array (Array ℤ))
    (hinv : SymFlatInv 69 flat a) :
    Lower.NativeKernel.EarPureExt.signedGramEntriesFlatLoop 69 flat
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked upperPairsFlat17 0 #[] =
      signedGramEntries17 a := by
  unfold upperPairsFlat17
  exact signedGramEntriesFlatLoop_general flat a hinv DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17

private theorem signedCubicEntriesFlatLoop_general (flat : Array Int) (a : Array (Array ℤ))
    (hinv : SymFlatInv 69 flat a) (arr : Array Bridge.Receiver.BridgeLeaf.Ring.Pair) :
    let up := arr.map fun p => (p.1.val, p.2.val, (Bridge.Receiver.BridgeLeaf.Ring.mode p).val)
    Lower.NativeKernel.EarPureExt.signedCubicEntriesFlatLoop 69 flat
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked up 0 #[] =
    arr.map (fun p =>
      let v := (a.getD p.1.val #[]).getD p.2.val 0
      let c := 2 * (v.natAbs : ℤ)
      let pos := decide (0 ≤ v)
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      (p.1.val, p.2.val, c * signedPriceInt .cubic pos m 0, c * signedPriceInt .cubic pos m 1,
        c * signedPriceInt .cubic pos m 2, c * signedPriceInt .cubic pos m 3)) := by
  intro up
  let tgt := arr.map (fun p =>
    let v := (a.getD p.1.val #[]).getD p.2.val 0
    let c := 2 * (v.natAbs : ℤ)
    let pos := decide (0 ≤ v)
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, c * signedPriceInt .cubic pos m 0, c * signedPriceInt .cubic pos m 1,
      c * signedPriceInt .cubic pos m 2, c * signedPriceInt .cubic pos m 3))
  have hup_sz : up.size = arr.size := by simp [up]
  have htgt_sz : tgt.size = arr.size := by simp [tgt]
  have hgen : ∀ (d : Nat) (k : Nat) (acc : Array (Nat × Nat × Int × Int × Int × Int)),
      up.size - k = d → k ≤ up.size → acc.size = k →
      (∀ idx (h1 : idx < acc.size) (h2 : idx < tgt.size), acc[idx]'h1 = tgt[idx]'h2) →
      let res := Lower.NativeKernel.EarPureExt.signedCubicEntriesFlatLoop 69 flat
        Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked up k acc
      res.size = tgt.size ∧
      ∀ idx (h1 : idx < res.size) (h2 : idx < tgt.size), res[idx]'h1 = tgt[idx]'h2 := by
    intro d
    induction d with
    | zero =>
      intro k acc hd hk hasz hacc
      have hke : k = up.size := by omega
      unfold Lower.NativeKernel.EarPureExt.signedCubicEntriesFlatLoop
      rw [dite_eq_right (by omega : ¬(k < up.size))]
      exact ⟨by rw [hasz, hke, hup_sz, ← htgt_sz], hacc⟩
    | succ d ih =>
      intro k acc hd hk hasz hacc
      have hlt : k < up.size := by omega
      unfold Lower.NativeKernel.EarPureExt.signedCubicEntriesFlatLoop
      rw [dite_eq_left hlt]
      dsimp only
      have hk_b : k < arr.size := by simpa only [hup_sz] using hlt
      have hup_k : up[k]'hlt = (arr[k].1.val, arr[k].2.val, (Bridge.Receiver.BridgeLeaf.Ring.mode arr[k]).val) := by
        simp [up]
      have htgt_k : tgt[k]'(by rw [htgt_sz]; exact hk_b) =
          (let v := (a.getD arr[k].1.val #[]).getD arr[k].2.val 0
           let c := 2 * (v.natAbs : ℤ)
           let pos := decide (0 ≤ v)
           let m := Bridge.Receiver.BridgeLeaf.Ring.mode arr[k]
           (arr[k].1.val, arr[k].2.val, c * signedPriceInt .cubic pos m 0, c * signedPriceInt .cubic pos m 1,
             c * signedPriceInt .cubic pos m 2, c * signedPriceInt .cubic pos m 3)) := by
        simp [tgt]
      have hentry_eq : (let (i, j, m) := up[k]'hlt
          let val := flat.getD (i * 69 + j) 0
          let c : Int := 2 * (val.natAbs : Int)
          let pos := decide (0 ≤ val)
          (i, j,
            c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 0 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
            c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 1 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
            c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 2 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked,
            c * Lower.NativeKernel.EarPureExt.signedPriceIntFlat 1 pos m 3 Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked)) =
          tgt[k]'(by rw [htgt_sz]; exact hk_b) := by
        rw [hup_k, htgt_k]
        exact cubic_entry_flat_eq flat a hinv arr[k]
      apply ih (k + 1) _ (by omega) (by omega) (by rw [Array.size_push, hasz])
      intro idx hidx1 hidx2
      by_cases hi : idx < k
      · have hi_acc : idx < acc.size := by omega
        rw [Array.getElem_push_lt hi_acc]
        exact hacc idx hi_acc hidx2
      · have hiek : idx = k := by
          have : idx < acc.size + 1 := by simpa only [Array.size_push] using hidx1
          omega
        subst hiek
        have hsz_eq : idx = acc.size := hasz.symm
        subst hsz_eq
        simp only [Array.getElem_push_eq]
        exact hentry_eq
  obtain ⟨hsz, hget⟩ := hgen up.size 0 #[] (Nat.sub_zero _)
    (Nat.zero_le _) (by simp) (fun idx h1 _ => by simp at h1)
  apply Array.ext hsz
  intro i hi1 hi2
  exact hget i hi1 hi2

private theorem signedCubicEntriesFlatLoop_eq (flat : Array Int) (a : Array (Array ℤ))
    (hinv : SymFlatInv 69 flat a) :
    Lower.NativeKernel.EarPureExt.signedCubicEntriesFlatLoop 69 flat
      Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked upperPairsFlat17 0 #[] =
      signedCubicEntries17 a := by
  unfold upperPairsFlat17
  exact signedCubicEntriesFlatLoop_general flat a hinv DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.upperPairs17

@[inline, no_expose] private def checkGramFlat (tbl : Array (Nat × Nat × Nat)) (v : Array ℤ) (thresh : ℤ) : Bool :=
  Lower.NativeKernel.EarPureExt.checkPureFastFlat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked upperPairsFlat17 tbl 0 v thresh

@[inline, no_expose] private def checkCubicFlat (tbl : Array (Nat × Nat × Nat)) (v : Array ℤ) (thresh : ℤ) : Bool :=
  Lower.NativeKernel.EarPureExt.checkPureFastFlat DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
    Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Chords.unpacked upperPairsFlat17 tbl 1 v thresh

private theorem checkPureFastFlat_gram_sound (w : Slot → ℕ) (hf : (triangles w).size = 26)
    (v : Array ℤ)
    (h : checkGramFlat ((triangles w).map fun tr => (tr.1.val, tr.2.1.val, tr.2.2.val)) v
      (Int.ceil ((budgetFast v + 1) * signedScale)) = true) :
    ∃ a, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.run (n := 69) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input (graphTable (triangles w)) (weights v)) = some a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 69 a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported 17 (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      signedCoeffStatusFast .gram a (budgetFast v) = true := by
  unfold checkGramFlat Lower.NativeKernel.EarPureExt.checkPureFastFlat Lower.NativeKernel.EarPureExt.runSymFlatDirect at h
  dsimp only at h
  cases hsym : Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop 69 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
      (Lower.NativeKernel.EarPureExt.buildInputFlat ((triangles w).map fun tr => (tr.1.val, tr.2.1.val, tr.2.2.val)) v) with
  | none => simp [hsym] at h
  | some flat' =>
    simp only [hsym] at h
    obtain ⟨hinv', hrun'⟩ := schurSymRunFlatLoop_some DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots _ _ (buildInputFlat_inv w hf v) hsym
    cases hchk : Lower.NativeKernel.EarPureExt.checkFlatShapeWellFormedSupported 69 17 flat' with
    | false => simp [hchk] at h
    | true =>
      simp only [hchk, Bool.not_true, Bool.false_eq_true, ite_false] at h
      rw [ite_eq_left (by decide : (0 == 0) = true), mkEmpty_eq_empty] at h
      have heq_ent := signedGramEntriesFlatLoop_eq flat' (Lower.NativeKernel.EarPureExt.unflattenTable 69 flat') hinv'
      refine ⟨Lower.NativeKernel.EarPureExt.unflattenTable 69 flat', hrun', hinv'.2.1, hinv'.2.2.1,
        checkFlatShapeWellFormedSupported_supported 69 17 flat' _ hinv' hchk, ?_⟩
      unfold signedCoeffStatusFast
      simpa only [heq_ent] using h

private theorem checkPureFastFlat_cubic_sound (w : Slot → ℕ) (hf : (triangles w).size = 26)
    (v : Array ℤ)
    (h : checkCubicFlat ((triangles w).map fun tr => (tr.1.val, tr.2.1.val, tr.2.2.val)) v
      (Int.ceil ((budgetFast v + 1) * signedScale)) = true) :
    ∃ a, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.run (n := 69) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input (graphTable (triangles w)) (weights v)) = some a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 69 a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported 17 (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      signedCoeffStatusFast .cubic a (budgetFast v) = true := by
  unfold checkCubicFlat Lower.NativeKernel.EarPureExt.checkPureFastFlat Lower.NativeKernel.EarPureExt.runSymFlatDirect at h
  dsimp only at h
  cases hsym : Lower.NativeKernel.EarPureExt.schurSymRunFlatLoop 69 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
      (Lower.NativeKernel.EarPureExt.buildInputFlat ((triangles w).map fun tr => (tr.1.val, tr.2.1.val, tr.2.2.val)) v) with
  | none => simp [hsym] at h
  | some flat' =>
    simp only [hsym] at h
    obtain ⟨hinv', hrun'⟩ := schurSymRunFlatLoop_some DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots _ _ (buildInputFlat_inv w hf v) hsym
    cases hchk : Lower.NativeKernel.EarPureExt.checkFlatShapeWellFormedSupported 69 17 flat' with
    | false => simp [hchk] at h
    | true =>
      simp only [hchk, Bool.not_true, Bool.false_eq_true, ite_false] at h
      rw [ite_eq_right (by decide : ¬((1 == 0) = true)), ite_eq_left (by decide : (1 == 1) = true),
        mkEmpty_eq_empty] at h
      have heq_ent := signedCubicEntriesFlatLoop_eq flat' (Lower.NativeKernel.EarPureExt.unflattenTable 69 flat') hinv'
      refine ⟨Lower.NativeKernel.EarPureExt.unflattenTable 69 flat', hrun', hinv'.2.1, hinv'.2.2.1,
        checkFlatShapeWellFormedSupported_supported 69 17 flat' _ hinv' hchk, ?_⟩
      unfold signedCoeffStatusFast
      simpa only [heq_ent] using h

@[no_expose] private def checkFastPre (w : Slot → ℕ) (v : Array ℤ) : Bool :=
  v.size == 112 &&
  Lower.NativeKernel.Simplex.allRangeFrom 0 112 (fun j => decide (0 < v.getD j 0)) &&
  (triangles w).size == 26

@[inline, no_expose] private def checkQuarticFast (w : Slot → ℕ) (v : Array ℤ) : Bool :=
  (Lower.NativeKernel.EarPureExt.runSymFlat 69 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input (graphTable (triangles w)) (weights v))).any fun a =>
    Lower.NativeKernel.Schur.tableShapeB 69 a &&
    Lower.NativeKernel.Schur.wellFormedB 69 a &&
    Lower.NativeKernel.Schur.supportedB 69 17 a &&
    signedCoeffStatusFast .quartic a (budgetFast v)

@[no_expose] private def checkFastBody (w : Slot → ℕ) (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (v : Array ℤ) : Bool :=
  match k with
  | .gram =>
    let tbl := (triangles w).map fun tr => (tr.1.val, tr.2.1.val, tr.2.2.val)
    checkGramFlat tbl v (Int.ceil ((budgetFast v + 1) * signedScale))
  | .cubic =>
    let tbl := (triangles w).map fun tr => (tr.1.val, tr.2.1.val, tr.2.2.val)
    checkCubicFlat tbl v (Int.ceil ((budgetFast v + 1) * signedScale))
  | .quartic => checkQuarticFast w v

@[no_expose] def checkFast (w : Slot → ℕ) (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (v : Array ℤ) : Bool :=
  if checkFastPre w v then checkFastBody w k v else false

private theorem checkFastPre_sound (w : Slot → ℕ) (v : Array ℤ) (hpre : checkFastPre w v = true) :
    v.size = 112 ∧ (∀ j : Fin v.size, 0 < v[j.val]) ∧ (triangles w).size = 26 := by
  unfold checkFastPre at hpre
  obtain ⟨hAB, hfsz_b⟩ := Bool.and_eq_true_iff.mp hpre
  obtain ⟨hvsz_b, hvpos⟩ := Bool.and_eq_true_iff.mp hAB
  have hvsz : v.size = 112 := beq_iff_eq.mp hvsz_b
  have hfsz : (triangles w).size = 26 := beq_iff_eq.mp hfsz_b
  refine ⟨hvsz, fun j => ?_, hfsz⟩
  have hj := allRangeFrom_sound' 0 112 _ hvpos j.val (by omega)
  simp only [Nat.zero_add, decide_eq_true_eq] at hj
  have hg : v.getD j.val 0 = v[j.val] := array_getD_eq v j.val 0 j.isLt
  rwa [← hg]

private theorem check_finishFrom (w : Slot → ℕ) (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (v : Array ℤ)
    (hvsz : v.size = 112) (hallpos : ∀ j : Fin v.size, 0 < v[j.val]) (hfsz : (triangles w).size = 26)
    (a : Array (Array ℤ))
    (hrun_some : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.run (n := 69) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input (graphTable (triangles w)) (weights v)) = some a)
    (hts : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 69 a)
    (hwf : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a))
    (hsup : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported 17 (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a))
    (hpoly : signedCoeffStatusFast k a (budgetFast v) = true) :
    check w k v = true := by
  have hann := triangles_mem_annulus w hfsz
  let t := graphTable (triangles w)
  let c := weights v
  have hterm : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.terminal t c = a := by
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.terminal
    rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached_eq, hrun_some]
    rfl
  have hout : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.responseOutput a = a :=
    responseOutput_eq_self a hts hwf hsup
  have hschur : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.certificate t c (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.terminal t c)) = true := by
    rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq]
    unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check
    simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.certificate, hterm, hout]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨tableShape_tableOfMatrix _, hts, input_wellFormed t c, by omega⟩, hrun_some⟩, hsup⟩
  have hpoly' := signedCoeffStatusFast_sound k a (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget c)
    (by simpa only [budgetFast_eq v] using hpoly)
  rw [← hterm] at hpoly'
  unfold check
  dsimp only
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨hvsz, hallpos, hfsz, hann⟩,
     Bool.and_eq_true_iff.mpr ⟨hschur, hpoly'⟩⟩

private theorem check_of_fast_gram (w : Slot → ℕ) (v : Array ℤ)
    (hpre : checkFastPre w v = true) (h : checkFastBody w .gram v = true) :
    check w .gram v = true := by
  obtain ⟨hvsz, hallpos, hfsz⟩ := checkFastPre_sound w v hpre
  unfold checkFastBody at h
  dsimp only at h
  obtain ⟨a, hrun, hts, hwf, hsup, hpoly⟩ := checkPureFastFlat_gram_sound w hfsz v h
  exact check_finishFrom w .gram v hvsz hallpos hfsz a hrun hts hwf hsup hpoly

private theorem check_of_fast_cubic (w : Slot → ℕ) (v : Array ℤ)
    (hpre : checkFastPre w v = true) (h : checkFastBody w .cubic v = true) :
    check w .cubic v = true := by
  obtain ⟨hvsz, hallpos, hfsz⟩ := checkFastPre_sound w v hpre
  unfold checkFastBody at h
  dsimp only at h
  obtain ⟨a, hrun, hts, hwf, hsup, hpoly⟩ := checkPureFastFlat_cubic_sound w hfsz v h
  exact check_finishFrom w .cubic v hvsz hallpos hfsz a hrun hts hwf hsup hpoly

private theorem runSymFlat_quartic_abstract (ps : List Nat) (inp : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Table) (limit : ℚ)
    (ht : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 69 inp)
    (hw : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) inp))
    (h : ((Lower.NativeKernel.EarPureExt.runSymFlat 69 ps inp).any fun a =>
            Lower.NativeKernel.Schur.tableShapeB 69 a &&
            Lower.NativeKernel.Schur.wellFormedB 69 a &&
            Lower.NativeKernel.Schur.supportedB 69 17 a &&
            signedCoeffStatusFast .quartic a limit) = true) :
    ∃ a, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.run (n := 69) ps inp = some a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 69 a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported 17 (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      signedCoeffStatusFast .quartic a limit = true := by
  have hrun_eq := runSymFlat_eq ps inp ht hw
  cases hsym : Lower.NativeKernel.EarPureExt.runSymFlat 69 ps inp with
  | none =>
    rw [hsym] at h
    exact absurd h Bool.false_ne_true
  | some a =>
    rw [hsym] at h hrun_eq
    dsimp only [Option.any] at h
    obtain ⟨hrest, hpoly⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hrest2, hsup⟩ := Bool.and_eq_true_iff.mp hrest
    obtain ⟨hts, hwf⟩ := Bool.and_eq_true_iff.mp hrest2
    exact ⟨a, hrun_eq.symm, tableShapeB_sound' 69 a hts, wellFormedB_sound' 69 a hwf,
      supportedB_sound' 69 17 a hsup, hpoly⟩

private theorem checkQuarticFast_sound (w : Slot → ℕ) (v : Array ℤ)
    (h : checkQuarticFast w v = true) :
    ∃ a, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.run (n := 69) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input (graphTable (triangles w)) (weights v)) = some a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 69 a ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported 17 (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n := 69) a) ∧
      signedCoeffStatusFast .quartic a (budgetFast v) = true := by
  unfold checkQuarticFast at h
  exact runSymFlat_quartic_abstract DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.pivots
    (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.input (graphTable (triangles w)) (weights v)) (budgetFast v)
    (tableShape_tableOfMatrix _) (input_wellFormed _ _) h

private theorem check_of_fast_quartic (w : Slot → ℕ) (v : Array ℤ)
    (hpre : checkFastPre w v = true) (h : checkFastBody w .quartic v = true) :
    check w .quartic v = true := by
  obtain ⟨hvsz, hallpos, hfsz⟩ := checkFastPre_sound w v hpre
  unfold checkFastBody at h
  obtain ⟨a, hrun, hts, hwf, hsup, hpoly⟩ := checkQuarticFast_sound w v h
  exact check_finishFrom w .quartic v hvsz hallpos hfsz a hrun hts hwf hsup hpoly

private theorem check_of_fast (w : Slot → ℕ) (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (v : Array ℤ)
    (h : checkFast w k v = true) : check w k v = true := by
  unfold checkFast at h
  cases hpre : checkFastPre w v with
  | false =>
    rw [hpre, ite_eq_right Bool.false_ne_true] at h
    exact absurd h Bool.false_ne_true
  | true =>
    rw [hpre, ite_eq_left (rfl : true = true)] at h
    cases k with
    | gram => exact check_of_fast_gram w v hpre h
    | cubic => exact check_of_fast_cubic w v hpre h
    | quartic => exact check_of_fast_quartic w v hpre h

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9} {B : Placed D Q hb P hs}

theorem contradiction (K : Canonical B) (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (v : Array ℤ) (paid : check K.w k v=true)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  let t:=graphTable (triangles K.w)
  let c:=weights v
  let a:=terminal t c
  obtain ⟨basic,energy⟩ := Bool.and_eq_true_iff.mp paid
  obtain ⟨schur,poly⟩ := Bool.and_eq_true_iff.mp energy
  have M := of_decide_eq_true basic
  obtain ⟨z,g,ord,rods⟩ := K.network t M.2.2.2 hc
  have cap := expense t c schur hc.1 hu rods
  have triangular (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) (bad : ¬p.1<p.2) : charges a p=(0,0) := by simp [charges,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep,bad]
  have reach := Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.price k (charges a) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget c+1) triangular (signedCoeffStatus_sound k a (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget c) poly) ord
  have metric : Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.terminalValue (charges a) (fun i => z (qNode i))=
      ∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p:ℝ)*sqDist (z (qNode p.1)) (z (qNode p.2)) := by
    unfold Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.terminalValue
    apply Finset.sum_congr rfl;intro p _
    dsimp only [charges];push_cast;ring
  rw [metric] at reach
  change (∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p:ℝ)*sqDist (z (qNode p.1)) (z (qNode p.2)))≤(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget c:ℝ) at cap
  push_cast at reach;linarith only [cap,reach]

/-- No payload is accepted as a non-pure row unless its genuine declared kind is
one of the three area or patch modes. Malformed integers or missing addresses fail. -/
def paidOrArea (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (w : Slot→ℕ) (j : ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) =>
    match asDegree k with
    | none => decide (k=.area ∨ k=.tight ∨ k=.patch)
    | some h => (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any (fun pair => check w h pair.2)

def all (e : ℕ) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) : Bool :=
  let src := (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words e).toArray
  decide (src.size=b.index.size) &&
    (List.range src.size).all (fun j => paidOrArea b (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (src.getD j [])) j)

@[no_expose] def paidOrAreaFast (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (w : Slot → ℕ) (j : ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k, _) =>
    match asDegree k with
    | none => decide (k = .area ∨ k = .tight ∨ k = .patch)
    | some h => (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any (fun pair => checkFast w h pair.2)

private theorem paidOrArea_of_fast (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (w : Slot → ℕ) (j : ℕ)
    (h : paidOrAreaFast b w j = true) : paidOrArea b w j = true := by
  unfold paidOrAreaFast at h
  unfold paidOrArea
  cases hlk : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => simp [hlk] at h
  | some p =>
    obtain ⟨k, v⟩ := p
    simp only [hlk] at h ⊢
    cases hd : asDegree k with
    | none => simpa [hd] using h
    | some d =>
      simp only [hd] at h ⊢
      cases hir : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j with
      | none => simp [hir] at h
      | some q =>
        simp only [hir, Option.any_some] at h ⊢
        exact check_of_fast w d q.2 h

@[no_expose] def allFast (e : ℕ) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) : Bool :=
  let src := (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words e).toArray
  decide (src.size = b.index.size) &&
    Lower.NativeKernel.Simplex.allRangeFrom 0 src.size
      (fun j => paidOrAreaFast b (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (src.getD j [])) j)

theorem all_of_fast (e : ℕ) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (h : allFast e b = true) : all e b = true := by
  unfold allFast at h
  obtain ⟨hsz, hall⟩ := Bool.and_eq_true_iff.mp h
  unfold all
  rw [Bool.and_eq_true]
  refine ⟨hsz, List.all_eq_true.mpr fun j hj => ?_⟩
  have hjt := List.mem_range.mp hj
  have h1 := allRangeFrom_sound' 0 _ _ hall j hjt
  simp only [Nat.zero_add] at h1
  exact paidOrArea_of_fast b _ j h1

theorem area_or_patch (K : Canonical B) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (allGood : all (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep) b=true)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ j k v,(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep))[j]?=some (List.ofFn K.w) ∧ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j=some (k,v) ∧
      (k=.area ∨ k=.tight ∨ k=.patch) := by
  let src:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep)
  obtain ⟨j,hit⟩ := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.original K hc hu
  change src[j]?=some (List.ofFn K.w) at hit
  obtain ⟨bound,elem⟩ := List.getElem?_eq_some_iff.mp hit
  have good := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp allGood).2) j
    (List.mem_range.mpr (by simpa only [List.size_toArray] using bound))
  have lookup : src.toArray.getD j []=List.ofFn K.w := by
    simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,hit,Option.getD_some]
  have actual : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn K.w)=K.w := by
    funext i
    have lt : i.val<(List.ofFn K.w).length := by simpa only [List.length_ofFn] using i.isLt
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  change paidOrArea b (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (src.toArray.getD j [])) j=true at good
  rw [lookup,actual] at good
  unfold paidOrArea at good
  cases addr : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => simp [addr] at good
  | some p =>
    obtain ⟨k,v⟩ := p
    rw [addr] at good
    cases mode : asDegree k with
    | none => exact ⟨j,k,v,hit,addr,of_decide_eq_true (by simpa [mode] using good)⟩
    | some h =>
      have test : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any (fun pair => check K.w h pair.2)=true := by simpa [mode] using good
      cases item : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j with
      | none => simp [item] at test
      | some q => exact (contradiction K h q.2 (by simpa [item] using test) hc hu).elim

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure
