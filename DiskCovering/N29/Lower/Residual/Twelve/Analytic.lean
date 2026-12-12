module

public import DiskCovering.N29.Lower.Residual.Twelve.AnglePrice
public import DiskCovering.N29.Lower.Residual.Twelve.Census
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Residual.Twelve.AnglePrice
meta import DiskCovering.N29.Lower.Residual.Twelve.Census

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank
open Bridge.Receiver.BridgeLeaf (rest)
open DiskCovering.N29.Lower.Residual.Receiver (FaceTable budget)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles DiskCovering.Energy.Simplex.QuarticSimplex
open scoped BigOperators Classical
noncomputable section

def totalPrice (w : WeightRow) : ℚ := ∑ e : Rod,(Bank.price w e:ℚ)
def gramData : Array ℤ := (Exact.Certificate.PackedData.decode gramRecords).getD #[]
def gramBase (i : Id) : ℕ := if i.val=262 then 0 else 441
def gramRow (i : Id) : WeightRow := Vector.ofFn (fun e => (gramData.getD (gramBase i+1+e.val) 0).toNat)
def gramMatrix (i : Id) (a b : Anchor) : ℚ :=
  (gramData.getD (gramBase i+152+17*a.val+b.val) 0:ℚ)/10^12
def gramInput (i : Id) := decide ((i.val=262 ∨ i.val=1971) ∧ gramData.size=882 ∧ gramData.getD (gramBase i) (-1)=i.val)

def project (k : Kind) (t : Tuple k) : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k) := _root_.Sym.ofVector ⟨List.ofFn t,by simp⟩
def address (k : Kind) (t : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k)) (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) := (t.val.map fun i => (Bridge.Receiver.BridgeLeaf.Ring.mask p i).toNat).sum
def coefficientAt (k : Kind) (w : Bridge.Receiver.BridgeLeaf.Ring.Pair→ℤ) (t : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k)) : ℚ :=
  ∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,2*(w p:ℚ)*DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.price k (Bridge.Receiver.BridgeLeaf.Ring.mode p) (address k t p)
theorem project_eq (k : Kind) (w : Bridge.Receiver.BridgeLeaf.Ring.Pair→ℤ) (t : Tuple k) :
    coefficientAt k w (project k t)=termQ k w t := by
  simp [termQ,coefficientAt,address,project,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count,_root_.Sym.ofVector,Multiset.map_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def]

def priceScale : ℚ := 10000000000
def priceInt (k : Kind) (m : Fin 16) (h : ℕ) : ℤ := (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.price k m h * priceScale).num

private theorem priceInt_eq : ∀ (k : Kind) (m : Fin 16) (h : Fin 5),
    ((priceInt k m h.val : ℤ) : ℚ) / priceScale = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.price k m h.val := by native_decide

private theorem sym_surj (k : Kind) (s : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k)) :
    ∃ t : Tuple k, project k t = s := by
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

private theorem sym_forall_iff (k : Kind) (P : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k) → Prop) :
    (∀ s, P s) ↔ ∀ t : Tuple k, P (project k t) := by
  constructor
  · intro h t; exact h (project k t)
  · intro h s; obtain ⟨t, rfl⟩ := sym_surj k s; exact h t

def gramEntries17 (a : Array (Array Int)) : Array (Nat × Nat × Int × Int × Int) :=
  upperPairs17.map fun p =>
    let k := (a.getD p.1.val #[]).getD p.2.val 0
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, 2 * k * priceInt .gram m 0, 2 * k * priceInt .gram m 1, 2 * k * priceInt .gram m 2)

def cubicEntries17 (a : Array (Array Int)) : Array (Nat × Nat × Int × Int × Int × Int) :=
  upperPairs17.map fun p =>
    let k := (a.getD p.1.val #[]).getD p.2.val 0
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, 2 * k * priceInt .cubic m 0, 2 * k * priceInt .cubic m 1,
      2 * k * priceInt .cubic m 2, 2 * k * priceInt .cubic m 3)

def quarticEntries17 (a : Array (Array Int)) : Array (Nat × Nat × Int × Int × Int × Int × Int) :=
  upperPairs17.map fun p =>
    let k := (a.getD p.1.val #[]).getD p.2.val 0
    let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
    (p.1.val, p.2.val, 2 * k * priceInt .quartic m 0, 2 * k * priceInt .quartic m 1,
      2 * k * priceInt .quartic m 2, 2 * k * priceInt .quartic m 3, 2 * k * priceInt .quartic m 4)

private theorem priceInt_eq_nat (k : Kind) (m : Fin 16) (c : Nat) (hc : c < 5) :
    ((priceInt k m c : ℤ) : ℚ) / priceScale = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.price k m c :=
  priceInt_eq k m ⟨c, hc⟩

private theorem mask_bool_eq (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) (u : Anchor) :
    (p.1.val ≤ u.val && u.val < p.2.val) = Bridge.Receiver.BridgeLeaf.Ring.mask p u := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bridge.Receiver.BridgeLeaf.Ring.mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]

private theorem gramEntries17_foldl_eq (a : Array (Array Int)) (u v : Anchor) :
    (((gramEntries17 a).foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 : ℤ) : ℚ) / priceScale =
    termQ .gram (keep a) ![u, v] := by
  rw [← Array.foldl_toList, gramEntries17, Array.toList_map, List.foldl_map]
  rw [list_foldl_add upperPairs17.toList, zero_add]
  have hmap : upperPairs17.toList.map (fun p =>
      let k := (a.getD p.1.val #[]).getD p.2.val 0
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0)
      if c == 0 then 2 * k * priceInt .gram m 0 else if c == 1 then 2 * k * priceInt .gram m 1
      else 2 * k * priceInt .gram m 2) =
      upperPairs17.toList.map (fun p =>
        2 * keep a p * priceInt .gram (Bridge.Receiver.BridgeLeaf.Ring.mode p) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v]))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (upperPairs17_mem p).mp hp
    have hkeep : keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [keep, hlt]
    rw [hkeep, mask_bool_eq p u, mask_bool_eq p v]
    have hcnt : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v]) = (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_two]
    rw [hcnt]
    cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> rfl
  rw [hmap, upperPairs17_sum _ (fun p hp => by simp [keep, hp]), Int.cast_sum, Finset.sum_div]
  unfold termQ
  refine Finset.sum_congr rfl fun p _ => ?_
  have hle : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v]) < 5 := by
    have hc : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v]) =
        (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_two]
    rw [hc]; cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> decide
  push_cast; rw [mul_div_assoc, priceInt_eq_nat .gram (Bridge.Receiver.BridgeLeaf.Ring.mode p) _ hle]; rfl

private theorem cubicEntries17_foldl_eq (a : Array (Array Int)) (u v w : Anchor) :
    (((cubicEntries17 a).foldl (fun s (i, j, v0, v1, v2, v3) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0 : ℤ) : ℚ) / priceScale =
    termQ .cubic (keep a) ![u, v, w] := by
  rw [← Array.foldl_toList, cubicEntries17, Array.toList_map, List.foldl_map]
  rw [list_foldl_add upperPairs17.toList, zero_add]
  have hmap : upperPairs17.toList.map (fun p =>
      let k := (a.getD p.1.val #[]).getD p.2.val 0
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ w.val && w.val < p.2.val then 1 else 0)
      if c == 0 then 2 * k * priceInt .cubic m 0 else if c == 1 then 2 * k * priceInt .cubic m 1
      else if c == 2 then 2 * k * priceInt .cubic m 2 else 2 * k * priceInt .cubic m 3) =
      upperPairs17.toList.map (fun p =>
        2 * keep a p * priceInt .cubic (Bridge.Receiver.BridgeLeaf.Ring.mode p) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w]))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (upperPairs17_mem p).mp hp
    have hkeep : keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [keep, hlt]
    rw [hkeep, mask_bool_eq p u, mask_bool_eq p v, mask_bool_eq p w]
    have hcnt : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w]) =
        (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p w).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_three, add_assoc]
    rw [hcnt]
    cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p w <;> rfl
  rw [hmap, upperPairs17_sum _ (fun p hp => by simp [keep, hp]), Int.cast_sum, Finset.sum_div]
  unfold termQ
  refine Finset.sum_congr rfl fun p _ => ?_
  have hle : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w]) < 5 := by
    have hc : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w]) =
        (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p w).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_three, add_assoc]
    rw [hc]; cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p w <;> decide
  push_cast; rw [mul_div_assoc, priceInt_eq_nat .cubic (Bridge.Receiver.BridgeLeaf.Ring.mode p) _ hle]; rfl

private theorem quarticEntries17_foldl_eq (a : Array (Array Int)) (u v w x : Anchor) :
    (((quarticEntries17 a).foldl (fun s (i, j, v0, v1, v2, v3, v4) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ w.val && w.val < j then 1 else 0) +
               (if i ≤ x.val && x.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2
           else if c == 3 then v3 else v4)) 0 : ℤ) : ℚ) / priceScale =
    termQ .quartic (keep a) ![u, v, w, x] := by
  rw [← Array.foldl_toList, quarticEntries17, Array.toList_map, List.foldl_map]
  rw [list_foldl_add upperPairs17.toList, zero_add]
  have hmap : upperPairs17.toList.map (fun p =>
      let k := (a.getD p.1.val #[]).getD p.2.val 0
      let m := Bridge.Receiver.BridgeLeaf.Ring.mode p
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ w.val && w.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ x.val && x.val < p.2.val then 1 else 0)
      if c == 0 then 2 * k * priceInt .quartic m 0 else if c == 1 then 2 * k * priceInt .quartic m 1
      else if c == 2 then 2 * k * priceInt .quartic m 2 else if c == 3 then 2 * k * priceInt .quartic m 3
      else 2 * k * priceInt .quartic m 4) =
      upperPairs17.toList.map (fun p =>
        2 * keep a p * priceInt .quartic (Bridge.Receiver.BridgeLeaf.Ring.mode p) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w, x]))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (upperPairs17_mem p).mp hp
    have hkeep : keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [keep, hlt]
    rw [hkeep, mask_bool_eq p u, mask_bool_eq p v, mask_bool_eq p w, mask_bool_eq p x]
    have hcnt : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w, x]) =
        (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p w).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p x).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_four, add_assoc]
    rw [hcnt]
    cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p w <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p x <;> rfl
  rw [hmap, upperPairs17_sum _ (fun p hp => by simp [keep, hp]), Int.cast_sum, Finset.sum_div]
  unfold termQ
  refine Finset.sum_congr rfl fun p _ => ?_
  have hle : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w, x]) < 5 := by
    have hc : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count (Bridge.Receiver.BridgeLeaf.Ring.mask p ∘ ![u, v, w, x]) =
        (Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p v).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p w).toNat + (Bridge.Receiver.BridgeLeaf.Ring.mask p x).toNat := by
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.count, Fin.sum_univ_four, add_assoc]
    rw [hc]; cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p w <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p x <;> decide
  push_cast; rw [mul_div_assoc, priceInt_eq_nat .quartic (Bridge.Receiver.BridgeLeaf.Ring.mode p) _ hle]; rfl

@[no_expose] def coefficientOnlyNative (k : Kind) (a : Array (Array Int)) (limit : ℚ) : Bool :=
  let thr := ⌈(limit + 1) * priceScale⌉
  match k with
  | .gram => Lower.NativeKernel.Simplex.checkSymInt2 17 (gramEntries17 a) thr
  | .cubic => Lower.NativeKernel.Simplex.checkSymInt3 17 (cubicEntries17 a) thr
  | .quartic => Lower.NativeKernel.Simplex.checkSymInt4 17 (quarticEntries17 a) thr

theorem coefficientOnlyNative_eq (k : Kind) (a : Array (Array Int)) (limit : ℚ) :
    coefficientOnlyNative k a limit =
      decide (∀ s : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k), limit + 1 ≤ coefficientAt k (keep a) s) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, sym_forall_iff]
  simp_rw [project_eq]
  have hps : (0 : ℚ) < priceScale := by norm_num [priceScale]
  cases k with
  | gram =>
    unfold coefficientOnlyNative
    rw [Lower.Classification.NativeBridge.checkSymInt2_iff]
    constructor
    · intro h t
      let t' : Fin 2 → Anchor := t
      have h1 := h (t' 0) (t' 1)
      have heq : (![t' 0, t' 1] : Tuple .gram) = t := by funext j; fin_cases j <;> rfl
      rw [← heq, ← gramEntries17_foldl_eq a (t' 0) (t' 1), le_div_iff₀ hps]
      exact Int.ceil_le.mp h1
    · intro h u v
      have h1 := h (![u, v] : Tuple .gram)
      rw [← gramEntries17_foldl_eq a u v, le_div_iff₀ hps] at h1
      exact Int.ceil_le.mpr h1
  | cubic =>
    unfold coefficientOnlyNative
    rw [Lower.Classification.NativeBridge.checkSymInt3_iff]
    constructor
    · intro h t
      let t' : Fin 3 → Anchor := t
      have h1 := h (t' 0) (t' 1) (t' 2)
      have heq : (![t' 0, t' 1, t' 2] : Tuple .cubic) = t := by funext j; fin_cases j <;> rfl
      rw [← heq, ← cubicEntries17_foldl_eq a (t' 0) (t' 1) (t' 2), le_div_iff₀ hps]
      exact Int.ceil_le.mp h1
    · intro h u v w
      have h1 := h (![u, v, w] : Tuple .cubic)
      rw [← cubicEntries17_foldl_eq a u v w, le_div_iff₀ hps] at h1
      exact Int.ceil_le.mpr h1
  | quartic =>
    unfold coefficientOnlyNative
    rw [Lower.Classification.NativeBridge.checkSymInt4_iff]
    constructor
    · intro h t
      let t' : Fin 4 → Anchor := t
      have h1 := h (t' 0) (t' 1) (t' 2) (t' 3)
      have heq : (![t' 0, t' 1, t' 2, t' 3] : Tuple .quartic) = t := by funext j; fin_cases j <;> rfl
      rw [← heq, ← quarticEntries17_foldl_eq a (t' 0) (t' 1) (t' 2) (t' 3), le_div_iff₀ hps]
      exact Int.ceil_le.mp h1
    · intro h u v w x
      have h1 := h (![u, v, w, x] : Tuple .quartic)
      rw [← quarticEntries17_foldl_eq a u v w x, le_div_iff₀ hps] at h1
      exact Int.ceil_le.mpr h1

def ordinaryStatus (k : Kind) (a : Array (Array Int)) (limit : ℚ) : Bool :=
  decide ((∀ p,0≤keep a p) ∧ ∀ s : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k),limit+1≤coefficientAt k (keep a) s)

@[no_expose] def ordinaryStatusNative (k : Kind) (a : Array (Array Int)) (limit : ℚ) : Bool :=
  positivityNative17 a && coefficientOnlyNative k a limit

@[csimp] theorem ordinaryStatus_eq_native : ordinaryStatus = ordinaryStatusNative := by
  funext k a limit
  apply Bool.eq_iff_iff.mpr
  unfold ordinaryStatus ordinaryStatusNative
  rw [Bool.and_eq_true, positivityNative17_eq, coefficientOnlyNative_eq]
  simp [decide_eq_true_eq]

private theorem ordinaryStatus_sound (k : Kind) (a : Array (Array Int)) (limit : ℚ)
    (ok : ordinaryStatus k a limit=true) :
    (∀ p,0≤keep a p) ∧ ∀ s : _root_.Sym Anchor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k),limit+1≤coefficientAt k (keep a) s := by
  unfold ordinaryStatus at ok
  exact of_decide_eq_true ok

def ordinary (k : Kind) (t : FaceTable) (w : WeightRow) : Bool :=
  let a := responseTable t w
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (certificate t w a) && ordinaryStatus k a (budget w)

def gramPaid (i : Id) (t : FaceTable) : Bool :=
  let w := gramRow i
  let a := responseTable t w
  (gramInput i && DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (certificate t w a) && Exact.Matrix.RationalLDL.check (gramMatrix i)) &&
    decide ((∀ p,0≤keep a p) ∧ ∀ u v : Anchor,budget w+1+totalPrice w*gramMatrix i u v≤termQ .gram (keep a) ![u,v])

def fullCheck (i : Id) : Bool :=
  if degree i=2 then checkOne i else sourceCheck i &&
    (if degree i=3 then ordinary .cubic (faceTable (word i)) (rowWeight i)
     else if degree i=4 then ordinary .quartic (faceTable (word i)) (rowWeight i)
     else if degree i=(-2) then gramPaid i (faceTable (word i)) else false)

private def pairEquiv : (Fin 2→Anchor)≃Anchor×Anchor where
  toFun t := (t 0,t 1)
  invFun b := ![b.1,b.2]
  left_inv t := by funext j;fin_cases j <;> rfl
  right_inv b := rfl

private theorem gram_positive (i : Id) (w : WeightRow) (pass : Exact.Matrix.RationalLDL.check (gramMatrix i)=true)
    (y : Anchor→ℝ) : 0≤average y (fun t : Fin 2→Anchor => ((totalPrice w*gramMatrix i (t 0) (t 1):ℚ):ℝ)) := by
  have m := (Exact.Matrix.RationalLDL.check_sound (gramMatrix i) pass).posSemidef.dotProduct_mulVec_nonneg y
  have scale : (0:ℝ)≤totalPrice w := by unfold totalPrice;push_cast;apply Finset.sum_nonneg;intro e _;unfold Bank.price;positivity
  let f := fun b : Anchor×Anchor => y b.1*y b.2*((totalPrice w:ℝ)*(gramMatrix i b.1 b.2:ℝ))
  have eq : average y (fun t : Fin 2→Anchor => ((totalPrice w*gramMatrix i (t 0) (t 1):ℚ):ℝ))=∑ b,f b := by
    rw [←Equiv.sum_comp pairEquiv f]
    unfold average weight
    apply Finset.sum_congr rfl
    intro t _
    change (∏ j : Fin 2,y (t j))*((totalPrice w*gramMatrix i (t 0) (t 1):ℚ):ℝ) =
      y (t 0)*y (t 1)*((totalPrice w:ℝ)*(gramMatrix i (t 0) (t 1):ℝ))
    rw [Fin.prod_univ_two,Rat.cast_mul]
  rw [eq,Fintype.sum_prod_type]
  change 0≤∑ u : Anchor,∑ v : Anchor,y u*y v*((totalPrice w:ℝ)*(gramMatrix i u v:ℝ))
  have M := mul_nonneg scale m
  have entry (u v : Anchor) :
      (Matrix.map (gramMatrix i) (Rat.cast : ℚ→ℝ)) u v = (gramMatrix i u v:ℝ) := rfl
  simpa [dotProduct,Matrix.mulVec,entry,Finset.mul_sum,
    mul_comm,mul_assoc,mul_left_comm] using M

attribute [local irreducible] responseTable ordinary gramPaid fullCheck

private theorem ordinary_sound {k : Kind} {t : FaceTable} {w : WeightRow} (ok : ordinary k t w=true)
    {z : Node→Point} {g : Anchor→ℝ} {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (H : OrderedAnchors (fun i => z (anchor i)) g)
    (rods : ∀ e : Rod,let p := edgeOfFaces t e;sqDist (z p.1) (z p.2)≤r^2) : False := by
  let a := responseTable t w
  unfold ordinary at ok
  change (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (certificate t w a) && ordinaryStatus k a (budget w))=true at ok
  obtain ⟨net,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,test⟩ := ordinaryStatus_sound k a (budget w) rest
  have lower := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.total k (keep a) (budget w) (fun _ => 0) pos (fun p hp => by simp [keep,hp])
    (fun h => by simpa only [add_zero,project_eq] using test (project k h))
    (fun y _ one => by simp [average_const y one]) _ H
  exact lower.not_ge (paid t w net hr hu rods)

private theorem gram_sound {i : Id} {t : FaceTable} (ok : gramPaid i t=true)
    {z : Node→Point} {g : Anchor→ℝ} {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (H : OrderedAnchors (fun i => z (anchor i)) g)
    (rods : ∀ e : Rod,let p := edgeOfFaces t e;sqDist (z p.1) (z p.2)≤r^2) : False := by
  unfold gramPaid at ok
  obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre,pd⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨_,net⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨pos,test⟩ := of_decide_eq_true rest
  let w := gramRow i
  let a := responseTable t w
  let correction (t : Fin 2→Anchor) : ℚ := totalPrice w*gramMatrix i (t 0) (t 1)
  have coeff (h : Fin 2→Anchor) : budget w+1+correction h≤termQ .gram (keep a) h := by
    have id : ![h 0,h 1]=h := by funext j;fin_cases j <;> rfl
    simpa only [correction,id] using test (h 0) (h 1)
  have lower := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.total .gram (keep a) (budget w) correction
    pos (fun p hp => by simp [keep,hp]) coeff (fun y _ _ => gram_positive i w pd y) _ H
  exact lower.not_ge (paid t w net hr hu rods)

/-- All four original analytic source families share the same physical
39 faces, 151 charged rods and 17 handedness-correct boundary anchors. -/
theorem full_actual {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {g : Fin 9→ℕ}
    (K : CanonicalDisk D hb g) (cover : covers n d r) (hu : r≤(Root.cap:ℝ))
    {i : Id} (id : wordAt g K.symmetry=word i) : fullCheck i=false := by
  by_cases d2 : degree i=2
  · simpa only [fullCheck,ite_eq_left d2] using actual_row K cover hu id
  cases h : fullCheck i with
  | false => rfl
  | true =>
    have h' := h
    simp only [fullCheck,ite_eq_right d2,Bool.and_eq_true] at h'
    obtain ⟨source,checked⟩ := h'
    unfold sourceCheck at source
    obtain ⟨_,faces⟩ := of_decide_eq_true source
    obtain ⟨z,G,ord,rods⟩ := placed K (faceTable (word i)) (fun j => id.symm ▸ faces j) cover hu
    by_cases d3 : degree i=3
    · rw [ite_eq_left d3] at checked
      exact (ordinary_sound checked cover.1 hu ord rods).elim
    rw [ite_eq_right d3] at checked
    by_cases d4 : degree i=4
    · rw [ite_eq_left d4] at checked
      exact (ordinary_sound checked cover.1 hu ord rods).elim
    rw [ite_eq_right d4] at checked
    by_cases dg : degree i=(-2)
    · rw [ite_eq_left dg] at checked
      exact (gram_sound checked cover.1 hu ord rods).elim
    · rw [ite_eq_right dg] at checked
      cases checked

/-- The original competitor determines the particular row whose full
Schur, polar or Gram price would have to fail. -/
theorem actual_nonold {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
    {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}
    (R : Regular Y) (K : CanonicalDisk A hb R.sourceWord) (hn : n=29)
    (no : ¬DiskCovering.N29.Lower.Residual.Receiver.Fingerprint.Hit A hb) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ i : Id,wordAt R.sourceWord K.symmetry=word i ∧ i≠0 ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Census.Analytical i ∧ fullCheck i=false := by
  obtain ⟨i,id,nz,kind,_⟩ := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Census.actual_nonold R K hn no hc hu
  exact ⟨i,id,nz,kind,full_actual K hc hu id⟩

def analyticalPass : Bool := (List.finRange 2072).all (fun i => if degree i=(-1) then true else fullCheck i)

/-- One compact finite pass, when requested, eliminates every original
regular physical placement outside the old labelled receivers. -/
theorem eliminate (pass : analyticalPass=true) {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
    {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}
    (R : Regular Y) (K : CanonicalDisk A hb R.sourceWord) (hn : n=29)
    (no : ¬DiskCovering.N29.Lower.Residual.Receiver.Fingerprint.Hit A hb) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  obtain ⟨i,_,_,kind,failed⟩ := actual_nonold R K hn no hc hu
  have ne : degree i≠(-1) := by rcases kind with h|h|h|h <;> omega
  have row := List.all_eq_true.mp pass i (List.mem_finRange i)
  simp [ne,failed] at row

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank
