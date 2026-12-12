module

public import DiskCovering.N29.Lower.B16.K9.PlainCircle
public import DiskCovering.N29.Lower.Energy.SignedRoundedSchur
public import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.B16.K9.PlainCircle
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain
open K9.Classification.SixteenNinePlain (I Pair angleFloor grid hp idx low mask mode)
open DiskCovering.Energy.Graph (edgeNetwork)
open DiskCovering.Energy DiskCovering.Energy.Graph
open scoped Classical BigOperators
noncomputable section
def graph {m : ℕ} {A : Type*} [Fintype A] (e : A→Fin m×Fin m) (w : A→ℤ) (i j : Fin m) : ℤ :=
  ∑ a, if (e a).1≠(e a).2 then (if (e a).1=i ∧ (e a).2=j then w a else 0)+
    (if (e a).1=j ∧ (e a).2=i then w a else 0) else 0
theorem graph_cast {m : ℕ} {A : Type*} [Fintype A] (e : A→Fin m×Fin m) (w : A→ℤ) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix (graph e w)=edgeNetwork e (fun a => (w a:ℝ)) := by
  funext i j
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix graph edgeNetwork
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

def keep (a : Array (Array ℤ)) (p : Pair) :=
  if p.1<p.2 then (a.getD p.1.val #[]).getD p.2.val 0 else 0

def upperPairs16 : Array Pair :=
  ((List.finRange 16).flatMap fun i =>
    ((List.finRange 16).filter fun j => decide (i < j)).map fun j => (i, j)).toArray

private theorem upperPairs16_nodup : upperPairs16.toList.Nodup := by native_decide
private theorem upperPairs16_mem : ∀ p : Pair, p ∈ upperPairs16.toList ↔ p.1 < p.2 := by native_decide

private theorem list_foldl_add {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

private theorem upperPairs16_sum (g : Pair → ℤ) (hzero : ∀ p : Pair, ¬p.1 < p.2 → g p = 0) :
    (upperPairs16.toList.map g).sum = ∑ p : Pair, g p := by
  rw [← List.sum_toFinset g upperPairs16_nodup]
  set U := upperPairs16.toList.toFinset
  apply Finset.sum_subset (Finset.subset_univ U)
  intro p _ hp
  exact hzero p (fun hlt => hp (List.mem_toFinset.mpr ((upperPairs16_mem p).mpr hlt)))

def quadEntries16 (a : Array (Array ℤ)) : Array (Nat × Nat × Int × Int × Int) :=
  upperPairs16.map fun p =>
    let k := (a.getD p.1.val #[]).getD p.2.val 0
    let pr := angleFloor.get (mode p)
    (p.1.val, p.2.val, 2 * k * pr.get 0, 2 * k * pr.get 1, 2 * k * pr.get 2)

@[no_expose] def positivityNative16 (a : Array (Array ℤ)) : Bool :=
  Lower.NativeKernel.Simplex.allRangeFrom 0 16 fun i =>
    Lower.NativeKernel.Simplex.allRangeFrom (i + 1) (15 - i) fun j =>
      decide (0 ≤ (a.getD i #[]).getD j 0)

private theorem positivityNative16_eq (a : Array (Array ℤ)) :
    positivityNative16 a = decide (∀ p : Pair, 0 ≤ keep a p) := by
  apply Bool.eq_iff_iff.mpr
  unfold positivityNative16
  rw [decide_eq_true_eq, Lower.Classification.NativeBridge.allRangeFrom_eq_true]
  constructor
  · intro h p
    unfold keep
    by_cases hlt : p.1 < p.2
    · have hlt' : p.1.val < p.2.val := hlt
      rw [ite_eq_left hlt]
      have h1 := h p.1.val (Nat.zero_le _) (by omega)
      rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true] at h1
      exact of_decide_eq_true (h1 p.2.val (by omega) (by omega))
    · rw [ite_eq_right hlt]
  · intro h i _ hi
    rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
    intro j hj1 hj2
    have hp := h (⟨i, by omega⟩, ⟨j, by omega⟩)
    have hlt : (⟨i, by omega⟩ : I) < ⟨j, by omega⟩ := by show i < j; omega
    simp only [keep, hlt, ite_true] at hp
    exact decide_eq_true hp

private theorem quadEntries16_foldl_eq (a : Array (Array ℤ)) (u v : I) :
    (((quadEntries16 a).foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 : ℤ) : ℚ) / grid =
    ∑ p : Pair, 2 * (keep a p : ℚ) * low (mode p) (mask p u) (mask p v) := by
  rw [← Array.foldl_toList, quadEntries16, Array.toList_map, List.foldl_map]
  rw [list_foldl_add upperPairs16.toList, zero_add]
  have hmap : upperPairs16.toList.map (fun p =>
      let k := (a.getD p.1.val #[]).getD p.2.val 0
      let pr := angleFloor.get (mode p)
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0)
      if c == 0 then 2 * k * pr.get 0 else if c == 1 then 2 * k * pr.get 1 else 2 * k * pr.get 2) =
      upperPairs16.toList.map (fun p =>
        2 * keep a p * (angleFloor.get (mode p)).get (idx (mask p u) (mask p v))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (upperPairs16_mem p).mp hp
    have hkeep : keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [keep, hlt]
    rw [hkeep]
    have hb1 : (p.1.val ≤ u.val && u.val < p.2.val) = mask p u := by
      apply Bool.eq_iff_iff.mpr
      simp only [mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]
    have hb2 : (p.1.val ≤ v.val && v.val < p.2.val) = mask p v := by
      apply Bool.eq_iff_iff.mpr
      simp only [mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]
    rw [hb1, hb2]
    cases mask p u <;> cases mask p v <;> rfl
  rw [hmap, upperPairs16_sum _ (fun p hp => by simp [keep, hp]), Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold low; push_cast; ring

@[no_expose] def quadraticOnlyNative16 (a : Array (Array ℤ)) (budget : ℚ) : Bool :=
  Lower.NativeKernel.Simplex.checkSymInt2 16 (quadEntries16 a)
    ⌈(budget + 1) * grid⌉

private theorem quadraticOnlyNative16_eq (a : Array (Array ℤ)) (budget : ℚ) :
    quadraticOnlyNative16 a budget =
      decide (∀ u v : I, budget + 1 ≤
        ∑ p : Pair, 2 * (keep a p : ℚ) * low (mode p) (mask p u) (mask p v)) := by
  apply Bool.eq_iff_iff.mpr
  unfold quadraticOnlyNative16
  rw [decide_eq_true_eq, Lower.Classification.NativeBridge.checkSymInt2_iff]
  have hgrid : (0 : ℚ) < grid := by norm_num [grid]
  refine forall₂_congr fun u v => ?_
  rw [← quadEntries16_foldl_eq a u v, le_div_iff₀ hgrid, Int.ceil_le]

def costStatus (a : Array (Array ℤ)) (budget : ℚ) : Bool :=
  decide ((∀ p : Pair, 0 ≤ keep a p) ∧ ∀ u v : I, budget + 1 ≤ ∑ p : Pair,
    2 * (keep a p : ℚ) * low (mode p) (mask p u) (mask p v))

@[no_expose] def costStatusNative (a : Array (Array ℤ)) (budget : ℚ) : Bool :=
  positivityNative16 a && quadraticOnlyNative16 a budget

@[csimp] theorem costStatus_eq_native : costStatus = costStatusNative := by
  funext a budget
  apply Bool.eq_iff_iff.mpr
  unfold costStatus costStatusNative
  rw [Bool.and_eq_true, positivityNative16_eq, quadraticOnlyNative16_eq]
  simp [decide_eq_true_eq]

theorem costStatus_sound (a : Array (Array ℤ)) (budget : ℚ) (ok : costStatus a budget = true) :
    (∀ p : Pair, 0 ≤ keep a p) ∧ ∀ u v : I, budget + 1 ≤ ∑ p : Pair,
      2 * (keep a p : ℚ) * low (mode p) (mask p u) (mask p v) := by
  unfold costStatus at ok
  exact of_decide_eq_true ok
end
end DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain
