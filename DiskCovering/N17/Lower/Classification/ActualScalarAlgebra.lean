module

public import DiskCovering.N17.Lower.Classification.DirectCertificate

@[expose] public section

/-! Soundness of the literal 22-column scalar rows.

This module proves the exact elimination performed by `scalarCheck`.
The geometric validity of its primitive rows is supplied separately; it
is not inferred from their finite coefficients. Negative signed core
increments are permitted throughout.
-/

namespace DiskCovering.N17.Lower.Classification.ActualScalar

open DiskCovering.N17.Lower.Classification.DirectCertificate

noncomputable section

def sumOn {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → β) : β :=
  (xs.map f).sum

@[simp] theorem sumOn_nil {α β : Type*} [AddCommMonoid β] (f : α → β) :
    sumOn [] f = 0 := rfl

@[simp] theorem sumOn_cons {α β : Type*} [AddCommMonoid β]
    (x : α) (xs : List α) (f : α → β) :
    sumOn (x :: xs) f = f x + sumOn xs f := rfl

theorem sumOn_append {α β : Type*} [AddCommMonoid β]
    (xs ys : List α) (f : α → β) :
    sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  simp [sumOn]

theorem sumOn_map {α β γ : Type*} [AddCommMonoid γ]
    (xs : List α) (f : α → β) (g : β → γ) :
    sumOn (xs.map f) g = sumOn xs (fun i => g (f i)) := by
  simp [sumOn, List.map_map, Function.comp_def]

theorem sumOn_add {α : Type*} (xs : List α) (f g : α → ℝ) :
    sumOn xs (fun i => f i + g i) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOn_cons, ih]; ring

theorem sumOn_sub {α : Type*} (xs : List α) (f g : α → ℝ) :
    sumOn xs (fun i => f i - g i) = sumOn xs f - sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOn_cons, ih]; ring

theorem sumOn_mul {α : Type*} (xs : List α) (c : ℝ) (f : α → ℝ) :
    sumOn xs (fun i => c * f i) = c * sumOn xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOn_cons, ih]; ring

theorem sumOn_congr {α β : Type*} [AddCommMonoid β]
    (xs : List α) {f g : α → β} (h : ∀ i ∈ xs, f i = g i) :
    sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [sumOn_cons, sumOn_cons, h x (by simp)]
      rw [ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem sumOn_le {α : Type*} (xs : List α) {f g : α → ℝ}
    (h : ∀ i ∈ xs, f i ≤ g i) : sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
      exact add_le_add (h x (by simp))
        (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem sumOn_cast {α : Type*} (xs : List α) (f : α → ℚ) :
    ((sumOn xs f : ℚ) : ℝ) = sumOn xs (fun i => (f i : ℝ)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOn_cons, Rat.cast_add, ih]

theorem sumOn_indicator (n k : ℕ) (r : ℝ) :
    sumOn (List.range n) (fun j => if k = j then r else 0) =
      if k < n then r else 0 := by
  induction n with
  | zero => simp [sumOn]
  | succ n ih =>
      rw [List.range_succ, sumOn_append, ih]
      simp only [sumOn_cons, sumOn_nil, add_zero]
      by_cases hk : k < n
      · have hne : k ≠ n := by omega
        simp [hk, hne, show k < n + 1 by omega]
      · by_cases he : k = n
        · subst k
          simp
        · have hn : ¬k < n + 1 := by omega
          simp [hk, he, hn]

def sparseValue (xs : List (ℕ × ℚ)) (v : ℕ → ℝ) : ℝ :=
  sumOn xs (fun ij => (ij.2 : ℝ) * v ij.1)

def sparseCoefficient (xs : List (ℕ × ℚ)) (j : ℕ) : ℚ :=
  sumOn xs (fun ij => if ij.1 = j then ij.2 else 0)

theorem sparseValue_append (xs ys : List (ℕ × ℚ)) (v : ℕ → ℝ) :
    sparseValue (xs ++ ys) v = sparseValue xs v + sparseValue ys v :=
  sumOn_append xs ys _

theorem sparseValue_map (xs : List ℕ) (c : ℚ) (f : ℕ → ℕ) (v : ℕ → ℝ) :
    sparseValue (xs.map (fun j => (f j, c))) v =
      (c : ℝ) * sumOn xs (fun j => v (f j)) := by
  induction xs with
  | nil => simp [sparseValue, sumOn]
  | cons x xs ih =>
      simp only [List.map_cons, sparseValue, sumOn_cons] at ih ⊢
      rw [ih]
      ring

/-- Zero extension makes this identity valid even before a primitive's
index bounds have been established. It never folds an index modulo 22. -/
theorem sparseValue_projection (xs : List (ℕ × ℚ)) (v : ℕ → ℝ) (n : ℕ)
    (hv : ∀ j, n ≤ j → v j = 0) :
    sparseValue xs v = sumOn (List.range n)
      (fun j => (sparseCoefficient xs j : ℝ) * v j) := by
  induction xs with
  | nil => simp [sparseValue, sparseCoefficient, sumOn]
  | cons x xs ih =>
      have hhead : sumOn (List.range n)
          (fun j => ((if x.1 = j then x.2 else 0 : ℚ) : ℝ) * v j) =
          (x.2 : ℝ) * v x.1 := by
        have he : (fun j => ((if x.1 = j then x.2 else 0 : ℚ) : ℝ) * v j) =
            (fun j => if x.1 = j then (x.2 : ℝ) * v x.1 else 0) := by
          funext j
          by_cases hj : x.1 = j
          · subst j
            simp
          · simp [hj]
        rw [he, sumOn_indicator]
        by_cases hlt : x.1 < n
        · simp [hlt]
        · simp [hlt, hv x.1 (by omega)]
      have hsplit : sumOn (List.range n)
          (fun j => (sparseCoefficient (x :: xs) j : ℝ) * v j) =
          sumOn (List.range n)
            (fun j => ((if x.1 = j then x.2 else 0 : ℚ) : ℝ) * v j) +
          sumOn (List.range n) (fun j => (sparseCoefficient xs j : ℝ) * v j) := by
        simp only [sparseCoefficient, sumOn_cons, Rat.cast_add, add_mul, sumOn_add]
      rw [hsplit, hhead, ← ih]
      rfl

def primitiveValue (r : Primitive) (v : ℕ → ℝ) : ℝ :=
  sparseValue (primitiveTerms r) v

theorem primitiveValue_projection (r : Primitive) (v : ℕ → ℝ)
    (hv : ∀ j, 22 ≤ j → v j = 0) :
    primitiveValue r v = sumOn (List.range 22)
      (fun j => (primitiveCoeff r j : ℝ) * v j) :=
  sparseValue_projection (primitiveTerms r) v 22 hv

def weightedValue : List ScalarTerm → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | t :: ts, v => (t.weight : ℝ) * primitiveValue t.row v + weightedValue ts v

theorem weightedValue_projection (ts : List ScalarTerm) (v : ℕ → ℝ)
    (hv : ∀ j, 22 ≤ j → v j = 0) :
    weightedValue ts v = sumOn (List.range 22)
      (fun j => (aggregateCoeff ts j : ℝ) * v j) := by
  induction ts with
  | nil => simp [weightedValue, aggregateCoeff, sumOn]
  | cons t ts ih =>
      rw [weightedValue, primitiveValue_projection _ _ hv, ih, ← sumOn_mul, ← sumOn_add]
      apply sumOn_congr
      intro j hj
      simp only [aggregateCoeff, Rat.cast_add, Rat.cast_mul]
      ring

theorem weightedValue_le (prices : List Price) (ts : List ScalarTerm) (v : ℕ → ℝ)
    (hweight : ∀ t ∈ ts, 0 ≤ t.weight)
    (hrow : ∀ t ∈ ts, primitiveValue t.row v ≤
      ((primitiveRhs prices t.row).getD 0 : ℝ)) :
    weightedValue ts v ≤ (aggregateRhs prices ts : ℝ) := by
  induction ts with
  | nil => simp [weightedValue, aggregateRhs]
  | cons t ts ih =>
      have hw : (0 : ℝ) ≤ (t.weight : ℝ) := by
        exact_mod_cast hweight t (by simp)
      have hf := mul_le_mul_of_nonneg_left (hrow t (by simp)) hw
      have ht := ih (fun s hs => hweight s (List.mem_cons_of_mem _ hs))
        (fun s hs => hrow s (List.mem_cons_of_mem _ hs))
      simpa only [weightedValue, aggregateRhs, Rat.cast_add, Rat.cast_mul] using add_le_add hf ht

private theorem range22_split :
    List.range 22 = List.range 12 ++ (List.range 5).map (fun j => 12 + j) ++
      (List.range 5).map (fun j => 17 + j) := by decide +kernel

theorem coefficients_eliminate (ts : List ScalarTerm) (v : ℕ → ℝ)
    (hv : ∀ j, 22 ≤ j → v j = 0)
    (hcoeff : ∀ j < 5, aggregateCoeff ts (12 + j) = 1 ∧
      aggregateCoeff ts (17 + j) = 0) :
    weightedValue ts v =
      sumOn (List.range 12) (fun j => (aggregateCoeff ts j : ℝ) * v j) +
      sumOn (List.range 5) (fun j => v (12 + j)) := by
  rw [weightedValue_projection _ _ hv, range22_split]
  rw [sumOn_append, sumOn_append, sumOn_map, sumOn_map]
  have hδ : sumOn (List.range 5)
      (fun j => (aggregateCoeff ts (12 + j) : ℝ) * v (12 + j)) =
      sumOn (List.range 5) (fun j => v (12 + j)) := by
    apply sumOn_congr
    intro j hj
    simp [(hcoeff j (List.mem_range.mp hj)).1]
  have hJ : sumOn (List.range 5)
      (fun j => (aggregateCoeff ts (17 + j) : ℝ) * v (17 + j)) = 0 := by
    calc
      _ = sumOn (List.range 5) (fun _ => (0 : ℝ)) := by
        apply sumOn_congr
        intro j hj
        simp [(hcoeff j (List.mem_range.mp hj)).2]
      _ = 0 := by simp [sumOn]
  rw [hδ, hJ, add_zero]

/-- The positive-part deficit estimate uses only the real responsibility
partition. The owner coefficients may have either sign. -/
theorem responsibility_deficit (c : ℕ → ℚ) (q : ℚ) (v : ℕ → ℝ)
    (hbox : ∀ j < 12, 0 ≤ v j ∧ v j ≤ (193 / 2000 : ℝ))
    (hpartition : sumOn (List.range 12) v = 1) :
    (q : ℝ) - (193 / 2000 : ℝ) *
      sumOn (List.range 12) (fun j => (max 0 (q - c j) : ℚ)) ≤
      sumOn (List.range 12) (fun j => (c j : ℝ) * v j) := by
  have hpoint (j : ℕ) (hj : j ∈ List.range 12) :
      (q : ℝ) * v j - (193 / 2000 : ℝ) * ((max 0 (q - c j) : ℚ) : ℝ) ≤
      (c j : ℝ) * v j := by
    have hb := hbox j (List.mem_range.mp hj)
    have hd0 : (0 : ℝ) ≤ ((max 0 (q - c j) : ℚ) : ℝ) := by
      exact_mod_cast (le_max_left 0 (q - c j))
    have hd : (q : ℝ) - (c j : ℝ) ≤ ((max 0 (q - c j) : ℚ) : ℝ) := by
      exact_mod_cast (le_max_right 0 (q - c j))
    have hm := mul_le_mul_of_nonneg_right hd hb.1
    have hm' := mul_le_mul_of_nonneg_left hb.2 hd0
    nlinarith
  have hsum := sumOn_le (List.range 12) hpoint
  rw [sumOn_sub, sumOn_mul, sumOn_mul, hpartition, mul_one, ← sumOn_cast] at hsum
  exact hsum

/-- Soundness of the original scalar checker, before geometric primitive
instantiation.  `hrow` is an explicit mathematical hypothesis here and is
discharged by `ActualScalarGeometry`, never by the finite row checker. -/
theorem scalarCheck_algebra (prices : List Price) (p : Parameter) (role : ScalarCertificate)
    (edgeShift ownerShift : ℕ) (reflected : Bool)
    (hcheck : scalarCheck prices p role edgeShift ownerShift reflected = true)
    (v : ℕ → ℝ) (hzero : ∀ j, 22 ≤ j → v j = 0)
    (hbox : ∀ j < 12, 0 ≤ v j ∧ v j ≤ (193 / 2000 : ℝ))
    (hpartition : sumOn (List.range 12) v = 1)
    (hwinding : 1 ≤ sumOn (List.range 5) (fun j => v (12 + j)))
    (hrow : ∀ t ∈ mappedTerms role edgeShift ownerShift reflected,
      primitiveValue t.row v ≤ ((primitiveRhs prices t.row).getD 0 : ℝ)) : False := by
  let ts := mappedTerms role edgeShift ownerShift reflected
  have hc := hcheck
  simp only [scalarCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hterms : ts.all (fun t => decide (0 < t.weight) && primitiveCheck p t.row &&
      (primitiveRhs prices t.row).isSome) = true := by tauto
  have hcoeffs : (List.range 5).all (fun j =>
      decide (aggregateCoeff ts (12 + j) = 1 ∧ aggregateCoeff ts (17 + j) = 0)) = true := by
    tauto
  have hcap : scalarCapacity prices ts role.responsibilityPrice = role.certifiedCapacity ∧
      role.certifiedCapacity < 1 := by tauto
  have hweight : ∀ t ∈ ts, 0 ≤ t.weight := by
    intro t ht
    have h := List.all_eq_true.mp hterms t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : 0 < t.weight := by tauto
    exact hp.le
  have hcoeff : ∀ j < 5, aggregateCoeff ts (12 + j) = 1 ∧
      aggregateCoeff ts (17 + j) = 0 := by
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp hcoeffs j (List.mem_range.mpr hj))
  have hsum := weightedValue_le prices ts v hweight hrow
  rw [coefficients_eliminate ts v hzero hcoeff] at hsum
  have hdef := responsibility_deficit (aggregateCoeff ts) role.responsibilityPrice v hbox hpartition
  have hcapR : (scalarCapacity prices ts role.responsibilityPrice : ℝ) < 1 := by
    exact_mod_cast hcap.1.trans_lt hcap.2
  have hformula : (scalarCapacity prices ts role.responsibilityPrice : ℝ) =
      (aggregateRhs prices ts : ℝ) - (role.responsibilityPrice : ℝ) +
      (193 / 2000 : ℝ) *
        ((sumOn (List.range 12) (fun j => max 0
          (role.responsibilityPrice - aggregateCoeff ts j)) : ℚ) : ℝ) := by
    simp only [scalarCapacity, sumOn, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat]
  rw [hformula] at hcapR
  linarith

end
end DiskCovering.N17.Lower.Classification.ActualScalar
