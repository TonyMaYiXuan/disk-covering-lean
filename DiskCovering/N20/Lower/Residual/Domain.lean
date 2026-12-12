module

public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-! Closed rational angle boxes and their exact difference-bound tightening.
The omitted angle is the distinguished anchor zero, whose turn is exactly 0.
Every tightening and split is proved to retain every actual real angle vector.
-/

namespace DiskCovering.N20.Lower.Residual.Forest

open Exact.Interval

abbrev AngleBox (n : ℕ) := Fin n → Bounds
abbrev DifferenceBounds (n : ℕ) := Fin (n+1) → Fin (n+1) → ℚ

def InBox {n : ℕ} (b : AngleBox n) (u : Fin n → ℝ) : Prop :=
  ∀ i, Contains (b i) (u i)

def fullAngle {n : ℕ} (u : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cases 0 u
def fullLower {n : ℕ} (b : AngleBox n) : Fin (n+1) → ℚ :=
  Fin.cases 0 (fun i => (b i).lo)
def fullUpper {n : ℕ} (b : AngleBox n) : Fin (n+1) → ℚ :=
  Fin.cases 0 (fun i => (b i).hi)

def InDifference {n : ℕ} (M : DifferenceBounds n) (u : Fin n → ℝ) : Prop :=
  ∀ i j, fullAngle u j - fullAngle u i ≤ (M i j : ℝ)

def rootBox {n : ℕ} (M : DifferenceBounds n) : AngleBox n :=
  fun i => ⟨-M i.succ 0, M 0 i.succ⟩

theorem rootBox_mem {n : ℕ} {M : DifferenceBounds n} {u : Fin n → ℝ}
    (h : InDifference M u) : InBox (rootBox M) u := by
  intro i
  have hl := h i.succ 0
  have hh := h 0 i.succ
  simp only [fullAngle, Fin.cases_zero, Fin.cases_succ] at hl hh
  constructor
  · change ((-M i.succ 0 : ℚ) : ℝ) ≤ u i
    push_cast
    linarith
  · simpa [rootBox] using hh

theorem full_bounds {n : ℕ} {b : AngleBox n} {u : Fin n → ℝ}
    (h : InBox b u) (i : Fin (n+1)) :
    (fullLower b i : ℝ) ≤ fullAngle u i ∧
      fullAngle u i ≤ (fullUpper b i : ℝ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fullLower, fullUpper, fullAngle]
  · simpa [fullLower, fullUpper, fullAngle, Contains] using h j

private theorem fold_max_le (xs : List ℚ) (a : ℚ) (r : ℝ)
    (ha : (a : ℝ) ≤ r) (hx : ∀ x ∈ xs, (x : ℝ) ≤ r) :
    ((xs.foldr max a : ℚ) : ℝ) ≤ r := by
  induction xs with
  | nil => exact ha
  | cons x xs ih =>
    have htail := ih (fun y hy => hx y (by simp [hy]))
    change ((max x (xs.foldr max a) : ℚ) : ℝ) ≤ r
    by_cases h : x ≤ xs.foldr max a
    · rwa [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]
      exact hx x (by simp)

private theorem le_fold_min (xs : List ℚ) (a : ℚ) (r : ℝ)
    (ha : r ≤ (a : ℝ)) (hx : ∀ x ∈ xs, r ≤ (x : ℝ)) :
    r ≤ ((xs.foldr min a : ℚ) : ℝ) := by
  induction xs with
  | nil => exact ha
  | cons x xs ih =>
    have htail := ih (fun y hy => hx y (by simp [hy]))
    change r ≤ ((min x (xs.foldr min a) : ℚ) : ℝ)
    by_cases h : x ≤ xs.foldr min a
    · rw [min_eq_left h]
      exact hx x (by simp)
    · rwa [min_eq_right (le_of_not_ge h)]

/-- One exact simultaneous difference-bound tightening.  Keeping the old
endpoints in the folds makes the operation sound even before diagonal-zero
normalization of the supplied matrix. -/
def tighten {n : ℕ} (M : DifferenceBounds n) (b : AngleBox n) : AngleBox n :=
  fun j =>
    ⟨(List.ofFn (fun i : Fin (n+1) => fullLower b i - M j.succ i)).foldr
        max (b j).lo,
     (List.ofFn (fun i : Fin (n+1) => fullUpper b i + M i j.succ)).foldr
        min (b j).hi⟩

theorem tighten_mem {n : ℕ} {M : DifferenceBounds n} {b : AngleBox n}
    {u : Fin n → ℝ} (hb : InBox b u) (hM : InDifference M u) :
    InBox (tighten M b) u := by
  intro j
  constructor
  · apply fold_max_le _ _ _ (hb j).1
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have hi := (full_bounds hb i).1
    have hd := hM j.succ i
    simp only [fullAngle, Fin.cases_succ] at hi hd
    push_cast
    linarith
  · apply le_fold_min _ _ _ (hb j).2
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have hi := (full_bounds hb i).2
    have hd := hM i j.succ
    simp only [fullAngle, Fin.cases_succ] at hi hd
    push_cast
    linarith

def emptyCheck {n : ℕ} (b : AngleBox n) : Bool :=
  decide (∃ i, (b i).hi < (b i).lo)

theorem emptyCheck_sound {n : ℕ} {b : AngleBox n} {u : Fin n → ℝ}
    (hc : emptyCheck b = true) (hu : InBox b u) : False := by
  unfold emptyCheck at hc
  obtain ⟨i, hi⟩ := of_decide_eq_true hc
  have hiR : ((b i).hi : ℝ) < ((b i).lo : ℝ) := by exact_mod_cast hi
  exact (not_lt_of_ge ((hu i).1.trans (hu i).2)) hiR

def leftBox {n : ℕ} (b : AngleBox n) (axis : Fin n) (mid : ℚ) : AngleBox n :=
  fun i => if i = axis then ⟨(b i).lo, mid⟩ else b i

def rightBox {n : ℕ} (b : AngleBox n) (axis : Fin n) (mid : ℚ) : AngleBox n :=
  fun i => if i = axis then ⟨mid, (b i).hi⟩ else b i

theorem split_covers {n : ℕ} {b : AngleBox n} {u : Fin n → ℝ}
    (axis : Fin n) (mid : ℚ) (hu : InBox b u) :
    InBox (leftBox b axis mid) u ∨ InBox (rightBox b axis mid) u := by
  by_cases h : u axis ≤ (mid : ℝ)
  · left
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [leftBox, Contains] using And.intro (hu axis).1 h
    · simpa [leftBox, hi] using hu i
  · right
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [rightBox, Contains] using And.intro (le_of_not_ge h) (hu axis).2
    · simpa [rightBox, hi] using hu i

def refinesCheck {n : ℕ} (target source : DifferenceBounds n) : Bool :=
  decide (∀ i j, target i j ≤ source i j)

theorem refinesCheck_sound {n : ℕ} {target source : DifferenceBounds n}
    (hc : refinesCheck target source = true) {u : Fin n → ℝ}
    (hu : InDifference target u) : InDifference source u := by
  unfold refinesCheck at hc
  have h : ∀ i j, target i j ≤ source i j := of_decide_eq_true hc
  intro i j
  exact (hu i j).trans (by exact_mod_cast h i j)

end DiskCovering.N20.Lower.Residual.Forest
