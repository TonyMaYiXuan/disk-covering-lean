module

public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Energy.Simplex.QuarticSimplex

@[expose] public section

/-! Finite sums and products on the maintained exact interval representation.
These operations are executable rationals; the real interpretation is proved
once and does not trust the program that proposes endpoint tables. -/

namespace DiskCovering.N6.Lower.Classification.Fan.FiniteIntervals
open Exact.Interval
open scoped BigOperators

variable {I : Type*} [DecidableEq I]

def sumBox (s : Finset I) (b : I → Bounds) : Bounds :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

omit [DecidableEq I] in
theorem sumBox_contains (s : Finset I) (b : I → Bounds) (f : I → ℝ)
    (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sumBox s b) (∑ i ∈ s, f i) := by
  constructor <;> simp only [sumBox, Rat.cast_sum]
  · exact Finset.sum_le_sum (fun i hi => (h i hi).1)
  · exact Finset.sum_le_sum (fun i hi => (h i hi).2)

/-- A fixed-order finite product, avoiding any noncomputable choice of a
list representing a finite set. This evaluator is used by native checks. -/
def finProdBox : {n : ℕ} → (Fin n → Bounds) → Bounds
  | 0, _ => pointBounds 1
  | n+1, b => mulBounds (b 0) (finProdBox (fun i : Fin n => b i.succ))

theorem finProdBox_contains {n : ℕ} (b : Fin n → Bounds) (f : Fin n → ℝ)
    (h : ∀ i, Contains (b i) (f i)) :
    Contains (finProdBox b) (∏ i, f i) := by
  induction n with
  | zero => simpa [finProdBox] using pointBounds_contains (1 : ℚ)
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      exact mulBounds_contains (h 0)
        (ih (fun i => b i.succ) (fun i => f i.succ) (fun i => h i.succ))

def prodBox {n : ℕ} (s : Finset (Fin n)) (b : Fin n → Bounds) : Bounds :=
  finProdBox (fun i => if i ∈ s then b i else pointBounds 1)

theorem prodBox_contains {n : ℕ} (s : Finset (Fin n))
    (b : Fin n → Bounds) (f : Fin n → ℝ)
    (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (prodBox s b) (∏ i ∈ s, f i) := by
  have hi (i : Fin n) : Contains (if i ∈ s then b i else pointBounds 1)
      (if i ∈ s then f i else 1) := by
    by_cases hm : i ∈ s
    · simpa [hm] using h i hm
    · simpa [hm] using pointBounds_contains (1 : ℚ)
  simpa only [prodBox,Fintype.prod_ite_mem] using finProdBox_contains
    (fun i => if i ∈ s then b i else pointBounds 1)
    (fun i => if i ∈ s then f i else 1) hi

def invBox (b : Bounds) : Bounds := ⟨b.hi⁻¹,b.lo⁻¹⟩

theorem invBox_contains {b : Bounds} {x : ℝ} (hb : 0 < b.lo ∨ b.hi < 0)
    (h : Contains b x) : Contains (invBox b) x⁻¹ :=
  Exact.Interval.inv ⟨hb,le_rfl,le_rfl⟩ h

def polarBox {I : Type*} [Fintype I] (z : I → Bounds)
    (c : Fin 5 → Bounds) (t : Fin 4 → I) : Bounds :=
  sumBox Finset.univ (fun k : Fin 5 =>
    mulBounds (scaleBounds (c k) ((Nat.choose 4 k.val : ℚ)⁻¹))
      (sumBox ((Finset.univ : Finset (Fin 4)).powersetCard k.val)
        (fun s => prodBox s (fun j => z (t j)))))

theorem polarBox_contains {I : Type*} [Fintype I]
    (z : I → Bounds) (c : Fin 5 → Bounds)
    (zr : I → ℝ) (cr : Fin 5 → ℝ)
    (hz : ∀ i, Contains (z i) (zr i))
    (hc : ∀ k, Contains (c k) (cr k)) (t : Fin 4 → I) :
    Contains (polarBox z c t) (Energy.Simplex.QuarticSimplex.polar zr cr t) := by
  unfold polarBox Energy.Simplex.QuarticSimplex.polar
  apply sumBox_contains
  intro k _
  apply mulBounds_contains
  · simpa only [Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv] using
      scaleBounds_contains (hc k) ((Nat.choose 4 k.val : ℚ)⁻¹)
  · apply sumBox_contains
    intro s _
    exact prodBox_contains s _ _ (fun j _ => hz (t j))

end DiskCovering.N6.Lower.Classification.Fan.FiniteIntervals
