module

public import DiskCovering.N21.Lower.Residual.CappedMatrix

@[expose] public section

/-! Integer execution of the complete fourteen-coordinate capped-simplex gate.

The input is the homogeneous matrix after subtracting the integer threshold.
Both applications of the capped-simplex linear minimum are retained.  The
outer 1092 vertices are the original `CappedMatrix.vertices`; the inner
minimum uses three proposed indices and checks all its order obligations.
No correctness property of the proposal scan is trusted.

The executable gate holds concrete arrays: the matrix, its two scaled row
arrays, the 91 nonempty pair rows, and each fourteen-entry coefficient row.
The pair rows and scaled rows are constructed only after the entrywise gate
fails.  There is no rational arithmetic in either branch of this gate.
-/
namespace DiskCovering.N21.Lower.Residual.CappedInteger

open scoped BigOperators
open Energy.Analytic.QuadraticSimplex
open DiskCovering.N21.Lower.Residual.CappedMatrix (Triple cap remainder triple vertex)

def initial (f : Fin 14 → ℤ) : Triple :=
  let a := f 0
  let b := f 1
  let k := f 2
  if a ≤ b then
    if b ≤ k then ⟨0,1,2⟩
    else if a ≤ k then ⟨0,2,1⟩ else ⟨2,0,1⟩
  else
    if a ≤ k then ⟨1,0,2⟩
    else if b ≤ k then ⟨1,2,0⟩ else ⟨2,1,0⟩

def insert (f : Fin 14 → ℤ) (t : Triple) (i : Fin 14) : Triple :=
  let value := f i
  if value ≤ f t.a then ⟨i,t.a,t.b⟩
  else if value ≤ f t.b then ⟨t.a,i,t.b⟩
  else if value ≤ f t.k then ⟨t.a,t.b,i⟩ else t

def remainingIndices : List (Fin 14) := (List.finRange 14).drop 3

/-- A bounded linear scan proposes the three minimum indices. -/
def smallest (f : Fin 14 → ℤ) : Triple :=
  remainingIndices.foldl (insert f) (initial f)

def minimumCheck (f : Fin 14 → ℤ) : Bool :=
  let t := smallest f
  let a := f t.a
  let b := f t.b
  let k := f t.k
  decide (t.a ≠ t.b ∧ t.k ≠ t.a ∧ t.k ≠ t.b ∧
    a ≤ k ∧ b ≤ k ∧
    (∀ i, i ≠ t.a → i ≠ t.b → k ≤ f i) ∧
    0 ≤ 84661117 * (a + b) + 15933404 * k)

theorem minimumCheck_sound (f : Fin 14 → ℤ) (h : minimumCheck f = true)
    (x : Fin 14 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i, x i ≤ (cap : ℝ)) (hs : ∑ i, x i = 1) :
    0 ≤ ∑ i, x i * (f i : ℝ) := by
  have ht : (smallest f).a ≠ (smallest f).b ∧
      (smallest f).k ≠ (smallest f).a ∧ (smallest f).k ≠ (smallest f).b ∧
      f (smallest f).a ≤ f (smallest f).k ∧
      f (smallest f).b ≤ f (smallest f).k ∧
      (∀ i, i ≠ (smallest f).a → i ≠ (smallest f).b → f (smallest f).k ≤ f i) ∧
      0 ≤ 84661117 * (f (smallest f).a + f (smallest f).b) +
        15933404 * f (smallest f).k := by
    simpa only [minimumCheck, decide_eq_true_eq] using h
  rcases ht with ⟨hab,_,_,ha,hb,hr,hval⟩
  have hl := DiskCovering.N21.Lower.Residual.CappedMatrix.linear_bound (cap : ℝ) x (fun i => (f i : ℝ))
    hx hc hs (smallest f).a (smallest f).b (smallest f).k hab
    (by exact_mod_cast ha) (by exact_mod_cast hb)
    (fun i hia hib => by exact_mod_cast hr i hia hib)
  have hv : (0 : ℝ) ≤ 84661117 *
      ((f (smallest f).a : ℝ) + (f (smallest f).b : ℝ)) +
        15933404 * (f (smallest f).k : ℝ) := by
    exact_mod_cast hval
  have hscaled : (0 : ℝ) ≤ (cap : ℝ) *
      ((f (smallest f).a : ℝ) + (f (smallest f).b : ℝ)) +
        (1 - 2 * (cap : ℝ)) * (f (smallest f).k : ℝ) := by
    norm_num [cap]
    linarith
  exact hscaled.trans hl

def coefficients (M : Fin 14 → Fin 14 → ℤ) (v : Fin 1092) (j : Fin 14) : ℤ :=
  84661117 * (M (triple v).a j + M (triple v).b j) +
    15933404 * M (triple v).k j

theorem coefficients_cast (M : Fin 14 → Fin 14 → ℤ) (v : Fin 1092) (j : Fin 14) :
    (coefficients M v j : ℝ) =
      185255638 * ∑ i, (vertex v i : ℝ) * (M i j : ℝ) := by
  rw [DiskCovering.N21.Lower.Residual.CappedMatrix.vertex_linear]
  norm_num [coefficients, cap, remainder]
  ring

/-- Only `a < b` rows are materialized: 91 rows of fourteen integers.
The surrounding fourteen-by-fourteen array supplies direct bounded reads. -/
def pairData (M : Fin 14 → Fin 14 → ℤ) : Array (Array (Array ℤ)) :=
  Array.ofFn (fun a : Fin 14 => Array.ofFn (fun b : Fin 14 =>
    if a < b then Array.ofFn (fun j : Fin 14 => M a j + M b j) else #[]))

def coefficientValues (pairs : Array (Array (Array ℤ)))
    (last : Array (Array ℤ)) (v : Fin 1092) : Array ℤ :=
  let t := triple v
  let pairRow := (pairs.getD t.a.val #[]).getD t.b.val #[]
  let lastRow := last.getD t.k.val #[]
  Array.ofFn (fun j : Fin 14 => pairRow.getD j.val 0 + lastRow.getD j.val 0)

def coefficientCheck (pairs : Array (Array (Array ℤ)))
    (last : Array (Array ℤ)) (v : Fin 1092) : Bool :=
  let values := coefficientValues pairs last v
  minimumCheck (fun j => values.getD j.val 0)

theorem coefficientCheck_eq (M : Fin 14 → Fin 14 → ℤ) (v : Fin 1092) :
    coefficientCheck (pairData (fun i j => 84661117 * M i j))
      (Energy.Graph.IntervalMatrixPositive.matrixData (fun i j => 15933404 * M i j)) v =
        minimumCheck (coefficients M v) := by
  have hread : (fun j : Fin 14 =>
      (coefficientValues (pairData (fun i j => 84661117 * M i j))
        (Energy.Graph.IntervalMatrixPositive.matrixData (fun i j => 15933404 * M i j)) v).getD
          j.val 0) = coefficients M v := by
    funext j
    have hab := (DiskCovering.N21.Lower.Residual.CappedMatrix.vertices_shape.2 v).1
    simp [coefficientValues, pairData, Energy.Graph.IntervalMatrixPositive.matrixData,
      coefficients, hab, mul_add]
  simp only [coefficientCheck, hread]

def checkEntries (A : Fin 14 → Fin 14 → ℤ) : Bool :=
  if ∀ i j, 0 ≤ A i j then true else
    let first := Energy.Graph.IntervalMatrixPositive.matrixData (fun i j => 84661117 * A i j)
    let last := Energy.Graph.IntervalMatrixPositive.matrixData (fun i j => 15933404 * A i j)
    let pairs := pairData (Energy.Graph.IntervalMatrixPositive.matrixRead 0 first)
    decide (∀ v : Fin 1092, coefficientCheck pairs last v = true)

def check (M : Fin 14 → Fin 14 → ℤ) : Bool :=
  checkEntries (Energy.Graph.IntervalMatrixPositive.matrixRead 0 (Energy.Graph.IntervalMatrixPositive.matrixData M))

private theorem read_matrixData (M : Fin 14 → Fin 14 → ℤ) :
    (Energy.Graph.IntervalMatrixPositive.matrixRead 0 (Energy.Graph.IntervalMatrixPositive.matrixData M) :
      Fin 14 → Fin 14 → ℤ) = M := by
  funext i j
  exact Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData 0 M i j

private theorem if_true_iff (p : Prop) [Decidable p] (b : Bool) :
    (if p then true else b) = true ↔ p ∨ b = true := by
  by_cases h : p
  · simp [h]
  · simp [h]

theorem check_iff (M : Fin 14 → Fin 14 → ℤ) :
    check M = true ↔ (∀ i j, 0 ≤ M i j) ∨
      (∀ v : Fin 1092, minimumCheck (coefficients M v) = true) := by
  rw [check, read_matrixData]
  unfold checkEntries
  simp only [read_matrixData]
  refine (if_true_iff _ _).trans (or_congr Iff.rfl ?_)
  rw [decide_eq_true_eq]
  exact forall_congr' fun v => (congrArg (· = true) (coefficientCheck_eq M v)).to_iff

/-- Both minima range over the complete original closed capped simplex.
The inner minimum is valid for every admissible point; the outer minimum
uses `linear_min_at_vertex`, hence includes all cross-vertex pairs. -/
theorem sound (M : Fin 14 → Fin 14 → ℤ) (h : check M = true)
    (x : Fin 14 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i, x i ≤ (cap : ℝ)) (hs : ∑ i, x i = 1) :
    0 ≤ average x (fun i j => (M i j : ℝ)) := by
  rcases (check_iff M).mp h with hentry | hvertex
  · rw [← average_const x hs (0 : ℝ)]
    exact average_mono x hx _ _ (fun i j => by exact_mod_cast hentry i j)
  · obtain ⟨v,hv⟩ := DiskCovering.N21.Lower.Residual.CappedMatrix.linear_min_at_vertex x
      (fun i => ∑ j, x j * (M i j : ℝ)) hx hc hs
    have hlow := minimumCheck_sound (coefficients M v) (hvertex v) x hx hc hs
    have heq : (∑ j, x j * (coefficients M v j : ℝ)) =
        185255638 * ∑ i, (vertex v i : ℝ) * (∑ j, x j * (M i j : ℝ)) := by
      simp only [coefficients_cast, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq] at hlow
    have hnonneg : 0 ≤ ∑ i, (vertex v i : ℝ) * (∑ j, x j * (M i j : ℝ)) := by
      linarith
    have havg : (∑ i, x i * (∑ j, x j * (M i j : ℝ))) =
        average x (fun i j => (M i j : ℝ)) := by
      simp only [average, Finset.mul_sum, mul_assoc]
    exact (hnonneg.trans hv).trans_eq havg

/-- Exact positive-denominator transport, including the original margin.
Subtracting a constant matrix subtracts that constant because `∑ x = 1`. -/
theorem scaled_sound (M : Fin 14 → Fin 14 → ℤ) (denominator target margin : ℚ)
    (threshold : ℤ) (hden : 0 < denominator) (hmargin : 0 < margin)
    (hthreshold : (threshold : ℚ) / denominator = target + margin)
    (h : check (fun i j => M i j - threshold) = true)
    (x : Fin 14 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i, x i ≤ (cap : ℝ)) (hs : ∑ i, x i = 1) :
    (target : ℝ) < average x (fun i j => (((M i j : ℚ) / denominator : ℚ) : ℝ)) := by
  have hn := sound (fun i j => M i j - threshold) h x hx hc hs
  have havg : average x (fun i j => ((M i j - threshold : ℤ) : ℝ)) =
      average x (fun i j => (M i j : ℝ)) - (threshold : ℝ) := by
    have hcast : (fun i j => ((M i j - threshold : ℤ) : ℝ)) =
        (fun i j => (M i j : ℝ) + -(threshold : ℝ)) := by
      funext i j
      rw [Int.cast_sub, sub_eq_add_neg]
    rw [hcast, average_add, average_const x hs, sub_eq_add_neg]
  rw [havg] at hn
  have hd : (0 : ℝ) < denominator := by exact_mod_cast hden
  have hm : (0 : ℝ) < margin := by exact_mod_cast hmargin
  have ht : (threshold : ℝ) / (denominator : ℝ) =
      ((target + margin : ℚ) : ℝ) := by exact_mod_cast hthreshold
  have hl := (div_le_div_iff_of_pos_right hd).mpr (sub_nonneg.mp hn)
  rw [ht] at hl
  have hscale : average x (fun i j => (((M i j : ℚ) / denominator : ℚ) : ℝ)) =
      (average x (fun i j => (M i j : ℝ))) / (denominator : ℝ) := by
    simp only [Rat.cast_div, Rat.cast_intCast]
    have hf : (fun i j => (M i j : ℝ) / (denominator : ℝ)) =
        (fun i j => (denominator : ℝ)⁻¹ * (M i j : ℝ)) := by
      funext i j
      ring
    rw [hf, average_smul]
    ring
  rw [hscale]
  push_cast at hl
  linarith

end DiskCovering.N21.Lower.Residual.CappedInteger
