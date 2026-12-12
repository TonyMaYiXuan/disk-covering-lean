module

public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.N25.Lower.B15.DoubleFan.PhaseModel
public import DiskCovering.Energy.Graph.JointQuadraticForm
public import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

namespace DiskCovering.N25.Lower.B15.DoubleFan.PhaseGram

open scoped BigOperators
open Energy.Graph.JointQuadraticForm
local notation "rowDot" => Energy.Graph.JointQuadraticForm.dot

abbrev Row := Fin 15 → ℚ
abbrev MatrixQ := QMatrix 15
abbrev Rows := Nat → Row
abbrev Prices := List (Nat × ℚ)

def basis (a : Fin 15) : Row := fun i => if i=a then 1 else 0
def one : Row := basis 0
def angle (a : Fin 15) : Row := if a=0 then (fun _ => 0) else basis a
def plus (u v : Row) : Row := fun i => u i + v i
def times (c : ℚ) (v : Row) : Row := fun i => c * v i
def minus (u v : Row) : Row := plus u (times (-1) v)
def gap (i : Fin 15) : Row :=
  plus (minus (angle (i+1)) (angle i)) (if i=14 then one else fun _ => 0)

def cap : ℚ := 768676 / 10^7
def floorSquared : ℚ := (23914631173811/10^14)^2 + 1/10^7

def initial (j : Nat) : Row :=
  if h0 : j=0 then one else if h1 : j≤15 then gap ⟨j-1, by omega⟩
  else if h2 : j≤30 then minus (times cap one) (gap ⟨j-16, by omega⟩) else fun _ => 0

def extend (n : Nat) (R : Rows) (v : Row) : Rows := fun j => if j=n then v else R j

def combination (R : Rows) : Prices → Row
  | [] => fun _ => 0
  | (i,p) :: rest => plus (times (max 0 p) (R i)) (combination R rest)

structure Term where
  weight : ℚ
  left : Prices
  right : Prices

def productMatrix (R : Rows) (t : Term) : MatrixQ :=
  let a := Vector.ofFn (combination R t.left)
  let b := Vector.ofFn (combination R t.right)
  fun i j => max 0 t.weight * symOuter a.get b.get i j

def paid (R : Rows) : List Term → MatrixQ
  | [] => fun _ _ => 0
  | t :: ts => fun i j => productMatrix R t i j + paid R ts i j

inductive Tree where
  | leaf (terms : List Term)
  | split (side : Row) (left right : Tree)

def gram (A : MatrixQ) : Energy.Graph.GramDomination.Certificate 15 15 :=
  let s := Exact.Matrix.RationalLDL.final A
  ⟨fun k i => s.lower i k,s.pivots⟩

def Tree.check (Q : MatrixQ) (R : Rows) (n : Nat) : Tree → Bool
  | .leaf ts =>
      let A := Exact.Certificate.FiniteTable.materialize (fun i j => Q i j-paid R ts i j)
      Energy.Graph.GramDomination.check A.get (gram A.get)
  | .split side a b =>
      Tree.check Q (extend n R side) (n+1) a &&
      Tree.check Q (extend n R (times (-1) side)) (n+1) b

def shift (i j : Fin 15) (p : PhasePair) : Row :=
  minus (minus (angle j) (angle i)) (times p.sample.argument one)

def pairForm (i j : Fin 15) (p : PhasePair) : MatrixQ :=
  let d := shift i j p
  fun a b => p.base * outer one one a b +
    (p.slope * symOuter one d a b + p.quadratic * outer d d a b)

def matrix (pair : Fin 105 → Fin 15 × Fin 15) (p : Fin 105 → PhasePair) : MatrixQ :=
  fun i j => (∑ e, pairForm (pair e).1 (pair e).2 (p e) i j) - floorSquared*outer one one i j

noncomputable section

theorem dot_plus (u v : Row) (x : Fin 15 → ℝ) :
    rowDot (plus u v) x = rowDot u x + rowDot v x := by
  simp only [plus,Energy.Graph.JointQuadraticForm.dot,Rat.cast_add,add_mul,Finset.sum_add_distrib]

theorem dot_times (w : ℚ) (v : Row) (x : Fin 15 → ℝ) :
    rowDot (times w v) x = (w : ℝ) * rowDot v x := by
  simp only [times,Energy.Graph.JointQuadraticForm.dot,Rat.cast_mul,mul_assoc,Finset.mul_sum]

theorem dot_minus (u v : Row) (x : Fin 15 → ℝ) :
    rowDot (minus u v) x = rowDot u x-rowDot v x := by
  rw [minus,dot_plus,dot_times]
  norm_num
  ring

theorem combination_nonneg (R : Rows) (x : Fin 15 → ℝ) (hr : ∀ j, 0 ≤ rowDot (R j) x)
    (prices : Prices) : 0 ≤ rowDot (combination R prices) x := by
  induction prices with
  | nil => simp [combination,Energy.Graph.JointQuadraticForm.dot]
  | cons t ts ih =>
    rcases t with ⟨i,p⟩
    rw [combination,dot_plus,dot_times]
    exact add_nonneg (mul_nonneg (by exact_mod_cast le_max_left (0 : ℚ) p) (hr i)) ih

theorem paid_nonneg (R : Rows) (x : Fin 15 → ℝ) (hr : ∀ j, 0 ≤ rowDot (R j) x)
    (terms : List Term) : 0 ≤ qEval (paid R terms) x := by
  induction terms with
  | nil => simp [paid,qEval]
  | cons t ts ih =>
    change 0 ≤ qEval (fun i j => productMatrix R t i j + paid R ts i j) x
    rw [eval_add]
    apply add_nonneg _ ih
    dsimp only [productMatrix]
    rw [Exact.Certificate.FiniteTable.vector_get_ofFn,Exact.Certificate.FiniteTable.vector_get_ofFn,eval_smul,eval_symOuter]
    exact mul_nonneg (by exact_mod_cast le_max_left (0 : ℚ) t.weight)
      (mul_nonneg (combination_nonneg R x hr t.left) (combination_nonneg R x hr t.right))

theorem Tree.sound (tree : Tree) (Q : MatrixQ) (R : Rows) (n : Nat) (x : Fin 15 → ℝ)
    (h : Tree.check Q R n tree = true) (hr : ∀ j, 0 ≤ rowDot (R j) x) :
    0 ≤ qEval Q x := by
  induction tree generalizing R n with
  | leaf ts =>
    change Energy.Graph.GramDomination.check _ _ = true at h
    simp only [Exact.Certificate.FiniteTable.materialize_get] at h
    have hg := Energy.Graph.GramDomination.check_sound _ _ h x
    change 0 ≤ qEval (fun i j => Q i j - paid R ts i j) x at hg
    rw [eval_sub] at hg
    linarith [paid_nonneg R x hr ts]
  | split side left right ihLeft ihRight =>
    have hh := Bool.and_eq_true_iff.mp h
    by_cases hs : 0 ≤ rowDot side x
    · apply ihLeft (extend n R side) (n+1) hh.1
      intro j
      by_cases hj : j=n
      · simpa [extend,hj] using hs
      · simpa [extend,hj] using hr j
    · apply ihRight (extend n R (times (-1) side)) (n+1) hh.2
      intro j
      by_cases hj : j=n
      · simp [extend,hj,dot_times]
        linarith
      · simpa [extend,hj] using hr j

def point (u : Fin 15 → ℝ) (i : Fin 15) : ℝ := if i=0 then 1 else u i-u 0

theorem dot_basis (k : Fin 15) (x : Fin 15 → ℝ) : rowDot (basis k) x = x k := by
  classical
  simp [Energy.Graph.JointQuadraticForm.dot,basis,apply_ite,ite_mul]

theorem dot_one (u : Fin 15 → ℝ) : rowDot one (point u) = 1 := by
  simp [one,dot_basis,point]

theorem dot_angle (i : Fin 15) (u : Fin 15 → ℝ) : rowDot (angle i) (point u) = u i-u 0 := by
  by_cases h : i=0
  · simp [angle,h,Energy.Graph.JointQuadraticForm.dot]
  · simp [angle,h,dot_basis,point]

def trueGap (u : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  (u (i+1)-u i) + if i=14 then 1 else 0

theorem dot_gap (i : Fin 15) (u : Fin 15 → ℝ) : rowDot (gap i) (point u) = trueGap u i := by
  rw [gap,dot_plus,dot_minus,dot_angle,dot_angle]
  by_cases h : i=14
  · simp only [trueGap, ite_eq_left h, dot_one]
    ring
  · simp [trueGap,h,Energy.Graph.JointQuadraticForm.dot]

theorem initial_nonneg (u : Fin 15 → ℝ)
    (hg : ∀ i, 0 ≤ trueGap u i ∧ trueGap u i ≤ (cap : ℝ)) :
    ∀ j, 0 ≤ rowDot (initial j) (point u) := by
  intro j
  by_cases h0 : j=0
  · simp [initial,h0,dot_one]
  by_cases h1 : j≤15
  · simpa [initial,h0,h1,dot_gap] using (hg ⟨j-1, by omega⟩).1
  by_cases h2 : j≤30
  · simpa [initial,h0,h1,h2,dot_minus,dot_times,dot_one,dot_gap] using
      sub_nonneg.mpr (hg ⟨j-16, by omega⟩).2
  · simp [initial,h0,h1,h2,Energy.Graph.JointQuadraticForm.dot]

theorem eval_pair (i j : Fin 15) (p : PhasePair) (u : Fin 15 → ℝ) :
    qEval (pairForm i j p) (point u) = p.eval (u j-u i) := by
  have hd : rowDot (shift i j p) (point u) = u j-u i-p.sample.argument := by
    rw [shift,dot_minus,dot_minus,dot_angle,dot_angle,dot_times,dot_one]
    ring
  dsimp only [pairForm]
  rw [eval_add,eval_add,eval_smul,eval_smul,eval_smul,eval_outer_self,eval_symOuter,eval_outer_self]
  rw [dot_one,hd]
  dsimp only [DiskCovering.N25.Lower.B15.DoubleFan.PhasePair.eval]
  ring

theorem matrix_lower (pair : Fin 105 → Fin 15 × Fin 15) (p : Fin 105 → PhasePair)
    (u : Fin 15 → ℝ) (tree : Tree)
    (hc : Tree.check (matrix pair p) initial 31 tree = true)
    (hg : ∀ i, 0 ≤ trueGap u i ∧ trueGap u i ≤ (cap : ℝ)) :
    (floorSquared : ℝ) ≤ ∑ e, (p e).eval (u (pair e).2-u (pair e).1) := by
  have h := Tree.sound tree _ initial 31 (point u) hc (initial_nonneg u hg)
  change 0 ≤ qEval (fun i j =>
    (∑ e, pairForm (pair e).1 (pair e).2 (p e) i j) - floorSquared*outer one one i j)
      (point u) at h
  rw [eval_sub,eval_sum,eval_smul,eval_outer_self,dot_one] at h
  simp_rw [eval_pair] at h
  nlinarith only [h]

end
end DiskCovering.N25.Lower.B15.DoubleFan.PhaseGram
