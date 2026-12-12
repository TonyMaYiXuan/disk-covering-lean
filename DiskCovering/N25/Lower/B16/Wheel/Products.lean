module

public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.N25.Lower.B15.K9.Exterior.CubicPhase
public import DiskCovering.N25.Lower.B15.DoubleFan.PhaseGram
public import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Products

open B15.DoubleFan

open scoped BigOperators
open Energy.Graph.JointQuadraticForm
local notation "rowDot" => Energy.Graph.JointQuadraticForm.dot

abbrev Row := Fin 16 → ℚ
abbrev MatrixQ := QMatrix 16
abbrev Rows := Nat → Row
abbrev Prices := List (Nat × ℚ)

def basis (a : Fin 16) : Row := fun i => if i=a then 1 else 0
def one : Row := basis 0
def angle (a : Fin 16) : Row := if a=0 then (fun _ => 0) else basis a
def plus (u v : Row) : Row := fun i => u i + v i
def times (c : ℚ) (v : Row) : Row := fun i => c * v i
def minus (u v : Row) : Row := plus u (times (-1) v)
def gap (i : Fin 16) : Row :=
  plus (minus (angle (i+1)) (angle i)) (if i=15 then one else fun _ => 0)

abbrev cap := B15.DoubleFan.PhaseGram.cap
abbrev floorSquared := B15.DoubleFan.PhaseGram.floorSquared

abbrev Windows := Fin 16 → Fin 16 → ℚ

def slack (D : Windows) (i j : Fin 16) : Row :=
  plus (times (D i j) one) (minus (angle i) (angle j))

def initial (D : Windows) (j : Nat) : Row :=
  if h0 : j=0 then one else if h1 : j≤16 then gap ⟨j-1, by omega⟩
  else if h2 : j≤32 then minus (times cap one) (gap ⟨j-17, by omega⟩)
  else if h3 : j<289 then slack D ⟨(j-33)/16, by omega⟩ ⟨(j-33)%16, by omega⟩
  else fun _ => 0

def extend (n : Nat) (R : Rows) (v : Row) : Rows := fun j => if j=n then v else R j

def combination (R : Rows) : Prices → Row
  | [] => fun _ => 0
  | (i,p) :: rest => plus (times (max 0 p) (R i)) (combination R rest)

abbrev Term := B15.DoubleFan.PhaseGram.Term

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

def gram (A : MatrixQ) : Energy.Graph.GramDomination.Certificate 16 16 :=
  let s := Exact.Matrix.RationalLDL.final A
  ⟨fun k i => s.lower i k,s.pivots⟩

def Tree.check (Q : MatrixQ) (R : Rows) (n : Nat) : Tree → Bool
  | .leaf ts =>
      let A := Exact.Certificate.FiniteTable.materialize (fun i j => Q i j-paid R ts i j)
      Energy.Graph.GramDomination.check A.get (gram A.get)
  | .split side a b =>
      Tree.check Q (extend n R side) (n+1) a &&
      Tree.check Q (extend n R (times (-1) side)) (n+1) b

def shift (i j : Fin 16) (p : PhasePair) : Row :=
  minus (minus (angle j) (angle i)) (times p.sample.argument one)

def pairForm (i j : Fin 16) (p : PhasePair) : MatrixQ :=
  let d := shift i j p
  fun a b => p.base * outer one one a b +
    (p.slope * symOuter one d a b + p.quadratic * outer d d a b)

def matrix (pair : Fin 120 → Fin 16 × Fin 16) (p : Fin 120 → PhasePair) : MatrixQ :=
  fun i j => (∑ e, pairForm (pair e).1 (pair e).2 (p e) i j) - floorSquared*outer one one i j

noncomputable section

theorem dot_plus (u v : Row) (x : Fin 16 → ℝ) :
    rowDot (plus u v) x = rowDot u x + rowDot v x := by
  simp only [plus,Energy.Graph.JointQuadraticForm.dot,Rat.cast_add,add_mul,Finset.sum_add_distrib]

theorem dot_times (w : ℚ) (v : Row) (x : Fin 16 → ℝ) :
    rowDot (times w v) x = (w : ℝ) * rowDot v x := by
  simp only [times,Energy.Graph.JointQuadraticForm.dot,Rat.cast_mul,mul_assoc,Finset.mul_sum]

theorem dot_minus (u v : Row) (x : Fin 16 → ℝ) :
    rowDot (minus u v) x = rowDot u x-rowDot v x := by
  rw [minus,dot_plus,dot_times]
  norm_num
  ring

theorem combination_nonneg (R : Rows) (x : Fin 16 → ℝ) (hr : ∀ j, 0 ≤ rowDot (R j) x)
    (prices : Prices) : 0 ≤ rowDot (combination R prices) x := by
  induction prices with
  | nil => simp [combination,Energy.Graph.JointQuadraticForm.dot]
  | cons t ts ih =>
    rcases t with ⟨i,p⟩
    rw [combination,dot_plus,dot_times]
    exact add_nonneg (mul_nonneg (by exact_mod_cast le_max_left (0 : ℚ) p) (hr i)) ih

theorem paid_nonneg (R : Rows) (x : Fin 16 → ℝ) (hr : ∀ j, 0 ≤ rowDot (R j) x)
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

theorem Tree.sound (tree : Tree) (Q : MatrixQ) (R : Rows) (n : Nat) (x : Fin 16 → ℝ)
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

def point (u : Fin 16 → ℝ) (i : Fin 16) : ℝ := if i=0 then 1 else u i-u 0

theorem dot_basis (k : Fin 16) (x : Fin 16 → ℝ) : rowDot (basis k) x = x k := by
  classical
  simp [Energy.Graph.JointQuadraticForm.dot,basis,apply_ite,ite_mul]

theorem dot_one (u : Fin 16 → ℝ) : rowDot one (point u) = 1 := by
  simp [one,dot_basis,point]

theorem dot_angle (i : Fin 16) (u : Fin 16 → ℝ) : rowDot (angle i) (point u) = u i-u 0 := by
  by_cases h : i=0
  · simp [angle,h,Energy.Graph.JointQuadraticForm.dot]
  · simp [angle,h,dot_basis,point]

def trueGap (u : Fin 16 → ℝ) (i : Fin 16) : ℝ :=
  (u (i+1)-u i) + if i=15 then 1 else 0

theorem dot_gap (i : Fin 16) (u : Fin 16 → ℝ) : rowDot (gap i) (point u) = trueGap u i := by
  rw [gap,dot_plus,dot_minus,dot_angle,dot_angle]
  by_cases h : i=15
  · simp only [trueGap, ite_eq_left h, dot_one]
    ring
  · simp [trueGap,h,Energy.Graph.JointQuadraticForm.dot]

def Domain (D : Windows) (u : Fin 16 → ℝ) : Prop :=
  (∀ i,0≤trueGap u i ∧ trueGap u i≤(cap:ℝ)) ∧
    ∀ i j,u j-u i≤(D i j:ℝ)

theorem initial_nonneg (D : Windows) (u : Fin 16 → ℝ) (domain : Domain D u) :
    ∀ j, 0 ≤ rowDot (initial D j) (point u) := by
  intro j
  by_cases h0 : j=0
  · simp [initial,h0,dot_one]
  by_cases h1 : j≤16
  · simpa [initial,h0,h1,dot_gap] using (domain.1 ⟨j-1, by omega⟩).1
  by_cases h2 : j≤32
  · simpa [initial,h0,h1,h2,dot_minus,dot_times,dot_one,dot_gap] using
      sub_nonneg.mpr (domain.1 ⟨j-17, by omega⟩).2
  by_cases h3 : j<289
  · simp only [initial,dite_eq_right h0,dite_eq_right h1,dite_eq_right h2,dite_eq_left h3,slack,dot_plus,
      dot_times,dot_one,mul_one,dot_minus,dot_angle]
    linarith only [domain.2 ⟨(j-33)/16, by omega⟩ ⟨(j-33)%16, by omega⟩]
  · simp [initial,h0,h1,h2,h3,Energy.Graph.JointQuadraticForm.dot]

theorem eval_pair (i j : Fin 16) (p : PhasePair) (u : Fin 16 → ℝ) :
    qEval (pairForm i j p) (point u) = p.eval (u j-u i) := by
  have hd : rowDot (shift i j p) (point u) = u j-u i-p.sample.argument := by
    rw [shift,dot_minus,dot_minus,dot_angle,dot_angle,dot_times,dot_one]
    ring
  dsimp only [pairForm]
  rw [eval_add,eval_add,eval_smul,eval_smul,eval_smul,eval_outer_self,eval_symOuter,eval_outer_self]
  rw [dot_one,hd]
  dsimp only [B15.DoubleFan.PhasePair.eval]
  ring

theorem matrix_lower (pair : Fin 120 → Fin 16 × Fin 16) (p : Fin 120 → PhasePair)
    (D : Windows) (u : Fin 16 → ℝ) (tree : Tree)
    (hc : Tree.check (matrix pair p) (initial D) 289 tree = true)
    (hg : Domain D u) :
    (floorSquared : ℝ) ≤ ∑ e, (p e).eval (u (pair e).2-u (pair e).1) := by
  have h := Tree.sound tree (matrix pair p) (initial D) 289 (point u) hc (initial_nonneg D u hg)
  change 0 ≤ qEval (fun i j =>
    (∑ e, pairForm (pair e).1 (pair e).2 (p e) i j) - floorSquared*outer one one i j)
      (point u) at h
  rw [eval_sub,eval_sum,eval_smul,eval_outer_self,dot_one] at h
  simp_rw [eval_pair] at h
  nlinarith only [h]

end
end DiskCovering.N25.Lower.B16.Wheel.Products
