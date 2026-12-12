module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

@[expose] public section

namespace DiskCovering.N22.Lower.Candidate.BivariatePolynomial

/-- Constant coefficient first, in both variables. Rows are coefficients of
successive powers of the outer variable. Trailing zero coefficients are legal. -/
abbrev RPoly := List ℤ
abbrev BPoly := List RPoly

noncomputable def dataListEval {α : Type} (e : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => e a + x * dataListEval e x p

noncomputable def evalRPoly (p : RPoly) (x : ℝ) : ℝ := dataListEval (fun a : ℤ => (a : ℝ)) x p
noncomputable def evalBPoly (p : BPoly) (y x : ℝ) : ℝ := dataListEval (fun a => evalRPoly a x) y p

def addCoeffs {α : Type} (plus : α → α → α) : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => plus a b :: addCoeffs plus p q

/-- Convolution by Horner's rule. A missing tail is identically zero. -/
def mulCoeffs {α : Type} (z : α) (plus times : α → α → α) : List α → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => addCoeffs plus ((b :: q).map (times a))
      (z :: mulCoeffs z plus times p (b :: q))

private theorem eval_addCoeffs {α : Type} (e : α → ℝ) (plus : α → α → α)
    (hadd : ∀ a b, e (plus a b) = e a + e b) (p q : List α) (x : ℝ) :
    dataListEval e x (addCoeffs plus p q) = dataListEval e x p + dataListEval e x q := by
  induction p generalizing q with
  | nil => simp [addCoeffs, dataListEval]
  | cons a p ih =>
    cases q with
    | nil => simp [addCoeffs, dataListEval]
    | cons b q =>
      simp only [addCoeffs, dataListEval, hadd, ih]
      ring

private theorem eval_map_mul {α : Type} (e : α → ℝ) (times : α → α → α)
    (hmul : ∀ a b, e (times a b) = e a * e b) (a : α) (p : List α) (x : ℝ) :
    dataListEval e x (p.map (times a)) = e a * dataListEval e x p := by
  induction p with
  | nil => simp [dataListEval]
  | cons b p ih =>
    simp only [List.map_cons, dataListEval, hmul, ih]
    ring

private theorem eval_mulCoeffs {α : Type} (e : α → ℝ) (z : α) (plus times : α → α → α)
    (hz : e z = 0) (hadd : ∀ a b, e (plus a b) = e a + e b)
    (hmul : ∀ a b, e (times a b) = e a * e b) (p q : List α) (x : ℝ) :
    dataListEval e x (mulCoeffs z plus times p q) = dataListEval e x p * dataListEval e x q := by
  induction p generalizing q with
  | nil => simp [mulCoeffs, dataListEval]
  | cons a p ih =>
    cases q with
    | nil => simp [mulCoeffs, dataListEval]
    | cons b q =>
      rw [mulCoeffs, eval_addCoeffs e plus hadd, eval_map_mul e times hmul]
      simp only [dataListEval, hz, ih]
      ring

def rPolyAdd : RPoly → RPoly → RPoly := addCoeffs (· + ·)
def rPolyMul : RPoly → RPoly → RPoly := mulCoeffs 0 (· + ·) (· * ·)

private theorem evalRPoly_add (p q : RPoly) (x : ℝ) :
    evalRPoly (rPolyAdd p q) x = evalRPoly p x + evalRPoly q x :=
  eval_addCoeffs (fun a : ℤ => (a : ℝ)) (· + ·) (fun a b => Int.cast_add a b) p q x

private theorem evalRPoly_mul (p q : RPoly) (x : ℝ) :
    evalRPoly (rPolyMul p q) x = evalRPoly p x * evalRPoly q x :=
  eval_mulCoeffs (fun a : ℤ => (a : ℝ)) 0 (· + ·) (· * ·) (by simp)
    (fun a b => Int.cast_add a b) (fun a b => Int.cast_mul a b) p q x

def bPolyAdd : BPoly → BPoly → BPoly := addCoeffs rPolyAdd
def bPolyMul : BPoly → BPoly → BPoly := mulCoeffs [] rPolyAdd rPolyMul
def bPolyNeg (p : BPoly) : BPoly := bPolyMul [[-1]] p
def bPolySub (p q : BPoly) : BPoly := bPolyAdd p (bPolyNeg q)

def bPolyPow (p : BPoly) : ℕ → BPoly
  | 0 => [[1]]
  | n + 1 => bPolyMul (bPolyPow p n) p

theorem evalBPoly_add (p q : BPoly) (y x : ℝ) :
    evalBPoly (bPolyAdd p q) y x = evalBPoly p y x + evalBPoly q y x :=
  eval_addCoeffs (fun a => evalRPoly a x) rPolyAdd (fun a b => evalRPoly_add a b x) p q y

theorem evalBPoly_mul (p q : BPoly) (y x : ℝ) :
    evalBPoly (bPolyMul p q) y x = evalBPoly p y x * evalBPoly q y x :=
  eval_mulCoeffs (fun a => evalRPoly a x) [] rPolyAdd rPolyMul rfl
    (fun a b => evalRPoly_add a b x) (fun a b => evalRPoly_mul a b x) p q y

theorem evalBPoly_neg (p : BPoly) (y x : ℝ) : evalBPoly (bPolyNeg p) y x = -evalBPoly p y x := by
  rw [bPolyNeg, evalBPoly_mul]
  have h : evalBPoly [[-1]] y x = -1 := by simp [evalBPoly, evalRPoly, dataListEval]
  rw [h, neg_one_mul]

theorem evalBPoly_sub (p q : BPoly) (y x : ℝ) :
    evalBPoly (bPolySub p q) y x = evalBPoly p y x - evalBPoly q y x := by
  rw [bPolySub, evalBPoly_add, evalBPoly_neg, sub_eq_add_neg]

theorem evalBPoly_pow (p : BPoly) (n : ℕ) (y x : ℝ) :
    evalBPoly (bPolyPow p n) y x = evalBPoly p y x ^ n := by
  induction n with
  | zero => simp [bPolyPow, evalBPoly, evalRPoly, dataListEval]
  | succ n ih => rw [bPolyPow, evalBPoly_mul, ih, pow_succ]

private theorem eval_of_all_zero {α : Type} (e : α → ℝ) (test : α → Bool)
    (hs : ∀ a, test a = true → e a = 0) (p : List α) (x : ℝ)
    (h : p.all test = true) : dataListEval e x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hp : test a = true ∧ p.all test = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using h
    rw [dataListEval, hs a hp.1, ih hp.2, mul_zero, add_zero]

/-- Check the exact coefficient difference, including all unpaired rows and
entries. This accepts different amounts of zero padding on the two sides. -/
def bPolyEq (p q : BPoly) : Bool :=
  (bPolySub p q).all fun row => row.all fun a => decide (a = 0)

example : bPolyEq [[1, 0], [], [0, 0]] [[1]] = true := by decide +kernel
example : bPolyEq [[1]] [[1], [0, 0, 1]] = false := by decide +kernel

theorem bPolyEq_sound {p q : BPoly} (h : bPolyEq p q = true) (y x : ℝ) :
    evalBPoly p y x = evalBPoly q y x := by
  unfold bPolyEq at h
  have hz : ∀ a : ℤ, decide (a = 0) = true → (a : ℝ) = 0 := by
    intro a ha
    have he : a = 0 := by simpa only [decide_eq_true_eq] using ha
    simp [he]
  have hr : ∀ row : RPoly, (row.all fun a => decide (a = 0)) = true → evalRPoly row x = 0 := by
    intro row hrow
    exact eval_of_all_zero (fun a : ℤ => (a : ℝ)) (fun a => decide (a = 0)) hz row x hrow
  have hv : evalBPoly (bPolySub p q) y x = 0 :=
    eval_of_all_zero (fun row => evalRPoly row x) (fun row => row.all fun a => decide (a = 0))
      hr (bPolySub p q) y h
  rw [evalBPoly_sub] at hv
  exact sub_eq_zero.mp hv

end DiskCovering.N22.Lower.Candidate.BivariatePolynomial
