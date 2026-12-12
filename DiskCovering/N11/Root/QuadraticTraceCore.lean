module

public import DiskCovering.N11.Lower.Exact.QuadraticTraceCore
meta import DiskCovering.N11.Lower.Exact.QuadraticTraceCore
public import DiskCovering.N11.Root.QuadraticScale
meta import DiskCovering.N11.Root.QuadraticScale
public import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.Interval
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Root.BoundedPolynomialCircuit
meta import DiskCovering.Exact.Root.BoundedPolynomialCircuit
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Lean-side checker and semantic interface for the canonical 104-row N11
quadratic-norm trace.  The executable checker uses nested coefficient lists;
the proof-only evaluator maps those data to `MvPolynomial (Fin 3) ℤ`.
-/

namespace DiskCovering.N11.Root.RootQuadraticTrace11
open Geometry.Basic (dot length)

open Lower.Exact.QuadraticTraceCore
open Exact.Root.BoundedPolynomialCircuit
open DiskCovering.N11.Root.RootQuadraticScale11
open Exact.Interval

structure Term where
  xExp : ℕ
  bExp : ℕ
  rExp : ℕ
  coeff : ℤ
  deriving DecidableEq, Repr

abbrev Poly := List Term

structure Triple where
  A : Poly
  C : Poly
  D : Poly
  deriving DecidableEq, Repr

inductive Op where
  | atom
  | neg
  | add
  | mul
  | inverse
  deriving DecidableEq, Repr

structure Row where
  op : Op
  inputs : List ℕ
  value : Triple
  factor : Poly
  atomValue : Option Triple
  deriving DecidableEq, Repr

abbrev MPoly := MvPolynomial (Fin 3) ℤ

/-! The executable polynomial representation is a nested coefficient tensor:
the outer list indexes x, the middle list indexes b, and the inner list
indexes r.  Coefficients are little-endian.  The checker performs only list
and integer arithmetic; the evaluator below is proof-only. -/

abbrev RPoly := List ℤ
abbrev BPoly := List RPoly
abbrev CPoly := List BPoly

def dataListAdd {α : Type*} (addCoeff : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addCoeff a b :: dataListAdd addCoeff p q

def dataListScale {α : Type*} (mulCoeff : α → α → α) (a : α) : List α → List α
  | [] => []
  | b :: p => mulCoeff a b :: dataListScale mulCoeff a p

def dataListMul {α : Type*} (addCoeff mulCoeff : α → α → α) (zero : α) :
    List α → List α → List α
  | [], _ => []
  | a :: p, q =>
      dataListAdd addCoeff (dataListScale mulCoeff a q)
        (zero :: dataListMul addCoeff mulCoeff zero p q)

def dataListMonomial {α : Type*} (zero : α) : ℕ → α → List α
  | 0, a => [a]
  | n + 1, a => zero :: dataListMonomial zero n a

def rPolyAdd : RPoly → RPoly → RPoly := Exact.Root.BoundedPolynomialCircuit.Coefficients.add
def rPolyMul : RPoly → RPoly → RPoly := Exact.Root.BoundedPolynomialCircuit.Coefficients.mul
def rPolyNeg (p : RPoly) : RPoly := Exact.Root.BoundedPolynomialCircuit.Coefficients.scale (-1) p

def bPolyAdd : BPoly → BPoly → BPoly := dataListAdd rPolyAdd
def bPolyMul : BPoly → BPoly → BPoly := dataListMul rPolyAdd rPolyMul []
def bPolyNeg (p : BPoly) : BPoly := p.map rPolyNeg

def cPolyAdd : CPoly → CPoly → CPoly := dataListAdd bPolyAdd
def cPolyMul : CPoly → CPoly → CPoly := dataListMul bPolyAdd bPolyMul []
def cPolyNeg (p : CPoly) : CPoly := p.map bPolyNeg
def cPolySub (p q : CPoly) : CPoly := cPolyAdd p (cPolyNeg q)

def dataListEq {α : Type*} (eqCoeff : α → α → Bool) (isZero : α → Bool) :
    List α → List α → Bool
  | [], q => q.all isZero
  | a :: ps, [] => isZero a && dataListEq eqCoeff isZero ps []
  | a :: ps, b :: qs => eqCoeff a b && dataListEq eqCoeff isZero ps qs

def rPolyEq (p q : RPoly) : Bool :=
  dataListEq (fun a b : ℤ => decide (a = b)) (fun a : ℤ => decide (a = 0)) p q

def bPolyEq (p q : BPoly) : Bool :=
  dataListEq rPolyEq (fun a => rPolyEq a []) p q

def cPolyEq (p q : CPoly) : Bool :=
  dataListEq bPolyEq (fun a => bPolyEq a []) p q

noncomputable def termMvPoly (t : Term) : MPoly :=
  MvPolynomial.C t.coeff * MvPolynomial.X 0 ^ t.xExp *
    MvPolynomial.X 1 ^ t.bExp * MvPolynomial.X 2 ^ t.rExp

noncomputable def polyMvPoly (p : Poly) : MPoly :=
  p.foldr (fun t acc => termMvPoly t + acc) 0

noncomputable def tripleMvPoly (t : Triple) : Lower.Exact.QuadraticTraceCore.Triple MPoly :=
  ⟨polyMvPoly t.A, polyMvPoly t.C, polyMvPoly t.D⟩

def termCPoly (t : Term) : CPoly :=
  dataListMonomial ([] : BPoly) t.xExp
    (dataListMonomial ([] : RPoly) t.bExp
      (dataListMonomial (0 : ℤ) t.rExp t.coeff))

def polyCPoly (p : Poly) : CPoly :=
  p.foldr (fun t acc => cPolyAdd (termCPoly t) acc) []

def tripleCPoly (t : Triple) : Lower.Exact.QuadraticTraceCore.Triple CPoly :=
  ⟨polyCPoly t.A, polyCPoly t.C, polyCPoly t.D⟩

def dataListEval {α K : Type*} [Ring K] (evalCoeff : α → K) :
    List α → K → K
  | [], _ => 0
  | a :: p, x => evalCoeff a + x * dataListEval evalCoeff p x

theorem dataListEval_add {α K : Type*} [CommRing K]
    (addCoeff : α → α → α) (evalCoeff : α → K)
    (hadd : ∀ a b, evalCoeff (addCoeff a b) = evalCoeff a + evalCoeff b)
    (p q : List α) (x : K) :
    dataListEval evalCoeff (dataListAdd addCoeff p q) x =
      dataListEval evalCoeff p x + dataListEval evalCoeff q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [dataListAdd, dataListEval]
  | cons a p ih =>
      cases q with
      | nil => simp [dataListAdd, dataListEval]
      | cons b q =>
          change evalCoeff (addCoeff a b) + x *
              dataListEval evalCoeff (dataListAdd addCoeff p q) x =
            (evalCoeff a + x * dataListEval evalCoeff p x) +
              (evalCoeff b + x * dataListEval evalCoeff q x)
          rw [hadd a b, ih q]
          ring

theorem dataListEval_scale {α K : Type*} [CommRing K]
    (mulCoeff : α → α → α) (evalCoeff : α → K)
    (hmul : ∀ a b, evalCoeff (mulCoeff a b) = evalCoeff a * evalCoeff b)
    (a : α) (p : List α) (x : K) :
    dataListEval evalCoeff (dataListScale mulCoeff a p) x =
      evalCoeff a * dataListEval evalCoeff p x := by
  induction p with
  | nil => simp [dataListScale, dataListEval]
  | cons b p ih =>
      change evalCoeff (mulCoeff a b) + x *
          dataListEval evalCoeff (dataListScale mulCoeff a p) x =
        evalCoeff a * (evalCoeff b + x * dataListEval evalCoeff p x)
      rw [hmul a b, ih]
      ring

theorem dataListEval_mul {α K : Type*} [CommRing K]
    (addCoeff mulCoeff : α → α → α) (zero : α) (evalCoeff : α → K)
    (hadd : ∀ a b, evalCoeff (addCoeff a b) = evalCoeff a + evalCoeff b)
    (hmul : ∀ a b, evalCoeff (mulCoeff a b) = evalCoeff a * evalCoeff b)
    (hzero : evalCoeff zero = 0) (p q : List α) (x : K) :
    dataListEval evalCoeff (dataListMul addCoeff mulCoeff zero p q) x =
      dataListEval evalCoeff p x * dataListEval evalCoeff q x := by
  induction p generalizing q with
  | nil => simp [dataListMul, dataListEval]
  | cons a p ih =>
      change dataListEval evalCoeff
          (dataListAdd addCoeff (dataListScale mulCoeff a q)
            (zero :: dataListMul addCoeff mulCoeff zero p q)) x =
        (evalCoeff a + x * dataListEval evalCoeff p x) *
          dataListEval evalCoeff q x
      rw [dataListEval_add addCoeff evalCoeff hadd]
      rw [dataListEval_scale mulCoeff evalCoeff hmul]
      simp only [dataListEval, hzero, ih q]
      ring

theorem dataListEval_neg {α K : Type*} [CommRing K]
    (negCoeff : α → α) (evalCoeff : α → K)
    (hneg : ∀ a, evalCoeff (negCoeff a) = -evalCoeff a)
    (p : List α) (x : K) :
    dataListEval evalCoeff (p.map negCoeff) x =
      -dataListEval evalCoeff p x := by
  induction p with
  | nil => simp [dataListEval]
  | cons a p ih =>
      change evalCoeff (negCoeff a) + x *
          dataListEval evalCoeff (p.map negCoeff) x =
        -(evalCoeff a + x * dataListEval evalCoeff p x)
      rw [hneg a, ih]
      ring

theorem dataListEval_monomial {α K : Type*} [CommRing K]
    (evalCoeff : α → K) (zero : α) (a : α) (n : ℕ) (x : K)
    (hzero : evalCoeff zero = 0) :
    dataListEval evalCoeff (dataListMonomial zero n a) x =
      evalCoeff a * x^n := by
  induction n with
  | zero => simp [dataListMonomial, dataListEval]
  | succ n ih =>
      simp only [dataListMonomial, dataListEval, hzero, ih, pow_succ]
      ring

theorem dataListEq_nil_left_sound {α K : Type*} [CommRing K]
    (eqCoeff : α → α → Bool) (isZero : α → Bool) (evalCoeff : α → K)
    (hzero : ∀ a, isZero a = true → evalCoeff a = 0)
    (q : List α) (h : dataListEq eqCoeff isZero [] q = true) (x : K) :
    dataListEval evalCoeff q x = 0 := by
  induction q with
  | nil => rfl
  | cons a q ih =>
      have hp : isZero a = true ∧ dataListEq eqCoeff isZero [] q = true := by
        simpa only [dataListEq, List.all_cons,
          Bool.and_eq_true_eq_eq_true_and_eq_true] using h
      have ha := hzero a hp.1
      have hq := ih hp.2
      simp [dataListEval,ha,hq]

theorem dataListEq_nil_right_sound {α K : Type*} [CommRing K]
    (eqCoeff : α → α → Bool) (isZero : α → Bool) (evalCoeff : α → K)
    (hzero : ∀ a, isZero a = true → evalCoeff a = 0)
    (p : List α) (h : dataListEq eqCoeff isZero p [] = true) (x : K) :
    dataListEval evalCoeff p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      have hp : isZero a = true ∧ dataListEq eqCoeff isZero p [] = true := by
        simpa only [dataListEq,Bool.and_eq_true_eq_eq_true_and_eq_true] using h
      have ha := hzero a hp.1
      have htail := ih hp.2
      simp [dataListEval,ha,htail]

theorem dataListEq_sound {α K : Type*} [CommRing K]
    (eqCoeff : α → α → Bool) (isZero : α → Bool) (evalCoeff : α → K)
    (heq : ∀ a b, eqCoeff a b = true → evalCoeff a = evalCoeff b)
    (hzero : ∀ a, isZero a = true → evalCoeff a = 0)
    (p q : List α) (h : dataListEq eqCoeff isZero p q = true) (x : K) :
    dataListEval evalCoeff p x = dataListEval evalCoeff q x := by
  induction p generalizing q with
  | nil =>
      cases q with
      | nil => rfl
      | cons b q =>
          have hz := dataListEq_nil_left_sound eqCoeff isZero evalCoeff hzero
            (b :: q) h x
          simpa [dataListEval] using hz.symm
  | cons a p ih =>
      cases q with
      | nil =>
          exact dataListEq_nil_right_sound eqCoeff isZero evalCoeff hzero
            (a :: p) h x
      | cons b q =>
          have hp : eqCoeff a b = true ∧ dataListEq eqCoeff isZero p q = true := by
            simpa only [dataListEq,Bool.and_eq_true_eq_eq_true_and_eq_true] using h
          have hab := heq a b hp.1
          have htail := ih q hp.2
          simp [dataListEval,hab,htail]

def evalRPoly {K : Type*} [CommRing K] (p : RPoly) (r : K) : K :=
  dataListEval (fun z : ℤ => (z : K)) p r

theorem evalRPoly_eq_coefficients {K : Type*} [CommRing K]
    (p : RPoly) (r : K) : evalRPoly p r = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      change (a : K) + r * dataListEval (fun z : ℤ => (z : K)) p r =
        (a : K) + r * Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r
      have ih' : dataListEval (fun z : ℤ => (z : K)) p r =
          Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r := by
        simpa only [evalRPoly] using ih
      rw [ih']

def evalBPoly {K : Type*} [CommRing K] (p : BPoly) (b r : K) : K :=
  dataListEval (fun q : RPoly => evalRPoly q r) p b

def evalCPoly {K : Type*} [CommRing K] (p : CPoly) (x b r : K) : K :=
  dataListEval (fun q : BPoly => evalBPoly q b r) p x

theorem rPolyEq_sound {K : Type*} [CommRing K] {p q : RPoly}
    (h : rPolyEq p q = true) (r : K) : evalRPoly p r = evalRPoly q r := by
  have heval := dataListEq_sound
    (fun a b : ℤ => decide (a = b)) (fun a : ℤ => decide (a = 0))
    (fun a : ℤ => (a : K))
    (fun a b hab => congrArg (fun z : ℤ => (z : K)) (of_decide_eq_true hab))
    (fun a hz => by
      have ha : a = 0 := of_decide_eq_true hz
      subst a
      simp)
    p q h r
  exact heval

theorem bPolyEq_sound {K : Type*} [CommRing K] {p q : BPoly}
    (h : bPolyEq p q = true) (b r : K) : evalBPoly p b r = evalBPoly q b r := by
  have heval := dataListEq_sound rPolyEq (fun a => rPolyEq a [])
    (fun a => evalRPoly a r)
    (fun a c hac => rPolyEq_sound hac r)
    (fun a hz => by
      have hzero := rPolyEq_sound (p := a) (q := []) hz r
      simpa [evalRPoly,dataListEval] using hzero)
    p q h b
  exact heval

theorem cPolyEq_sound {K : Type*} [CommRing K] {p q : CPoly}
    (h : cPolyEq p q = true) (x b r : K) :
    evalCPoly p x b r = evalCPoly q x b r := by
  have heval := dataListEq_sound bPolyEq (fun a => bPolyEq a [])
    (fun a => evalBPoly a b r)
    (fun a c hac => bPolyEq_sound hac b r)
    (fun a hz => by
      have hzero := bPolyEq_sound (p := a) (q := []) hz b r
      simpa [evalBPoly,dataListEval] using hzero)
    p q h x
  exact heval

theorem evalRPoly_add {K : Type*} [CommRing K] (p q : RPoly) (r : K) :
    evalRPoly (rPolyAdd p q) r = evalRPoly p r + evalRPoly q r := by
  calc
    evalRPoly (rPolyAdd p q) r = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate (rPolyAdd p q) r :=
      evalRPoly_eq_coefficients _ _
    _ = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r + Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate q r := by
      simpa [rPolyAdd] using Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_add p q r
    _ = evalRPoly p r + evalRPoly q r := by
      rw [← evalRPoly_eq_coefficients p r, ← evalRPoly_eq_coefficients q r]

theorem evalRPoly_mul {K : Type*} [CommRing K] (p q : RPoly) (r : K) :
    evalRPoly (rPolyMul p q) r = evalRPoly p r * evalRPoly q r := by
  calc
    evalRPoly (rPolyMul p q) r = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate (rPolyMul p q) r :=
      evalRPoly_eq_coefficients _ _
    _ = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r * Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate q r := by
      simpa [rPolyMul] using Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_mul p q r
    _ = evalRPoly p r * evalRPoly q r := by
      rw [← evalRPoly_eq_coefficients p r, ← evalRPoly_eq_coefficients q r]

theorem evalRPoly_neg {K : Type*} [CommRing K] (p : RPoly) (r : K) :
    evalRPoly (rPolyNeg p) r = -evalRPoly p r := by
  calc
    evalRPoly (rPolyNeg p) r = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate (rPolyNeg p) r :=
      evalRPoly_eq_coefficients _ _
    _ = -Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r := by
      simpa [rPolyNeg] using Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_scale (-1) p r
    _ = -evalRPoly p r := by rw [← evalRPoly_eq_coefficients p r]

theorem evalBPoly_add {K : Type*} [CommRing K] (p q : BPoly) (b r : K) :
    evalBPoly (bPolyAdd p q) b r = evalBPoly p b r + evalBPoly q b r := by
  exact dataListEval_add rPolyAdd (fun q => evalRPoly q r)
    (fun a c => evalRPoly_add a c r) p q b

theorem evalBPoly_mul {K : Type*} [CommRing K] (p q : BPoly) (b r : K) :
    evalBPoly (bPolyMul p q) b r = evalBPoly p b r * evalBPoly q b r := by
  exact dataListEval_mul rPolyAdd rPolyMul [] (fun q => evalRPoly q r)
    (fun a c => evalRPoly_add a c r) (fun a c => evalRPoly_mul a c r)
    (by simp [evalRPoly,dataListEval]) p q b

theorem evalBPoly_neg {K : Type*} [CommRing K] (p : BPoly) (b r : K) :
    evalBPoly (bPolyNeg p) b r = -evalBPoly p b r := by
  exact dataListEval_neg rPolyNeg (fun q => evalRPoly q r)
    (fun q => evalRPoly_neg q r) p b

theorem evalCPoly_add {K : Type*} [CommRing K] (p q : CPoly) (x b r : K) :
    evalCPoly (cPolyAdd p q) x b r = evalCPoly p x b r + evalCPoly q x b r := by
  exact dataListEval_add bPolyAdd (fun q => evalBPoly q b r)
    (fun a c => evalBPoly_add a c b r) p q x

theorem evalCPoly_mul {K : Type*} [CommRing K] (p q : CPoly) (x b r : K) :
    evalCPoly (cPolyMul p q) x b r = evalCPoly p x b r * evalCPoly q x b r := by
  exact dataListEval_mul bPolyAdd bPolyMul [] (fun q => evalBPoly q b r)
    (fun a c => evalBPoly_add a c b r) (fun a c => evalBPoly_mul a c b r)
    (by simp [evalBPoly,dataListEval]) p q x

theorem evalCPoly_neg {K : Type*} [CommRing K] (p : CPoly) (x b r : K) :
    evalCPoly (cPolyNeg p) x b r = -evalCPoly p x b r := by
  exact dataListEval_neg bPolyNeg (fun q => evalBPoly q b r)
    (fun q => evalBPoly_neg q b r) p x

noncomputable def cPolyToMv (p : CPoly) : MPoly :=
  evalCPoly p (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

noncomputable def cTripleToMv
    (t : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    Lower.Exact.QuadraticTraceCore.Triple MPoly :=
  ⟨cPolyToMv t.A, cPolyToMv t.C, cPolyToMv t.D⟩

def cOne : CPoly := termCPoly ⟨0,0,0,1⟩
def cFour : CPoly := termCPoly ⟨0,0,0,4⟩

theorem termCPoly_toMv (t : Term) : cPolyToMv (termCPoly t) = termMvPoly t := by
  unfold cPolyToMv evalCPoly termCPoly evalBPoly evalRPoly
  rw [dataListEval_monomial
    (fun q : BPoly => dataListEval (fun p : RPoly =>
      dataListEval (fun z : ℤ => (z : MPoly)) p (MvPolynomial.X 2)) q
        (MvPolynomial.X 1)) ([] : BPoly)
    (dataListMonomial ([] : RPoly) t.bExp
      (dataListMonomial (0 : ℤ) t.rExp t.coeff)) t.xExp
    (MvPolynomial.X 0) (by simp [dataListEval])]
  rw [dataListEval_monomial
    (fun p : RPoly => dataListEval (fun z : ℤ => (z : MPoly)) p
      (MvPolynomial.X 2)) ([] : RPoly)
    (dataListMonomial (0 : ℤ) t.rExp t.coeff) t.bExp
    (MvPolynomial.X 1) (by simp [dataListEval])]
  rw [dataListEval_monomial (fun z : ℤ => (z : MPoly)) (0 : ℤ)
    t.coeff t.rExp (MvPolynomial.X 2) (by simp)]
  simp [termMvPoly]; ring

@[simp] theorem cPolyToMv_add (p q : CPoly) :
    cPolyToMv (cPolyAdd p q) = cPolyToMv p + cPolyToMv q :=
  evalCPoly_add p q (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

@[simp] theorem cPolyToMv_mul (p q : CPoly) :
    cPolyToMv (cPolyMul p q) = cPolyToMv p * cPolyToMv q :=
  evalCPoly_mul p q (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

@[simp] theorem cPolyToMv_neg (p : CPoly) :
    cPolyToMv (cPolyNeg p) = -cPolyToMv p :=
  evalCPoly_neg p (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

@[simp] theorem cPolyToMv_sub (p q : CPoly) :
    cPolyToMv (cPolySub p q) = cPolyToMv p - cPolyToMv q := by
  rw [cPolySub, cPolyToMv_add, cPolyToMv_neg, sub_eq_add_neg]

@[simp] theorem cPolyToMv_one : cPolyToMv cOne = 1 := by
  simp [cOne,termCPoly_toMv,termMvPoly]

@[simp] theorem cPolyToMv_four : cPolyToMv cFour = 4 := by
  simp [cFour,termCPoly_toMv,termMvPoly]

theorem polyCPoly_toMv (p : Poly) : cPolyToMv (polyCPoly p) = polyMvPoly p := by
  induction p with
  | nil => simp [polyCPoly, polyMvPoly, cPolyToMv, evalCPoly, dataListEval]
  | cons t ps ih =>
      change cPolyToMv (cPolyAdd (termCPoly t) (polyCPoly ps)) =
        termMvPoly t + polyMvPoly ps
      rw [cPolyToMv_add, termCPoly_toMv, ih]

theorem cPolyEq_toMv {p q : CPoly} (h : cPolyEq p q = true) :
    cPolyToMv p = cPolyToMv q := by
  simpa [cPolyToMv] using
    cPolyEq_sound h (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

def polyEq (p q : Poly) : Bool := cPolyEq (polyCPoly p) (polyCPoly q)

theorem polyEq_sound {p q : Poly} (h : polyEq p q = true) :
    polyMvPoly p = polyMvPoly q := by
  have hm := cPolyEq_toMv h
  simpa only [polyCPoly_toMv] using hm

def tripleEq (p q : Triple) : Bool :=
  polyEq p.A q.A && polyEq p.C q.C && polyEq p.D q.D

theorem tripleEq_sound {p q : Triple} (h : tripleEq p q = true) :
    tripleMvPoly p = tripleMvPoly q := by
  cases p with
  | mk pA pC pD =>
    cases q with
    | mk qA qC qD =>
      have hp : polyEq pA qA = true ∧ polyEq pC qC = true ∧ polyEq pD qD = true := by
        simpa only [tripleEq, Bool.and_eq_true_eq_eq_true_and_eq_true,
          and_assoc] using h
      have hA := polyEq_sound hp.1
      have hC := polyEq_sound hp.2.1
      have hD := polyEq_sound hp.2.2
      simp only [tripleMvPoly]
      rw [hA, hC, hD]

noncomputable def rawNeg (t : Lower.Exact.QuadraticTraceCore.Triple MPoly) :=
  Lower.Exact.QuadraticTraceCore.negTriple t

noncomputable def rawAdd (t u : Lower.Exact.QuadraticTraceCore.Triple MPoly) :=
  Lower.Exact.QuadraticTraceCore.addTriple t u

noncomputable def rawMul (W : MPoly) (t u : Lower.Exact.QuadraticTraceCore.Triple MPoly) :=
  Lower.Exact.QuadraticTraceCore.mulTriple W t u

noncomputable def rawInverse (W : MPoly) (t : Lower.Exact.QuadraticTraceCore.Triple MPoly) :=
  Lower.Exact.QuadraticTraceCore.inverseTriple W t

def opOfRow (r : Row) : Op := r.op

def getInput (prior : List Row) (i : ℕ) : Option Row := prior[i]?

noncomputable def multiplyFactor (factor : Poly) (t : Triple) :
    Lower.Exact.QuadraticTraceCore.Triple MPoly :=
  let g := polyMvPoly factor
  ⟨g * polyMvPoly t.A, g * polyMvPoly t.C, g * polyMvPoly t.D⟩

def rawNegC (t : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    Lower.Exact.QuadraticTraceCore.Triple CPoly :=
  ⟨cPolyNeg t.A,cPolyNeg t.C,t.D⟩

def rawAddC (t u : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    Lower.Exact.QuadraticTraceCore.Triple CPoly :=
  ⟨cPolyAdd (cPolyMul t.A u.D) (cPolyMul u.A t.D),
    cPolyAdd (cPolyMul t.C u.D) (cPolyMul u.C t.D),
    cPolyMul t.D u.D⟩

def rawMulC (W : CPoly) (t u : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    Lower.Exact.QuadraticTraceCore.Triple CPoly :=
  ⟨cPolyAdd (cPolyMul t.A u.A) (cPolyMul W (cPolyMul t.C u.C)),
    cPolyAdd (cPolyMul t.A u.C) (cPolyMul t.C u.A),
    cPolyMul t.D u.D⟩

def rawInverseC (W : CPoly) (t : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    Lower.Exact.QuadraticTraceCore.Triple CPoly :=
  ⟨cPolyMul t.A t.D,cPolyNeg (cPolyMul t.C t.D),
    cPolySub (cPolyMul t.A t.A) (cPolyMul W (cPolyMul t.C t.C))⟩

def multiplyFactorC (factor : Poly) (t : Triple) :
    Lower.Exact.QuadraticTraceCore.Triple CPoly :=
  let g := polyCPoly factor
  ⟨cPolyMul g (polyCPoly t.A), cPolyMul g (polyCPoly t.C),
    cPolyMul g (polyCPoly t.D)⟩

def rawOfRowC (W : Poly) (prior : List Row) (r : Row) : Option
    (Lower.Exact.QuadraticTraceCore.Triple CPoly) := do
  let W := polyCPoly W
  match r.op, r.inputs with
  | .atom, [] =>
      let t ← r.atomValue
      pure (tripleCPoly t)
  | .neg, [i] =>
      let t ← getInput prior i
      pure (rawNegC (tripleCPoly t.value))
  | .add, [i,j] => do
      let t ← getInput prior i
      let u ← getInput prior j
      pure (rawAddC (tripleCPoly t.value) (tripleCPoly u.value))
  | .mul, [i,j] => do
      let t ← getInput prior i
      let u ← getInput prior j
      pure (rawMulC W (tripleCPoly t.value) (tripleCPoly u.value))
  | .inverse, [i] => do
      let t ← getInput prior i
      pure (rawInverseC W (tripleCPoly t.value))
  | _, _ => none

noncomputable def rawOfRow (W : Poly) (prior : List Row) (r : Row) : Option
    (Lower.Exact.QuadraticTraceCore.Triple MPoly) :=
  (rawOfRowC W prior r).map cTripleToMv

def cTripleEq (p q : Lower.Exact.QuadraticTraceCore.Triple CPoly) : Bool :=
  cPolyEq p.A q.A && cPolyEq p.C q.C && cPolyEq p.D q.D

theorem cTripleEq_toMv {p q : Lower.Exact.QuadraticTraceCore.Triple CPoly}
    (h : cTripleEq p q = true) : cTripleToMv p = cTripleToMv q := by
  cases p with
  | mk pA pC pD =>
    cases q with
    | mk qA qC qD =>
      have hp : cPolyEq pA qA = true ∧ cPolyEq pC qC = true ∧ cPolyEq pD qD = true := by
        simpa only [cTripleEq, Bool.and_eq_true_eq_eq_true_and_eq_true,
          and_assoc] using h
      simp only [cTripleToMv]
      have hA' := cPolyEq_toMv hp.1
      have hC' := cPolyEq_toMv hp.2.1
      have hD' := cPolyEq_toMv hp.2.2
      rw [hA', hC', hD']

theorem cPolyToMv_zero : cPolyToMv ([] : CPoly) = 0 := by
  simp [cPolyToMv,evalCPoly,dataListEval]

@[simp] theorem cTripleToMv_triple (t : Triple) :
    cTripleToMv (tripleCPoly t) = tripleMvPoly t := by
  cases t
  simp [cTripleToMv,tripleCPoly,tripleMvPoly,polyCPoly_toMv]

@[simp] theorem cTripleToMv_neg (t : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    cTripleToMv (rawNegC t) = rawNeg (cTripleToMv t) := by
  cases t
  simp [cTripleToMv, rawNegC, rawNeg,Lower.Exact.QuadraticTraceCore.negTriple]

@[simp] theorem cTripleToMv_add (t u : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    cTripleToMv (rawAddC t u) = rawAdd (cTripleToMv t) (cTripleToMv u) := by
  cases t; cases u
  simp [cTripleToMv, rawAddC, rawAdd,
    Lower.Exact.QuadraticTraceCore.addTriple]

@[simp] theorem cTripleToMv_mul (W : CPoly)
    (t u : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    cTripleToMv (rawMulC W t u) =
      rawMul (cPolyToMv W) (cTripleToMv t) (cTripleToMv u) := by
  cases t; cases u
  simp [cTripleToMv, rawMulC, rawMul,
    Lower.Exact.QuadraticTraceCore.mulTriple]; ring

@[simp] theorem cTripleToMv_inverse (W : CPoly)
    (t : Lower.Exact.QuadraticTraceCore.Triple CPoly) :
    cTripleToMv (rawInverseC W t) =
      rawInverse (cPolyToMv W) (cTripleToMv t) := by
  cases t
  simp [cTripleToMv, rawInverseC, rawInverse,
    Lower.Exact.QuadraticTraceCore.inverseTriple,
    cPolyToMv_sub]; ring

theorem cTripleToMv_multiplyFactor (factor : Poly) (t : Triple) :
    cTripleToMv (multiplyFactorC factor t) = multiplyFactor factor t := by
  cases t
  simp [cTripleToMv, multiplyFactorC, multiplyFactor, polyCPoly_toMv]

theorem rawOfRowC_toMv (W : Poly) (prior : List Row) (r : Row) :
    (rawOfRowC W prior r).map cTripleToMv = rawOfRow W prior r := rfl

def rowArithmeticCheck (W : Poly) (prior : List Row) (r : Row) : Bool :=
  match rawOfRowC W prior r with
  | none => false
  | some raw => cTripleEq raw (multiplyFactorC r.factor r.value)

def traceCheckAux (W : Poly) : List Row → List Row → Bool
  | [], _ => true
  | r :: rest, prior =>
      rowArithmeticCheck W prior r && traceCheckAux W rest (prior ++ [r])

def traceCheck (W : Poly) (rows : List Row) : Bool := traceCheckAux W rows []

/-! ### Compact recipe specification

The atom polynomials are the exact variables and normalized chart atoms used
by the accepted geometry.  The builder below is kept as code, rather than an
exported second copy of the 104 operation indices, so `recipeCheck` binds the
certificate to this recipe.
-/

inductive Atom where
  | one | two | radius | radiusSq | ySq | x | b | q0x | fOverY
  deriving DecidableEq, Repr

structure RecipeStep where
  op : Op
  inputs : List ℕ
  atom : Option Atom := none
  atomTriple : Option Triple := none
  deriving DecidableEq, Repr

abbrev RecipeM (α : Type) := StateM (Array RecipeStep) α

def emit (s : RecipeStep) : RecipeM ℕ := do
  let st ← get
  let i := st.size
  modify (·.push s)
  pure i

def atomPoly (i j k : ℕ) (c : ℤ) : Poly := [⟨i,j,k,c⟩]

def addPoly (p q : Poly) : Poly := p ++ q
def negPoly (p : Poly) : Poly := p.map fun t => { t with coeff := -t.coeff }
def subPoly (p q : Poly) : Poly := addPoly p (negPoly q)
def mulPoly (p q : Poly) : Poly := p.flatMap fun a => q.map fun b =>
  ⟨a.xExp+b.xExp, a.bExp+b.bExp, a.rExp+b.rExp, a.coeff*b.coeff⟩

def recipeAtomTriple (a : Atom) : Triple :=
  let one := atomPoly 0 0 0 1
  let x := atomPoly 1 0 0 1
  let b := atomPoly 0 1 0 1
  let r := atomPoly 0 0 1 1
  let r2 := atomPoly 0 0 2 1
  match a with
  | .one => ⟨one, [], one⟩
  | .two => ⟨atomPoly 0 0 0 2, [], one⟩
  | .radius => ⟨r, [], one⟩
  | .radiusSq => ⟨r2, [], one⟩
  | .ySq => ⟨subPoly one (atomPoly 2 0 0 1), [], one⟩
  | .x => ⟨x, [], one⟩
  | .b => ⟨b, [], one⟩
  | .q0x => ⟨subPoly (addPoly r2 (atomPoly 0 2 0 1)) one, [],
      [⟨0,1,0,2⟩]⟩
  | .fOverY => ⟨[], one, mulPoly [⟨0,1,0,2⟩] (subPoly one (atomPoly 2 0 0 1))⟩

def emitAtom (a : Atom) : RecipeM ℕ :=
  emit ⟨.atom, [], some a, some (recipeAtomTriple a)⟩

def emitNeg (i : ℕ) : RecipeM ℕ := emit ⟨.neg, [i], none, none⟩
def emitAdd (i j : ℕ) : RecipeM ℕ := emit ⟨.add, [i,j], none, none⟩
def emitMul (i j : ℕ) : RecipeM ℕ := emit ⟨.mul, [i,j], none, none⟩
def emitInv (i : ℕ) : RecipeM ℕ := emit ⟨.inverse, [i], none, none⟩

def emitSub (i j : ℕ) : RecipeM ℕ := do
  let nj ← emitNeg j
  emitAdd i nj

def emitDot (p q : ℕ × ℕ) (y : ℕ) : RecipeM ℕ := do
  let xx ← emitMul p.1 q.1
  let yy ← emitMul p.2 q.2
  let yyy ← emitMul y yy
  emitAdd xx yyy

def emitVecSub (p q : ℕ × ℕ) : RecipeM (ℕ × ℕ) := do
  let x ← emitSub p.1 q.1
  let y ← emitSub p.2 q.2
  pure (x,y)

def emitReflect (_r r2 one two y : ℕ) (p u : ℕ × ℕ) : RecipeM (ℕ × ℕ) := do
  let center ← emitVecSub p u
  let r2One ← emitAdd r2 one
  let dot ← emitDot p u y
  let twoDot ← emitMul two dot
  let den ← emitSub r2One twoDot
  let r2MinusOne ← emitSub r2 one
  let denInv ← emitInv den
  let k ← emitMul r2MinusOne denInv
  let mx ← emitMul k center.1
  let x ← emitSub mx u.1
  let my ← emitMul k center.2
  let yy ← emitSub my u.2
  pure (x,yy)

def buildRecipe : RecipeM ℕ := do
  let one ← emitAtom .one
  let two ← emitAtom .two
  let r ← emitAtom .radius
  let r2 ← emitAtom .radiusSq
  let y ← emitAtom .ySq
  let x ← emitAtom .x
  let bx ← emitAtom .q0x
  let fy ← emitAtom .fOverY
  let q0 : ℕ × ℕ := (bx,fy)
  let downNeg ← emitNeg one
  let down : ℕ × ℕ := (x,downNeg)
  let up : ℕ × ℕ := (x,one)
  let c3 ← emitVecSub q0 down
  let q1 ← emitReflect r r2 one two y q0 down
  let hd ← emitVecSub c3 q1
  let h := hd.1
  let dNeg ← emitNeg hd.2
  let uLast : ℕ × ℕ := (h,dNeg)
  let q2 ← emitReflect r r2 one two y q1 up
  let q3 ← emitReflect r r2 one two y q2 uLast
  let b ← emitAtom .b
  let twoX ← emitMul two x
  let a ← emitSub b twoX
  let twoH ← emitMul two h
  let c ← emitSub a twoH
  let left ← emitSub c one
  let rLeft ← emitMul r left
  let oneMinus ← emitSub one rLeft
  let twoOneMinus ← emitMul two oneMinus
  let part1 ← emitMul twoOneMinus q3.1
  let leftSq ← emitMul left left
  let leftSqR2 ← emitAdd leftSq r2
  let rest ← emitSub leftSqR2 two
  let part2 ← emitMul r rest
  emitAdd part1 part2

def expectedRecipe : Array RecipeStep := (buildRecipe.run #[]).2

def expectedFinalIndex : ℕ := (buildRecipe.run #[]).1

def rowRecipeMatches (r : Row) (s : RecipeStep) : Bool :=
  decide (r.op = s.op) && decide (r.inputs = s.inputs) &&
    match s.atom, r.atomValue with
    | none, none => true
    | some a, some b => tripleEq (recipeAtomTriple a) b
    | _, _ => false

def recipeCheckAux : List Row → List RecipeStep → Bool
  | [], [] => true
  | r::rs, s::ss => rowRecipeMatches r s && recipeCheckAux rs ss
  | _, _ => false

def recipeCheck (rows : List Row) : Bool := recipeCheckAux rows expectedRecipe.toList

def recipeStepWellFormed (s : RecipeStep) : Bool :=
  match s.op, s.inputs, s.atom with
  | .atom, [], some _ => true
  | .neg, [_], _ => true
  | .inverse, [_], _ => true
  | .add, [_,_], _ => true
  | .mul, [_,_], _ => true
  | _, _, _ => false

theorem expectedRecipe_wellFormed :
    expectedRecipe.toList.all recipeStepWellFormed = true := by
  native_decide


theorem recipeCheckAux_lengths {rows : List Row} {steps : List RecipeStep}
    (h : recipeCheckAux rows steps = true) : rows.length = steps.length := by
  induction rows generalizing steps with
  | nil => cases steps <;> simp [recipeCheckAux] at h ⊢
  | cons row rows ih =>
      cases steps with
      | nil => simp [recipeCheckAux] at h
      | cons step steps =>
          have ht : rowRecipeMatches row step = true ∧
              recipeCheckAux rows steps = true := by
            simpa only [recipeCheckAux,
              Bool.and_eq_true_eq_eq_true_and_eq_true] using h
          simp [ih ht.2]

theorem recipeStep_wellFormed_of_mem {s : RecipeStep}
    (h : s ∈ expectedRecipe.toList) : recipeStepWellFormed s = true := by
  have hall := expectedRecipe_wellFormed
  exact (List.all_eq_true.mp hall) s h

/-! ### Real polynomial interval enclosures

All input intervals are exact rationals obtained from `RootCertificate11`'s
existing root/shape check.  `evalBounds` uses only exact endpoint arithmetic;
the proof below is the soundness bridge to the polynomial evaluated at the
actual root.
-/

def termValue (t : Term) (x b r : ℝ) : ℝ :=
  (t.coeff : ℝ) * x^t.xExp * b^t.bExp * r^t.rExp

def evalReal (p : Poly) (x b r : ℝ) : ℝ :=
  p.foldr (fun t acc => termValue t x b r + acc) 0

def termBounds (t : Term) (x b r : Bounds) : Bounds :=
  let c : Bounds := ⟨(t.coeff : ℚ),(t.coeff : ℚ)⟩
  let xp := nonnegativePowBounds x t.xExp
  let bp := nonnegativePowBounds b t.bExp
  let rp := nonnegativePowBounds r t.rExp
  mulBounds (mulBounds (mulBounds c xp) bp) rp

def evalBounds (p : Poly) (x b r : Bounds) : Bounds :=
  p.foldr (fun t acc => addBounds (termBounds t x b r) acc) (pointBounds 0)

theorem termBounds_contains {t : Term} {x b r : Bounds} {xv bv rv : ℝ}
    (hx0 : 0 ≤ x.lo) (hb0 : 0 ≤ b.lo) (hr0 : 0 ≤ r.lo)
    (hx : Contains x xv) (hb : Contains b bv) (hr : Contains r rv) :
    Contains (termBounds t x b r) (termValue t xv bv rv) := by
  have hxp := nonnegativePowBounds_contains hx0 hx t.xExp
  have hbp := nonnegativePowBounds_contains hb0 hb t.bExp
  have hrp := nonnegativePowBounds_contains hr0 hr t.rExp
  have hc : Contains ⟨(t.coeff : ℚ),(t.coeff : ℚ)⟩ (t.coeff : ℝ) := constant _
  have h1 := mulBounds_contains hc hxp
  have h2 := mulBounds_contains h1 hbp
  have h3 := mulBounds_contains h2 hrp
  simpa [termBounds, termValue, mul_assoc, mul_left_comm, mul_comm] using h3

theorem evalBounds_contains {p : Poly} {x b r : Bounds} {xv bv rv : ℝ}
    (hx0 : 0 ≤ x.lo) (hb0 : 0 ≤ b.lo) (hr0 : 0 ≤ r.lo)
    (hx : Contains x xv) (hb : Contains b bv) (hr : Contains r rv) :
    Contains (evalBounds p x b r) (evalReal p xv bv rv) := by
  induction p with
  | nil => simp [evalBounds, evalReal, Contains, pointBounds]
  | cons t rest ih =>
      have ht := termBounds_contains (t := t) hx0 hb0 hr0 hx hb hr
      have hrst := ih
      simpa [evalBounds,evalReal,termValue,add_comm] using
        addBounds_contains ht hrst

theorem evalReal_eq_mvPoly {K : Type*} [CommRing K]
    (p : Poly) (x b r : K) :
    MvPolynomial.eval₂ (Int.castRingHom K)
      (fun i : Fin 3 => if i = 0 then x else if i = 1 then b else r)
      (polyMvPoly p) =
      p.foldr (fun t acc => (t.coeff : K)*x^t.xExp*b^t.bExp*r^t.rExp+acc) 0 := by
  induction p with
  | nil => simp [polyMvPoly]
  | cons t rest ih =>
      change MvPolynomial.eval₂ (Int.castRingHom K)
          (fun i : Fin 3 => if i = 0 then x else if i = 1 then b else r)
          (termMvPoly t + polyMvPoly rest) =
        (t.coeff : K) * x^t.xExp * b^t.bExp * r^t.rExp +
          rest.foldr (fun t acc =>
            (t.coeff : K)*x^t.xExp*b^t.bExp*r^t.rExp+acc) 0
      rw [MvPolynomial.eval₂_add, ih]
      simp only [termMvPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X_pow]
      simp

theorem polyMvPoly_eval {K : Type*} [CommRing K]
    (p q : MvPolynomial (Fin 3) ℤ) (x b r : K) (h : p = q) :
    MvPolynomial.eval₂ (Int.castRingHom K)
      (fun i : Fin 3 => if i = 0 then x else if i = 1 then b else r) p =
    MvPolynomial.eval₂ (Int.castRingHom K)
      (fun i : Fin 3 => if i = 0 then x else if i = 1 then b else r) q := by
  rw [h]

end DiskCovering.N11.Root.RootQuadraticTrace11
