module

public import DiskCovering.Exact.Root.BoundedPolynomialCircuit

@[expose] public section

/-! Exact bivariate coefficient lists and their evaluation in any
commutative ring. Zero padding does not affect the denoted polynomial. -/
namespace DiskCovering.N12.Lower.Exact.BivariatePolynomial

open DiskCovering.Exact.Root.BoundedPolynomialCircuit

abbrev RPoly := List ℤ
abbrev BPoly := List RPoly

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

def rPolyAdd : RPoly → RPoly → RPoly := DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.add
def rPolyMul : RPoly → RPoly → RPoly := DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.mul
def rPolyNeg (p : RPoly) : RPoly := DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.scale (-1) p

def bPolyAdd : BPoly → BPoly → BPoly := dataListAdd rPolyAdd
def bPolyMul : BPoly → BPoly → BPoly := dataListMul rPolyAdd rPolyMul []
def bPolyNeg (p : BPoly) : BPoly := p.map rPolyNeg

def dataListEq {α : Type*} (eqCoeff : α → α → Bool) (isZero : α → Bool) :
    List α → List α → Bool
  | [], q => q.all isZero
  | a :: ps, [] => isZero a && dataListEq eqCoeff isZero ps []
  | a :: ps, b :: qs => eqCoeff a b && dataListEq eqCoeff isZero ps qs

def rPolyEq (p q : RPoly) : Bool :=
  dataListEq (fun a b : ℤ => decide (a = b)) (fun a : ℤ => decide (a = 0)) p q

def bPolyEq (p q : BPoly) : Bool :=
  dataListEq rPolyEq (fun a => rPolyEq a []) p q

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
    (p : RPoly) (r : K) : evalRPoly p r = DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      change (a : K) + r * dataListEval (fun z : ℤ => (z : K)) p r =
        (a : K) + r * DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r
      have ih' : dataListEval (fun z : ℤ => (z : K)) p r =
          DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r := by
        simpa only [evalRPoly] using ih
      rw [ih']

def evalBPoly {K : Type*} [CommRing K] (p : BPoly) (b r : K) : K :=
  dataListEval (fun q : RPoly => evalRPoly q r) p b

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

theorem evalRPoly_add {K : Type*} [CommRing K] (p q : RPoly) (r : K) :
    evalRPoly (rPolyAdd p q) r = evalRPoly p r + evalRPoly q r := by
  calc
    evalRPoly (rPolyAdd p q) r = DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate (rPolyAdd p q) r :=
      evalRPoly_eq_coefficients _ _
    _ = DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r + DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate q r := by
      simpa [rPolyAdd] using DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_add p q r
    _ = evalRPoly p r + evalRPoly q r := by
      rw [← evalRPoly_eq_coefficients p r, ← evalRPoly_eq_coefficients q r]

theorem evalRPoly_mul {K : Type*} [CommRing K] (p q : RPoly) (r : K) :
    evalRPoly (rPolyMul p q) r = evalRPoly p r * evalRPoly q r := by
  calc
    evalRPoly (rPolyMul p q) r = DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate (rPolyMul p q) r :=
      evalRPoly_eq_coefficients _ _
    _ = DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r * DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate q r := by
      simpa [rPolyMul] using DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_mul p q r
    _ = evalRPoly p r * evalRPoly q r := by
      rw [← evalRPoly_eq_coefficients p r, ← evalRPoly_eq_coefficients q r]

theorem evalRPoly_neg {K : Type*} [CommRing K] (p : RPoly) (r : K) :
    evalRPoly (rPolyNeg p) r = -evalRPoly p r := by
  calc
    evalRPoly (rPolyNeg p) r = DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate (rPolyNeg p) r :=
      evalRPoly_eq_coefficients _ _
    _ = -DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p r := by
      simpa [rPolyNeg] using DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_scale (-1) p r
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


def bPolySub (p q : BPoly) : BPoly := bPolyAdd p (bPolyNeg q)

def bPolyPow (p : BPoly) : ℕ → BPoly
  | 0 => [[1]]
  | n+1 => bPolyMul p (bPolyPow p n)

theorem evalBPoly_sub {K : Type*} [CommRing K] (p q : BPoly) (b r : K) :
    evalBPoly (bPolySub p q) b r = evalBPoly p b r - evalBPoly q b r := by
  simp [bPolySub, evalBPoly_add, evalBPoly_neg, sub_eq_add_neg]

theorem evalBPoly_pow {K : Type*} [CommRing K] (p : BPoly) (n : ℕ) (b r : K) :
    evalBPoly (bPolyPow p n) b r = evalBPoly p b r ^ n := by
  induction n with
  | zero => simp [bPolyPow, evalBPoly, evalRPoly, dataListEval]
  | succ n ih => simp [bPolyPow, evalBPoly_mul, ih, pow_succ']

end DiskCovering.N12.Lower.Exact.BivariatePolynomial
