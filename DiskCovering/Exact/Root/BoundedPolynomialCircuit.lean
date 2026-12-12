module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.Exact.Root.BoundedPolynomialCircuit

namespace Coefficients

def evaluate {R : Type*} [Ring R] : List ℤ → R → R
  | [], _ => 0
  | a::cs, x => (a : R)+x*evaluate cs x

def mass : List ℤ → ℕ
  | [] => 0
  | a::cs => a.natAbs+mass cs

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a*·)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

theorem evaluate_add {R : Type*} [Ring R] (p q : List ℤ) (x : R) :
    evaluate (add p q) x = evaluate p x+evaluate q x := by
  induction p generalizing q with
  | nil => simp [add,evaluate]
  | cons a p ih =>
    cases q with
    | nil => simp [add,evaluate]
    | cons b q => simp only [add,evaluate,Int.cast_add,ih]; noncomm_ring

theorem evaluate_scale {R : Type*} [CommRing R] (a : ℤ) (p : List ℤ) (x : R) :
    evaluate (scale a p) x = (a : R)*evaluate p x := by
  induction p with
  | nil => simp [scale,evaluate]
  | cons b p ih =>
    change ((a*b : ℤ) : R)+x*evaluate (scale a p) x =
      (a : R)*((b : R)+x*evaluate p x)
    rw [ih,Int.cast_mul]
    ring

theorem evaluate_mul {R : Type*} [CommRing R] (p q : List ℤ) (x : R) :
    evaluate (mul p q) x = evaluate p x*evaluate q x := by
  induction p with
  | nil => simp [mul,evaluate]
  | cons a p ih =>
    rw [mul,evaluate_add,evaluate_scale,evaluate,ih]
    simp only [Int.cast_zero,zero_add,evaluate]
    ring

theorem mass_add (p q : List ℤ) : mass (add p q) ≤ mass p+mass q := by
  induction p generalizing q with
  | nil => simp [add,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [add,mass]
    | cons b q =>
      have h := Int.natAbs_add_le a b
      have ht := ih q
      simp only [add,mass]
      omega

theorem mass_scale (a : ℤ) (p : List ℤ) : mass (scale a p) = a.natAbs*mass p := by
  induction p with
  | nil => simp [scale,mass]
  | cons b p ih =>
    change (a*b).natAbs+mass (scale a p) = a.natAbs*(b.natAbs+mass p)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem mass_mul (p q : List ℤ) : mass (mul p q) ≤ mass p*mass q := by
  induction p with
  | nil => simp [mul,mass]
  | cons a p ih =>
    calc
      _ ≤ mass (scale a q)+mass (0::mul p q) := mass_add _ _
      _ = a.natAbs*mass q+mass (mul p q) := by simp [mass_scale,mass]
      _ ≤ a.natAbs*mass q+mass p*mass q := Nat.add_le_add_left ih _
      _ = mass (a::p)*mass q := by simp [mass,Nat.add_mul]

/-- A bounded integer polynomial cannot vanish at a base larger than its
coefficient one-norm unless every coefficient vanishes. -/
theorem zero_coefficients_of_small_evaluation (B : ℕ) (hB : 0 < B) (p : List ℤ)
    (hsmall : mass p < B) (hz : evaluate p (B : ℤ) = 0) :
    ∀ a ∈ p, a = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have haB : a.natAbs < B := by simp only [mass] at hsmall; omega
    have hdiv : (B : ℤ) ∣ a := by
      refine ⟨-evaluate p (B : ℤ), ?_⟩
      have hz' : a+(B : ℤ)*evaluate p (B : ℤ) = 0 := by simpa [evaluate] using hz
      linarith [hz']
    have ha : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using haB)
    have ht : mass p < B := by simp only [mass] at hsmall; omega
    have hzero : evaluate p (B : ℤ) = 0 := by
      simp only [evaluate,ha,Int.cast_zero,zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hB.ne')
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih ht hzero b hb

theorem evaluate_zero_coefficients {R : Type*} [Ring R] (p : List ℤ)
    (hz : ∀ a ∈ p, a = 0) (x : R) : evaluate p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := hz a (by simp)
    have ht := ih (fun b hb => hz b (by simp [hb]))
    simp [evaluate,ha,ht]

end Coefficients

inductive Expr where
  | atom : List ℤ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr

namespace Expr
def coefficients : Expr → List ℤ
  | atom cs => cs
  | add p q => DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.add p.coefficients q.coefficients
  | mul p q => DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.mul p.coefficients q.coefficients
  | neg p => DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.scale (-1) p.coefficients

def bound : Expr → ℕ
  | atom cs => DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.mass cs
  | add p q => p.bound+q.bound
  | mul p q => p.bound*q.bound
  | neg p => p.bound

def evaluate {R : Type*} [Ring R] : Expr → R → R
  | atom cs, x => DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate cs x
  | add p q, x => p.evaluate x+q.evaluate x
  | mul p q, x => p.evaluate x*q.evaluate x
  | neg p, x => -p.evaluate x

def pow (p : Expr) : ℕ → Expr
  | 0 => atom [1]
  | n+1 => mul p (pow p n)

theorem evaluate_coefficients {R : Type*} [CommRing R] (p : Expr) (x : R) :
    DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p.coefficients x = p.evaluate x := by
  induction p with
  | atom cs => rfl
  | add p q ihp ihq => simp [coefficients,evaluate,DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_add,ihp,ihq]
  | mul p q ihp ihq => simp [coefficients,evaluate,DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_mul,ihp,ihq]
  | neg p ih => simp [coefficients,evaluate,DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_scale,ih]

theorem mass_le_bound (p : Expr) : DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.mass p.coefficients ≤ p.bound := by
  induction p with
  | atom cs => exact le_rfl
  | add p q ihp ihq => exact (DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.mass_add _ _).trans (Nat.add_le_add ihp ihq)
  | mul p q ihp ihq => exact (DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.mass_mul _ _).trans (Nat.mul_le_mul ihp ihq)
  | neg p ih => simpa [coefficients,bound,DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.mass_scale] using ih

theorem evaluate_pow {R : Type*} [Ring R] (p : Expr) (n : ℕ) (x : R) :
    (p.pow n).evaluate x = (p.evaluate x)^n := by
  induction n with
  | zero => simp [pow,evaluate,DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate]
  | succ n ih => simp [pow,evaluate,ih,pow_succ'];

/-- Exact arithmetic at one large integer base plus a strict coefficient bound
proves the identity over every commutative ring. No numerical oracle is used. -/
theorem identically_zero_of_checked_evaluation {R : Type*} [CommRing R]
    (p : Expr) (B : ℕ) (hB : 0 < B) (hbound : p.bound < B)
    (hcheck : p.evaluate (B : ℤ) = 0) (x : R) : p.evaluate x = 0 := by
  have hc : ∀ a ∈ p.coefficients, a = 0 :=
    DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.zero_coefficients_of_small_evaluation B hB p.coefficients
      ((mass_le_bound p).trans_lt hbound) (by rw [evaluate_coefficients]; exact hcheck)
  rw [← evaluate_coefficients]
  exact DiskCovering.Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_zero_coefficients p.coefficients hc x

end Expr


end DiskCovering.Exact.Root.BoundedPolynomialCircuit
