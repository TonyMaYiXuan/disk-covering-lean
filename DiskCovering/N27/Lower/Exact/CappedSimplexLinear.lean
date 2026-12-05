module

public import DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic

@[expose] public section

/-! Additional *proved* linear inequalities on a capped simplex. The
certificate may price each inequality itself, its product with y_i, and
its product with H-y_i. Soundness explicitly consumes those linear
inequalities, so a short-path domain cannot become an ordinary full-box
claim. All coefficients and all residual corrections remain exact. -/
namespace DiskCovering.Exact.CappedSimplexLinear
open CappedSimplexQuadratic
open scoped BigOperators

private theorem delta_cast {n : ℕ} (i j : Fin n) :
    (delta i j : ℝ) = if j=i then 1 else 0 := by
  by_cases h : j=i <;> simp [delta,h]

structure Constraint (n : ℕ) where
  coefficients : Vec n
  lower : ℚ

namespace Constraint
noncomputable def value {n : ℕ} (c : Constraint n) (y : Fin n → ℝ) : ℝ :=
  (∑ i,(c.coefficients i : ℝ)*y i)-(c.lower : ℝ)
def poly {n : ℕ} (c : Constraint n) : Poly n :=
  ⟨-c.lower,c.coefficients,fun _ _ => 0⟩
def coordinatePoly {n : ℕ} (c : Constraint n) (i : Fin n) : Poly n :=
  ⟨0,fun a => -c.lower*delta i a,
    fun a b => (c.coefficients a*delta i b+delta i a*c.coefficients b)/2⟩
theorem eval_poly {n : ℕ} (c : Constraint n) (y : Fin n → ℝ) :
    c.poly.eval y=c.value y := by
  simp [poly,Poly.eval,value]
  ring
theorem eval_coordinatePoly {n : ℕ} (c : Constraint n) (i : Fin n) (y : Fin n → ℝ) :
    (c.coordinatePoly i).eval y=y i*c.value y := by
  have hrow : (∑ a,∑ b,(c.coefficients a : ℝ)*(delta i b : ℝ)*y a*y b)=
      y i*(∑ a,(c.coefficients a : ℝ)*y a) := by
    simp [delta_cast,Finset.mul_sum,mul_comm,mul_left_comm]
  have hcol : (∑ a,∑ b,(delta i a : ℝ)*(c.coefficients b : ℝ)*y a*y b)=
      y i*(∑ a,(c.coefficients a : ℝ)*y a) := by
    simp [delta_cast,Finset.mul_sum,mul_comm,mul_left_comm]
  simp only [coordinatePoly,Poly.eval,Rat.cast_zero,zero_add,Rat.cast_mul,
    Rat.cast_neg,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,add_div,add_mul,
    Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div,hrow,hcol]
  simp [delta_cast,value,Finset.mul_sum]
  ring_nf
  rw [Finset.mul_sum]
  simp only [mul_assoc]
end Constraint

inductive Multiplier (n : ℕ) where
  | one
  | lower (i : Fin n)
  | upper (i : Fin n)

def Multiplier.poly {n : ℕ} (m : Multiplier n) (c : Constraint n) (H : ℚ) : Poly n :=
  match m with
  | .one => c.poly
  | .lower i => c.coordinatePoly i
  | .upper i => (c.poly.scale H).sub (c.coordinatePoly i)

theorem Multiplier.nonnegative {n : ℕ} (m : Multiplier n) (c : Constraint n)
    (H : ℚ) (y : Fin n → ℝ) (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ))
    (hc : 0≤c.value y) : 0≤(m.poly c H).eval y := by
  cases m with
  | one => simpa only [Multiplier.poly,Constraint.eval_poly] using hc
  | lower i =>
    simpa only [Multiplier.poly,Constraint.eval_coordinatePoly] using mul_nonneg (hy i).1 hc
  | upper i =>
    rw [Multiplier.poly,Poly.eval_sub,Poly.eval_scale,Constraint.eval_poly,
      Constraint.eval_coordinatePoly,← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hy i).2) hc

structure Term (n m : ℕ) where
  price : ℚ
  index : Fin m
  multiplier : Multiplier n

def extraSum {n m : ℕ} (constraints : Fin m → Constraint n) (H : ℚ) : List (Term n m) → Poly n
  | [] => Poly.zero
  | term::tail => ((term.multiplier.poly (constraints term.index) H).scale term.price).add
      (extraSum constraints H tail)

theorem extraSum_nonnegative {n m : ℕ} (constraints : Fin m → Constraint n)
    (H : ℚ) (terms : List (Term n m)) (hp : ∀ term∈terms,0≤term.price)
    (y : Fin n → ℝ) (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ))
    (hc : ∀ i,0≤(constraints i).value y) : 0≤(extraSum constraints H terms).eval y := by
  induction terms with
  | nil => simp [extraSum,Poly.eval_zero]
  | cons term tail ih =>
    rw [extraSum,Poly.eval_add,Poly.eval_scale]
    exact add_nonneg
      (mul_nonneg (by exact_mod_cast hp term (by simp))
        (term.multiplier.nonnegative _ H y hy (hc term.index)))
      (ih (fun term ht => hp term (by simp [ht])))

structure Certificate (n m : ℕ) where
  ordinary : CappedSimplexQuadratic.Certificate n
  constraints : Fin m → Constraint n
  terms : List (Term n m)

namespace Certificate
def paid {n m : ℕ} (c : Certificate n m) (H : ℚ) : Poly n :=
  (c.ordinary.paid H).add (extraSum c.constraints H c.terms)
def residual {n m : ℕ} (c : Certificate n m) (A : Mat n) (H : ℚ) : Poly n :=
  (Poly.quadratic A).sub (c.paid H)
def check {n m : ℕ} (c : Certificate n m) (A : Mat n) (H : ℚ) : Bool := decide (
  0≤H ∧ (∀ term∈c.ordinary.terms,0≤term.1) ∧
    (∀ term∈c.terms,0≤term.price) ∧ 0<(c.residual A H).lower H)

theorem sound {n m : ℕ} (c : Certificate n m) (A : Mat n) (H : ℚ)
    (checked : c.check A H=true) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) (hm : ∑ i,y i=1)
    (hc : ∀ i,0≤(c.constraints i).value y) :
    0<GramDomination.quad (fun i j => (A i j : ℝ)) y := by
  obtain ⟨hH,hordinary,hterms,hpositive⟩ := of_decide_eq_true checked
  have hpaid : 0≤(c.paid H).eval y := by
    rw [paid,Poly.eval_add,CappedSimplexQuadratic.Certificate.paid,
      Poly.eval_add,equalityPoly_zero _ _ _ hm,add_zero]
    exact add_nonneg (rowSum_nonnegative H c.ordinary.terms hordinary y hy)
      (extraSum_nonnegative c.constraints H c.terms hterms y hy hc)
  have hl := (c.residual A H).lower_le H y hH hy
  have hp : (0 : ℝ)<(c.residual A H).lower H := by exact_mod_cast hpositive
  dsimp only [residual] at hp
  rw [residual,Poly.eval_sub] at hl
  have he : (Poly.quadratic A).eval y=GramDomination.quad (fun i j => (A i j : ℝ)) y := by
    simp [Poly.eval,Poly.quadratic,GramDomination.quad]
  rw [he] at hl
  linarith
end Certificate

end DiskCovering.Exact.CappedSimplexLinear
