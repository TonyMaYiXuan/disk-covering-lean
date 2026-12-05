module

public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Certificate.FiniteTable
public import Mathlib.Tactic

@[expose] public section

/-!
Exact quadratic dual certificates on a capped simplex.  Every priced row
is a polynomial known to be nonnegative on the *whole* closed domain.
Equality prices use the exact common mass one.  All residual coefficients
are paid on their complete coordinate bounds; numerical residuals are never
silently set to zero.  The certificate is entirely rational finite data.
-/
namespace DiskCovering.Exact.CappedSimplexQuadratic
open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ

structure Poly (n : ℕ) where
  constant : ℚ
  linear : Vec n
  matrix : Mat n

namespace Poly
def zero {n : ℕ} : Poly n := ⟨0,fun _ => 0,fun _ _ => 0⟩
def add {n : ℕ} (p q : Poly n) : Poly n :=
  ⟨p.constant+q.constant,fun i => p.linear i+q.linear i,fun i j => p.matrix i j+q.matrix i j⟩
def sub {n : ℕ} (p q : Poly n) : Poly n :=
  ⟨p.constant-q.constant,fun i => p.linear i-q.linear i,fun i j => p.matrix i j-q.matrix i j⟩
def scale {n : ℕ} (a : ℚ) (p : Poly n) : Poly n :=
  ⟨a*p.constant,fun i => a*p.linear i,fun i j => a*p.matrix i j⟩
def quadratic {n : ℕ} (A : Mat n) : Poly n := ⟨0,fun _ => 0,A⟩
noncomputable def eval {n : ℕ} (p : Poly n) (y : Fin n → ℝ) : ℝ :=
  (p.constant : ℝ)+(∑ i,(p.linear i : ℝ)*y i)+
    ∑ i,∑ j,(p.matrix i j : ℝ)*y i*y j

theorem eval_zero {n : ℕ} (y : Fin n → ℝ) : (zero : Poly n).eval y=0 := by
  simp [eval,zero]
theorem eval_add {n : ℕ} (p q : Poly n) (y : Fin n → ℝ) :
    (p.add q).eval y=p.eval y+q.eval y := by
  simp only [eval,add,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  ring
theorem eval_sub {n : ℕ} (p q : Poly n) (y : Fin n → ℝ) :
    (p.sub q).eval y=p.eval y-q.eval y := by
  simp only [eval,sub,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring
theorem eval_scale {n : ℕ} (a : ℚ) (p : Poly n) (y : Fin n → ℝ) :
    (p.scale a).eval y=(a : ℝ)*p.eval y := by
  simp only [eval,scale,Rat.cast_mul,mul_add,Finset.mul_sum,mul_assoc]

def lower {n : ℕ} (p : Poly n) (H : ℚ) : ℚ :=
  p.constant+(∑ i,min 0 (p.linear i*H))+
    ∑ i,∑ j,min 0 (p.matrix i j*H^2)

private theorem payment {a t h : ℝ} (ht0 : 0≤t) (hth : t≤h) : min 0 (a*h)≤a*t := by
  by_cases ha : 0≤a
  · exact (min_le_left _ _).trans (mul_nonneg ha ht0)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hth (le_of_not_ge ha))

theorem lower_le {n : ℕ} (p : Poly n) (H : ℚ) (y : Fin n → ℝ)
    (hH : 0≤H) (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) : (p.lower H : ℝ)≤p.eval y := by
  have hl (i : Fin n) : ((min 0 (p.linear i*H) : ℚ) : ℝ)≤(p.linear i : ℝ)*y i := by
    push_cast
    exact payment (hy i).1 (hy i).2
  have hq (i j : Fin n) : ((min 0 (p.matrix i j*H^2) : ℚ) : ℝ)≤
      (p.matrix i j : ℝ)*y i*y j := by
    have hupper : y i*y j≤(H : ℝ)^2 := by
      have hHR : (0 : ℝ)≤H := by exact_mod_cast hH
      simpa only [pow_two] using mul_le_mul (hy i).2 (hy j).2 (hy j).1 hHR
    have h := payment (a:=(p.matrix i j : ℝ)) (mul_nonneg (hy i).1 (hy j).1) hupper
    simpa only [Rat.cast_min,Rat.cast_zero,Rat.cast_mul,Rat.cast_pow,mul_assoc] using h
  have h := add_le_add
    (add_le_add_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)) (p.constant : ℝ))
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hq i j)))
  simpa only [lower,eval,Rat.cast_add,Rat.cast_sum] using h
end Poly

inductive Row (n : ℕ) where
  | lower (i : Fin n)
  | upper (i : Fin n)
  | product (i j : Fin n)
  | leftProduct (i j : Fin n)
  | rightProduct (i j : Fin n)
  | boxProduct (i j : Fin n)
  | square (constant : ℚ) (linear : Vec n)

def delta {n : ℕ} (i a : Fin n) : ℚ := if a=i then 1 else 0
def matrixUnit {n : ℕ} (i j a b : Fin n) : ℚ :=
  (if a=i ∧ b=j then 1/2 else 0)+(if a=j ∧ b=i then 1/2 else 0)

def Row.poly {n : ℕ} (H : ℚ) : Row n → Poly n
  | .lower i => ⟨0,delta i,fun _ _ => 0⟩
  | .upper i => ⟨H,fun a => -delta i a,fun _ _ => 0⟩
  | .product i j => ⟨0,fun _ => 0,matrixUnit i j⟩
  | .leftProduct i j => ⟨0,fun a => H*delta i a,fun a b => -matrixUnit i j a b⟩
  | .rightProduct i j => ⟨0,fun a => H*delta j a,fun a b => -matrixUnit i j a b⟩
  | .boxProduct i j =>
      ⟨H^2,fun a => -H*(delta i a+delta j a),matrixUnit i j⟩
  | .square c v => ⟨c^2,fun i => 2*c*v i,fun i j => v i*v j⟩

private theorem double_product {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i,∑ j,u i*v j)=(∑ i,u i)*(∑ j,v j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem delta_sum {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    (∑ a, (delta i a : ℝ) * y a) = y i := by
  simp [delta, apply_ite, ite_mul, Finset.sum_ite_eq']

private theorem matrixUnit_sum {n : ℕ} (i j : Fin n) (y : Fin n → ℝ) :
    (∑ a, ∑ b, (matrixUnit i j a b : ℝ) * y a * y b) = y i * y j := by
  have half (i j : Fin n) :
      (∑ a, ∑ b, ((if a = i ∧ b = j then (1 / 2 : ℚ) else 0) : ℝ) * y a * y b) =
        (1 / 2 : ℝ) * y i * y j := by
    calc
      _ = ∑ a, ∑ b, if a = i then (if b = j then (1 / 2 : ℝ) * y a * y b else 0)
          else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]
      _ = ∑ a, if a = i then (1 / 2 : ℝ) * y a * y j else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = i <;> simp [ha, Finset.sum_ite_eq']
      _ = _ := by simp [Finset.sum_ite_eq']
  simp only [matrixUnit, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  simp only [apply_ite, Rat.cast_zero, half]
  ring

theorem Row.nonnegative {n : ℕ} (row : Row n) (H : ℚ) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) : 0≤(row.poly H).eval y := by
  cases row with
  | lower i => simpa [Row.poly, Poly.eval, delta_sum] using (hy i).1
  | upper i =>
    simpa [Row.poly, Poly.eval, delta_sum, Finset.sum_neg_distrib, sub_eq_add_neg]
      using sub_nonneg.mpr (hy i).2
  | product i j =>
    simpa [Row.poly, Poly.eval, matrixUnit_sum] using mul_nonneg (hy i).1 (hy j).1
  | leftProduct i j =>
    calc
      0 ≤ y i * ((H : ℝ) - y j) := mul_nonneg (hy i).1 (sub_nonneg.mpr (hy j).2)
      _ = _ := by
        simp [Row.poly, Poly.eval, delta_sum,
          Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
        simp only [← mul_assoc, matrixUnit_sum]
        ring
  | rightProduct i j =>
    calc
      0 ≤ ((H : ℝ) - y i) * y j := mul_nonneg (sub_nonneg.mpr (hy i).2) (hy j).1
      _ = _ := by
        simp [Row.poly, Poly.eval, delta_sum,
          Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
        simp only [← mul_assoc, matrixUnit_sum]
        ring
  | boxProduct i j =>
    calc
      0 ≤ ((H : ℝ) - y i) * ((H : ℝ) - y j) :=
        mul_nonneg (sub_nonneg.mpr (hy i).2) (sub_nonneg.mpr (hy j).2)
      _ = _ := by
        simp [Row.poly, Poly.eval, delta_sum, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        simp only [← mul_assoc, matrixUnit_sum]
        ring
  | square c v =>
    have he : ((Row.square c v).poly H).eval y=
        ((c : ℝ)+∑ i,(v i : ℝ)*y i)^2 := by
      have hquad : (∑ i,∑ j,((v i : ℝ)*(v j : ℝ))*y i*y j)=
          (∑ i,(v i : ℝ)*y i)^2 := by
        calc
          _ = ∑ i,∑ j,((v i : ℝ)*y i)*((v j : ℝ)*y j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [double_product,pow_two]
      simp only [Row.poly,Poly.eval,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat]
      rw [hquad]
      rw [show (∑ i,2*(c : ℝ)*(v i : ℝ)*y i)=
        2*(c : ℝ)*(∑ i,(v i : ℝ)*y i) by simp [Finset.mul_sum,mul_assoc]]
      ring
    rw [he]
    exact sq_nonneg _

def rowSum {n : ℕ} (H : ℚ) : List (ℚ × Row n) → Poly n
  | [] => Poly.zero
  | (a,row)::tail => ((row.poly H).scale a).add (rowSum H tail)

theorem rowSum_nonnegative {n : ℕ} (H : ℚ) (terms : List (ℚ × Row n))
    (hp : ∀ term∈terms,0≤term.1) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) : 0≤(rowSum H terms).eval y := by
  induction terms with
  | nil => simp [rowSum,Poly.eval_zero]
  | cons term tail ih =>
    rw [rowSum,Poly.eval_add,Poly.eval_scale]
    exact add_nonneg
      (mul_nonneg (by exact_mod_cast hp term (by simp)) (term.2.nonnegative H y hy))
      (ih (fun term ht => hp term (by simp [ht])))

/-- Arbitrary prices for sum(y)=1 and y_i*(sum(y)-1)=0. -/
def equalityPoly {n : ℕ} (a : ℚ) (b : Vec n) : Poly n :=
  ⟨-a,fun i => a-b i,fun i j => (b i+b j)/2⟩

theorem equalityPoly_zero {n : ℕ} (a : ℚ) (b : Vec n) (y : Fin n → ℝ)
    (hm : ∑ i,y i=1) : (equalityPoly a b).eval y=0 := by
  have hrow : (∑ i,∑ j,(b i : ℝ)*y i*y j)=∑ i,(b i : ℝ)*y i := by
    simp only [← Finset.mul_sum,hm,mul_one]
  have hcol : (∑ i,∑ j,(b j : ℝ)*y i*y j)=∑ i,(b i : ℝ)*y i := by
    rw [Finset.sum_comm]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hrow
  have hquad : (∑ i,∑ j,(((b i+b j)/2 : ℚ) : ℝ)*y i*y j)=
      ∑ i,(b i : ℝ)*y i := by
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,add_div,add_mul,
      Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div,hrow,hcol]
    ring
  simp only [equalityPoly,Poly.eval,Rat.cast_neg,Rat.cast_sub,sub_mul,
    Finset.sum_sub_distrib,hquad]
  rw [← Finset.mul_sum,hm]
  ring

structure Certificate (n : ℕ) where
  terms : List (ℚ × Row n)
  massPrice : ℚ
  fiberPrice : Vec n

namespace Certificate
def paid {n : ℕ} (c : Certificate n) (H : ℚ) : Poly n :=
  (rowSum H c.terms).add (equalityPoly c.massPrice c.fiberPrice)
def residual {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) : Poly n :=
  (Poly.quadratic A).sub (c.paid H)
def check {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) : Bool := decide (
  0≤H ∧ (∀ term∈c.terms,0≤term.1) ∧ 0<(c.residual A H).lower H)

theorem sound {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ)
    (checked : c.check A H=true) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) (hm : ∑ i,y i=1) :
    0<GramDomination.quad (fun i j => (A i j : ℝ)) y := by
  have h : 0≤H ∧ (∀ term∈c.terms,0≤term.1) ∧ 0<(c.residual A H).lower H :=
    of_decide_eq_true checked
  have hpaid : 0≤(c.paid H).eval y := by
    rw [paid,Poly.eval_add,equalityPoly_zero _ _ _ hm,add_zero]
    exact rowSum_nonnegative H c.terms h.2.1 y hy
  have hl := (c.residual A H).lower_le H y h.1 hy
  have hp : (0 : ℝ)<(c.residual A H).lower H := by exact_mod_cast h.2.2
  change (0 : ℝ) < (((Poly.quadratic A).sub (c.paid H)).lower H : ℝ) at hp
  rw [residual,Poly.eval_sub] at hl
  have he : (Poly.quadratic A).eval y=GramDomination.quad (fun i j => (A i j : ℝ)) y := by
    simp [Poly.eval,Poly.quadratic,GramDomination.quad]
  rw [he] at hl
  linarith
end Certificate


structure PolyData (n : ℕ) where
  constant : ℚ
  linear : Vector ℚ n
  matrix : FiniteTable.FiniteMatrix ℚ n n

def PolyData.toPoly {n : ℕ} (d : PolyData n) : Poly n :=
  ⟨d.constant, d.linear.get, d.matrix.get⟩

@[noinline] def PolyData.ofPoly {n : ℕ} (p : Poly n) : PolyData n :=
  ⟨p.constant, Vector.ofFn p.linear, FiniteTable.materialize p.matrix⟩

theorem PolyData.ofPoly_toPoly {n : ℕ} (p : Poly n) :
    (PolyData.ofPoly p).toPoly = p := by
  cases p with
  | mk constant linear matrix =>
    simp only [PolyData.ofPoly, PolyData.toPoly, FiniteTable.vector_get_ofFn,
      FiniteTable.materialize_get]

@[noinline] def rowPolyData {n : ℕ} (H : ℚ) : Row n → PolyData n
  | .square c v =>
    let v' := Vector.ofFn v
    PolyData.ofPoly ⟨c^2, fun i => 2 * c * v'.get i, fun i j => v'.get i * v'.get j⟩
  | r => PolyData.ofPoly (r.poly H)

theorem rowPolyData_toPoly {n : ℕ} (H : ℚ) (r : Row n) :
    (rowPolyData H r).toPoly = r.poly H := by
  cases r <;> simp only [rowPolyData, PolyData.ofPoly_toPoly, FiniteTable.vector_get_ofFn, Row.poly]

def rowSumData {n : ℕ} (H : ℚ) : List (ℚ × Row n) → PolyData n
  | [] => PolyData.ofPoly Poly.zero
  | (a, r) :: tail =>
    let rD := (rowPolyData H r).toPoly
    let tD := (rowSumData H tail).toPoly
    PolyData.ofPoly ((rD.scale a).add tD)

theorem rowSumData_toPoly {n : ℕ} (H : ℚ) (terms : List (ℚ × Row n)) :
    (rowSumData H terms).toPoly = rowSum H terms := by
  induction terms with
  | nil => simp [rowSumData, rowSum, PolyData.ofPoly_toPoly]
  | cons head tail ih =>
    rcases head with ⟨a, r⟩
    simp only [rowSumData, rowSum, PolyData.ofPoly_toPoly, rowPolyData_toPoly, ih]

def Certificate.checkFast {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) : Bool :=
  let AM := FiniteTable.materialize A
  let fiber := Vector.ofFn c.fiberPrice
  let rowsD := rowSumData H c.terms
  let eqD := PolyData.ofPoly (equalityPoly c.massPrice fiber.get)
  let paidD := PolyData.ofPoly (rowsD.toPoly.add eqD.toPoly)
  let resD := PolyData.ofPoly ((Poly.quadratic AM.get).sub paidD.toPoly)
  decide (0 ≤ H ∧ (∀ term ∈ c.terms, 0 ≤ term.1) ∧ 0 < resD.toPoly.lower H)

theorem Certificate.checkFast_eq {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) :
    c.checkFast A H = c.check A H := by
  unfold Certificate.checkFast Certificate.check Certificate.residual Certificate.paid
  dsimp only
  rw [FiniteTable.materialize_get, FiniteTable.vector_get_ofFn, PolyData.ofPoly_toPoly,
    PolyData.ofPoly_toPoly, PolyData.ofPoly_toPoly, rowSumData_toPoly]

@[csimp] theorem Certificate.check_eq_fast : @Certificate.check = @Certificate.checkFast := by
  funext n c A H
  exact (Certificate.checkFast_eq c A H).symm

end DiskCovering.Exact.CappedSimplexQuadratic
