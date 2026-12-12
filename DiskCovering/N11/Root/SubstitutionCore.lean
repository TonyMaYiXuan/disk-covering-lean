module

public import DiskCovering.Exact.Root.BoundedPolynomialCircuit

@[expose] public section

/-!
The three fixed shape-substitution identities use the already existing
large-base kernel rule.  This core adds only grouped homogeneous evaluation
and clearing a common denominator. The canonical large quotients are stored
explicitly in the root substitution data tables.
-/

namespace DiskCovering.N11.Root.RootSubstitution11

open Exact.Root.BoundedPolynomialCircuit

structure Group where
  xPower : ℕ
  bPower : ℕ
  coefficients : List ℤ
  degree_bound : xPower+bPower ≤ 26

/-- kind 0 is N, kind 1 is x*N_x, and kind 2 is b*N_b. -/
def multiplier (g : Group) (kind : Fin 3) : ℤ :=
  if kind = 0 then 1 else if kind = 1 then g.xPower else g.bPower

def groupExpr (a c d : List ℤ) (g : Group) (kind : Fin 3) : Expr :=
  Expr.mul (Expr.atom (Exact.Root.BoundedPolynomialCircuit.Coefficients.scale (multiplier g kind) g.coefficients))
    (Expr.mul ((Expr.atom a).pow g.xPower)
      (Expr.mul ((Expr.atom c).pow g.bPower) ((Expr.atom d).pow (26-g.xPower-g.bPower))))

def homogeneousExpr (a c d : List ℤ) (kind : Fin 3) : List Group → Expr
  | [] => .atom []
  | g::gs => .add (groupExpr a c d g kind) (homogeneousExpr a c d kind gs)

def residueExpr (p a c d : List ℤ) (groups : List Group)
    (quotient : List ℤ) (kind : Fin 3) : Expr :=
  .add (homogeneousExpr a c d kind groups) (.neg (.mul (.atom p) (.atom quotient)))

def check (p a c d : List ℤ) (groups : List Group)
    (quotient : Fin 3 → List ℤ) (base : ℕ) : Bool :=
  decide (0 < base) &&
  decide (∀ kind, (residueExpr p a c d groups (quotient kind) kind).bound < base) &&
  decide (∀ kind, (residueExpr p a c d groups (quotient kind) kind).evaluate (base : ℤ) = 0)

theorem check_sound (p a c d : List ℤ) (groups : List Group)
    (quotient : Fin 3 → List ℤ) (base : ℕ)
    (hcheck : check p a c d groups quotient base = true)
    {K : Type*} [CommRing K] (r : K) (kind : Fin 3) :
    (residueExpr p a c d groups (quotient kind) kind).evaluate r = 0 := by
  have h : (0 < base) ∧
      (∀ k, (residueExpr p a c d groups (quotient k) k).bound < base) ∧
      (∀ k, (residueExpr p a c d groups (quotient k) k).evaluate (base : ℤ) = 0) := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hcheck
  exact Exact.Root.BoundedPolynomialCircuit.Expr.identically_zero_of_checked_evaluation _ base h.1 (h.2.1 kind) (h.2.2 kind) r

section Semantics
variable {K : Type*} [CommRing K]

def groupValue (g : Group) (kind : Fin 3) (x b R : K) : K :=
  (multiplier g kind : K)*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate g.coefficients R*x^g.xPower*b^g.bPower

def familyValue (kind : Fin 3) (x b R : K) : List Group → K
  | [] => 0
  | g::gs => groupValue g kind x b R + familyValue kind x b R gs

/-- The exponent condition is finite data, and no field or inverse is used
by this identity.  It therefore also applies inside the dual-number ring. -/
theorem homogenize_monomial (x b a c d : K) (i j : ℕ) (hij : i+j ≤ 26)
    (hx : x*d = a) (hb : b*d = c) :
    a^i*c^j*d^(26-i-j) = d^26*(x^i*b^j) := by
  rw [← hx,← hb,mul_pow,mul_pow]
  have hp : d^i*d^j*d^(26-i-j) = d^26 := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  calc
    _ = (x^i*b^j)*(d^i*d^j*d^(26-i-j)) := by ring
    _ = d^26*(x^i*b^j) := by rw [hp]; ring

theorem groupExpr_evaluate (a c d : List ℤ) (g : Group) (kind : Fin 3)
    (x b R : K)
    (hx : x*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate a R)
    (hb : b*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate c R) :
    (groupExpr a c d g kind).evaluate R =
      (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R)^26*groupValue g kind x b R := by
  have hm := homogenize_monomial x b
    (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate a R) (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate c R) (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R)
    g.xPower g.bPower g.degree_bound hx hb
  simp only [groupExpr,Exact.Root.BoundedPolynomialCircuit.Expr.evaluate,Exact.Root.BoundedPolynomialCircuit.Expr.evaluate_pow,Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_scale]
  calc
    _ = ((multiplier g kind : K)*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate g.coefficients R)*
        ((Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate a R)^g.xPower*(Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate c R)^g.bPower*
          (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R)^(26-g.xPower-g.bPower)) := by ring
    _ = _ := by rw [hm]; unfold groupValue; ring

theorem homogeneousExpr_evaluate (a c d : List ℤ) (groups : List Group)
    (kind : Fin 3) (x b R : K)
    (hx : x*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate a R)
    (hb : b*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate c R) :
    (homogeneousExpr a c d kind groups).evaluate R =
      (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R)^26*familyValue kind x b R groups := by
  induction groups with
  | nil => simp [homogeneousExpr,Exact.Root.BoundedPolynomialCircuit.Expr.evaluate,Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate,familyValue]
  | cons g gs ih =>
    rw [homogeneousExpr,Exact.Root.BoundedPolynomialCircuit.Expr.evaluate,groupExpr_evaluate a c d g kind x b R hx hb,ih]
    simp only [familyValue,mul_add]

theorem residue_at_root (p a c d : List ℤ) (groups : List Group)
    (quotient : List ℤ) (kind : Fin 3) (x b R : K)
    (hP : Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p R = 0)
    (hx : x*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate a R)
    (hb : b*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate c R) :
    (residueExpr p a c d groups quotient kind).evaluate R =
      (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R)^26*familyValue kind x b R groups := by
  simp only [residueExpr,Exact.Root.BoundedPolynomialCircuit.Expr.evaluate,hP,zero_mul,neg_zero,add_zero]
  exact homogeneousExpr_evaluate a c d groups kind x b R hx hb

end Semantics

/-- For the scalar root, clear the same nonzero denominator in all three
identities.  A1 proves hx/hb from the existing 1701/105 shape formulas. -/
theorem family_zero_of_check (p a c d : List ℤ) (groups : List Group)
    (quotient : Fin 3 → List ℤ) (base : ℕ)
    (hcheck : check p a c d groups quotient base = true)
    (x b R : ℝ) (hP : Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate p R = 0)
    (hd : Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R ≠ 0)
    (hx : x*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate a R)
    (hb : b*Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate d R = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate c R) :
    ∀ kind, familyValue kind x b R groups = 0 := by
  intro kind
  have h := check_sound p a c d groups quotient base hcheck R kind
  rw [residue_at_root p a c d groups (quotient kind) kind x b R hP hx hb] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 26 hd)

end DiskCovering.N11.Root.RootSubstitution11
