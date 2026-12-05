module

public import DiskCovering.N11.Root.RootSubstitutionCore

@[expose] public section

namespace DiskCovering.N11.RootSubstitution11

open BoundedPolynomialCircuit

/-! Horner evaluation at a power-of-two base, using the primitive integer
    left shift instead of repeated multiplication by the large base. -/
def evalCoefficientsIntPow2 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a::cs, bits => a + Int.shiftLeft (evalCoefficientsIntPow2 cs bits) bits

theorem evalCoefficientsIntPow2_eq_evaluate (cs : List ℤ) (bits : ℕ) :
    evalCoefficientsIntPow2 cs bits = Coefficients.evaluate cs ((2^bits : ℕ) : ℤ) := by
  induction cs with
  | nil => simp [evalCoefficientsIntPow2, Coefficients.evaluate]
  | cons a cs ih =>
      simp only [evalCoefficientsIntPow2, Coefficients.evaluate, ih]
      change a + (Coefficients.evaluate cs ((2^bits : ℕ) : ℤ) <<< bits) = _
      rw [Int.shiftLeft_eq']
      simp only [Int.cast_id]
      ring

def evalExprIntPow2 : Expr → ℕ → ℤ
  | .atom cs, bits => evalCoefficientsIntPow2 cs bits
  | .add p q, bits => evalExprIntPow2 p bits + evalExprIntPow2 q bits
  | .mul p q, bits => evalExprIntPow2 p bits * evalExprIntPow2 q bits
  | .neg p, bits => -evalExprIntPow2 p bits

theorem evalExprIntPow2_eq_evaluate (e : Expr) (bits : ℕ) :
    evalExprIntPow2 e bits = e.evaluate ((2^bits : ℕ) : ℤ) := by
  induction e with
  | atom cs => exact evalCoefficientsIntPow2_eq_evaluate cs bits
  | add p q ihp ihq => simp [evalExprIntPow2, Expr.evaluate, ihp, ihq]
  | mul p q ihp ihq => simp [evalExprIntPow2, Expr.evaluate, ihp, ihq]
  | neg p ih => simp [evalExprIntPow2, Expr.evaluate, ih]

theorem evalCoefficientsIntPow2_scale (m : ℤ) (cs : List ℤ) (bits : ℕ) :
    evalCoefficientsIntPow2 (Coefficients.scale m cs) bits =
      m * evalCoefficientsIntPow2 cs bits := by
  rw [evalCoefficientsIntPow2_eq_evaluate, Coefficients.evaluate_scale,
    evalCoefficientsIntPow2_eq_evaluate]
  rfl

theorem evalExprIntPow2_pow_atom (cs : List ℤ) (n bits : ℕ) :
    evalExprIntPow2 (Expr.pow (.atom cs) n) bits =
      (evalCoefficientsIntPow2 cs bits)^n := by
  induction n with
  | zero => simp [Expr.pow, evalExprIntPow2, evalCoefficientsIntPow2, Int.shiftLeft]
  | succ n ih =>
      simp [Expr.pow, evalExprIntPow2, ih]
      ring

def evalGroupIntPow2 (g : Group) (kind : Fin 3) (bits : ℕ)
    (aValue cValue dValue : ℤ) : ℤ :=
  (multiplier g kind * evalCoefficientsIntPow2 g.coefficients bits) *
    (aValue^g.xPower * cValue^g.bPower * dValue^(26-g.xPower-g.bPower))

theorem evalExprIntPow2_groupExpr (a c d : List ℤ) (g : Group)
    (kind : Fin 3) (bits : ℕ) :
    evalExprIntPow2 (groupExpr a c d g kind) bits =
      evalGroupIntPow2 g kind bits (evalCoefficientsIntPow2 a bits)
        (evalCoefficientsIntPow2 c bits) (evalCoefficientsIntPow2 d bits) := by
  simp only [groupExpr, evalExprIntPow2, evalCoefficientsIntPow2_scale,
    evalExprIntPow2_pow_atom]
  dsimp [evalGroupIntPow2]
  ring

def evalHomogeneousIntPow2 (a c d : List ℤ) (kind : Fin 3)
    (aValue cValue dValue : ℤ) (bits : ℕ) : List Group → ℤ
  | [] => 0
  | g::gs => evalGroupIntPow2 g kind bits aValue cValue dValue +
      evalHomogeneousIntPow2 a c d kind aValue cValue dValue bits gs

theorem evalHomogeneousIntPow2_eq (a c d : List ℤ) (groups : List Group)
    (kind : Fin 3) (bits : ℕ) :
    evalHomogeneousIntPow2 a c d kind
      (evalCoefficientsIntPow2 a bits) (evalCoefficientsIntPow2 c bits)
      (evalCoefficientsIntPow2 d bits) bits groups =
    evalExprIntPow2 (homogeneousExpr a c d kind groups) bits := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalHomogeneousIntPow2, homogeneousExpr, evalExprIntPow2]
      rw [← evalExprIntPow2_groupExpr, ih]

def evalResidueIntPow2 (p a c d : List ℤ) (groups : List Group)
    (quotient : List ℤ) (kind : Fin 3) (bits : ℕ) : ℤ :=
  let aValue := evalCoefficientsIntPow2 a bits
  let cValue := evalCoefficientsIntPow2 c bits
  let dValue := evalCoefficientsIntPow2 d bits
  let pValue := evalCoefficientsIntPow2 p bits
  let quotientValue := evalCoefficientsIntPow2 quotient bits
  evalHomogeneousIntPow2 a c d kind aValue cValue dValue bits groups -
    pValue * quotientValue

theorem evalResidueIntPow2_eq (p a c d : List ℤ) (groups : List Group)
    (quotient : List ℤ) (kind : Fin 3) (bits : ℕ) :
    evalResidueIntPow2 p a c d groups quotient kind bits =
      evalExprIntPow2 (residueExpr p a c d groups quotient kind) bits := by
  simp [evalResidueIntPow2, residueExpr, evalExprIntPow2,
    evalHomogeneousIntPow2_eq]
  ring

/-- The same exact large-base certificate check specialized to `2^bits`.
    Its evaluator uses binary shifts, so the finite gate does not build an
    enormous product at every Horner step. -/
def checkPow2 (p a c d : List ℤ) (groups : List Group)
    (quotient : Fin 3 → List ℤ) (bits : ℕ) : Bool :=
  decide (∀ kind, (residueExpr p a c d groups (quotient kind) kind).bound < 2^bits) &&
  decide (∀ kind,
    evalResidueIntPow2 p a c d groups (quotient kind) kind bits = 0)

theorem checkPow2_sound (p a c d : List ℤ) (groups : List Group)
    (quotient : Fin 3 → List ℤ) (bits : ℕ)
    (hcheck : checkPow2 p a c d groups quotient bits = true)
    {K : Type*} [CommRing K] (r : K) (kind : Fin 3) :
    (residueExpr p a c d groups (quotient kind) kind).evaluate r = 0 := by
  have h : (∀ k, (residueExpr p a c d groups (quotient k) k).bound < 2^bits) ∧
      (∀ k, evalResidueIntPow2 p a c d groups (quotient k) k bits = 0) := by
    simpa only [checkPow2, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  apply Expr.identically_zero_of_checked_evaluation _ (2^bits) (Nat.two_pow_pos _)
    (h.1 kind) _ r
  calc
    _ = evalExprIntPow2 (residueExpr p a c d groups (quotient kind) kind) bits :=
      (evalExprIntPow2_eq_evaluate _ _).symm
    _ = evalResidueIntPow2 p a c d groups (quotient kind) kind bits :=
      (evalResidueIntPow2_eq p a c d groups (quotient kind) kind bits).symm
    _ = 0 := h.2 kind


end DiskCovering.N11.RootSubstitution11
