module

public import DiskCovering.N25.Lower.Candidate.FourierModel
public import DiskCovering.Energy.Analytic.TrigonometricSixth
public import DiskCovering.Energy.Simplex.SimplexBernstein
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import Mathlib.Data.Sym.Card

@[expose] public section

/-! Pure finite objects for all 54,264 unordered sixth-order indices.
The active instance is supplied by `SymmetryActual`, which checks 3,504
D8 representatives. No retired scalar payload or acceptance gate is
imported here. Geometry-to-simplex and polynomial semantics are separate. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth

open scoped BigOperators
open Exact.Interval Exact.Certificate.FiniteChecks

abbrev Index := Energy.Simplex.SimplexBernstein.SimplexIndex Anchor 6
abbrev Direction := Fin 15 → ℝ

structure Certificate where
  phase : Array (ℚ × Nat × Nat × Nat × Int × Nat)
  rounded : Array (Int × Int × Int)
  tables : Array (Int × Int)
  trig : Array (ℚ × Int × Int)
  deriving Repr,DecidableEq

def coefficientScale : ℕ := 10^14
def tableScale : ℕ := 10^9
def trigScale : ℕ := 10^19
def matrixScale : ℕ := coefficientScale*tableScale
def gamma : ℚ := 1/2500000
def eta : ℚ := 1/100000000

def phaseRow (c : Certificate) (m : Mode) : ℚ × Nat × Nat × Nat × Int × Nat :=
  c.phase[m.val]?.getD (0,0,0,0,0,0)
def midpoint (c : Certificate) (m : Mode) : ℚ := (phaseRow c m).1
def radiusClass (c : Certificate) (m : Mode) : ℕ := (phaseRow c m).2.1
def positiveMask (c : Certificate) (m : Mode) : ℕ := (phaseRow c m).2.2.1
def negativeMask (c : Certificate) (m : Mode) : ℕ := (phaseRow c m).2.2.2.1
def period (c : Certificate) (m : Mode) : ℤ := (phaseRow c m).2.2.2.2.1
def trigIndex (c : Certificate) (m : Mode) : ℕ := (phaseRow c m).2.2.2.2.2

def sign (c : Certificate) (m : Mode) (i : Anchor) : ℤ :=
  (if (positiveMask c m).testBit i.val then 1 else 0) -
    (if (negativeMask c m).testBit i.val then 1 else 0)

def roundRow (c : Certificate) (m : Mode) : Int × Int × Int :=
  c.rounded[m.val]?.getD (0,0,0)
def roundedCos (c : Certificate) (m : Mode) : ℤ := (roundRow c m).1
def roundedSin (c : Certificate) (m : Mode) : ℤ := (roundRow c m).2.1
def remainder (c : Certificate) (m : Mode) : ℤ := (roundRow c m).2.2

def table (c : Certificate) (r p n : ℕ) : ℤ × ℤ := c.tables[r*49+p*7+n]?.getD (0,0)
def trigRow (c : Certificate) (i : ℕ) : ℚ × ℤ × ℤ := c.trig[i]?.getD (0,0,0)

def cosineInterval (c : Certificate) (i : ℕ) : Bounds :=
  ⟨((trigRow c i).2.2-2 : ℚ)/trigScale, ((trigRow c i).2.2+2 : ℚ)/trigScale⟩
def sineInterval (c : Certificate) (i : ℕ) : Bounds :=
  ⟨((trigRow c i).2.1-2 : ℚ)/trigScale, ((trigRow c i).2.1+2 : ℚ)/trigScale⟩

def radiusBounds (r : ℕ) : Bounds :=
  ⟨Exact.Interval.ScalarTrigInterval.piBounds.lo*surplus*r, Exact.Interval.ScalarTrigInterval.piBounds.hi*surplus*r⟩

def phaseTurn (f : FourierCertificate) (m : Mode) (j : Anchor) : ℚ :=
  ∑ i : Anchor, (frequency f m i : ℚ)*
    ((i.val : ℚ)*gapCap-if j.val < i.val then surplus else 0)

def checkPhase (c : Certificate) (f : FourierCertificate) : Bool :=
  decide (c.phase.size = 7381 ∧ c.rounded.size = 7381 ∧ c.tables.size = 147 ∧
    ∀ m : Mode, radiusClass c m < 3 ∧ trigIndex c m < c.trig.size ∧
      midpoint c m = (trigRow c (trigIndex c m)).1 + (period c m : ℚ) ∧
      ∀ j : Anchor, sign c m j = -1 ∨ sign c m j = 0 ∨ sign c m j = 1) &&
  decide (∀ m : Mode, ∀ j : Anchor,
    phaseTurn f m j = midpoint c m + surplus*(radiusClass c m)/2*(sign c m j : ℚ))

def checkTrigRow (row : ℚ × ℤ × ℤ) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn row.1 ((row.2.1-2 : ℚ)/trigScale) ((row.2.1+2 : ℚ)/trigScale) &&
  Exact.Interval.RationalTrig.checkCosTurn row.1 ((row.2.2-2 : ℚ)/trigScale) ((row.2.2+2 : ℚ)/trigScale)

def checkTrig (c : Certificate) : Bool :=
  decide (∀ i : Fin c.trig.size, checkTrigRow (trigRow c i.val) = true)

/-- The signed elementary-symmetric coefficient of p copies of +1 and
n copies of −1. Terms outside the legal binomial range vanish. -/
def signedCoefficient (p n k : ℕ) : ℤ :=
  ∑ j : Fin 7, if j.val ≤ k then
    (-1 : ℤ)^j.val * (Nat.choose n j.val : ℤ) * (Nat.choose p (k-j.val) : ℤ) else 0

def evenCoefficient (p n k : ℕ) : ℚ :=
  if k % 2 = 0 then (-1 : ℚ)^(k/2)*(signedCoefficient p n k : ℚ)/
    ((Nat.factorial k : ℚ)*(Nat.choose 6 k : ℚ)) else 0

def oddCoefficient (p n k : ℕ) : ℚ :=
  if k % 2 = 1 then (-1 : ℚ)^((k-1)/2)*(signedCoefficient p n k : ℚ)/
    ((Nat.factorial k : ℚ)*(Nat.choose 6 k : ℚ)) else 0

def powerExpr : ℕ → Exact.Certificate.FiniteChecks.Expr 1
  | 0 => .rational 1
  | n+1 => .mul (.input 0) (powerExpr n)

def polynomialExpr (a : Fin 7 → ℚ) : Exact.Certificate.FiniteChecks.Expr 1 :=
  ((List.finRange 7).map (fun k => Exact.Certificate.FiniteChecks.Expr.mul (.rational (a k)) (powerExpr k.val))).foldr
    Exact.Certificate.FiniteChecks.Expr.add (.rational 0)

def evenExpr (p n : ℕ) : Exact.Certificate.FiniteChecks.Expr 1 := polynomialExpr (fun k => evenCoefficient p n k.val)
def oddExpr (p n : ℕ) : Exact.Certificate.FiniteChecks.Expr 1 := polynomialExpr (fun k => oddCoefficient p n k.val)

def tableCosInterval (c : Certificate) (r p n : ℕ) : Bounds :=
  ⟨(((table c r p n).1-2 : ℤ) : ℚ)/tableScale,
   (((table c r p n).1+2 : ℤ) : ℚ)/tableScale⟩
def tableSinInterval (c : Certificate) (r p n : ℕ) : Bounds :=
  ⟨(((table c r p n).2-2 : ℤ) : ℚ)/tableScale,
   (((table c r p n).2+2 : ℤ) : ℚ)/tableScale⟩

def checkExprSubset (e : Exact.Certificate.FiniteChecks.Expr 1) (input output : Bounds) : Bool :=
  match e.enclosure (fun _ => input) with
  | none => false
  | some b => decide (Exact.Interval.CheckSubset b output)

def checkTables (c : Certificate) : Bool :=
  decide (∀ r : Fin 3, ∀ p n : Fin 7, p.val+n.val ≤ 6 →
    checkExprSubset (evenExpr p.val n.val) (radiusBounds r.val)
      (tableCosInterval c r.val p.val n.val) = true ∧
    checkExprSubset (oddExpr p.val n.val) (radiusBounds r.val)
      (tableSinInterval c r.val p.val n.val) = true)

def coefficientBounds (f : FourierCertificate) (m : Mode) : Bounds :=
  Upper.QuadraticPair.bounds Upper.QuadraticPair.sqrtTwoBounds (coefficientQ f m)

def boundAbs (b : Bounds) : ℚ := max |b.lo| |b.hi|

def checkRounded (c : Certificate) (f : FourierCertificate) : Bool :=
  (Finset.univ : Finset Mode).checkAll fun m => decide (
    Exact.Interval.CheckSubset
      (Exact.Certificate.FiniteChecks.negHull (Exact.Certificate.FiniteChecks.mulHull (coefficientBounds f m)
        (cosineInterval c (trigIndex c m))))
      ⟨((roundedCos c m-2 : ℤ) : ℚ)/coefficientScale,
       ((roundedCos c m+2 : ℤ) : ℚ)/coefficientScale⟩ ∧
    Exact.Interval.CheckSubset
      (Exact.Certificate.FiniteChecks.mulHull (coefficientBounds f m) (sineInterval c (trigIndex c m)))
      ⟨((roundedSin c m-2 : ℤ) : ℚ)/coefficientScale,
       ((roundedSin c m+2 : ℤ) : ℚ)/coefficientScale⟩ ∧
    0 ≤ remainder c m ∧
    boundAbs (coefficientBounds f m)*(radiusBounds (radiusClass c m)).hi^7/5040 ≤
      ((remainder c m : ℤ) : ℚ)/coefficientScale)

def maxCos (c : Certificate) (r : ℕ) : ℕ :=
  ((List.range 7).flatMap (fun p => (List.range 7).map (fun n => (table c r p n).1.natAbs))).foldl max 0

def maxSin (c : Certificate) (r : ℕ) : ℕ :=
  ((List.range 7).flatMap (fun p => (List.range 7).map (fun n => (table c r p n).2.natAbs))).foldl max 0

def roundingError (c : Certificate) (m : Mode) : ℚ :=
  2*((maxCos c (radiusClass c m) : ℚ)+maxSin c (radiusClass c m)+4+
    (roundedCos c m).natAbs+(roundedSin c m).natAbs)/(matrixScale : ℚ)

def checkBudget (c : Certificate) (f : FourierCertificate) : Bool :=
  decide ((∑ m : Mode, roundingError c m *
    ∑ i : Fin 15, ((frequency f m i.succ : ℤ) : ℚ)^2) ≤ eta) &&
  decide (∀ m : Mode, ∀ p n : Fin 7,
    (table c (radiusClass c m) p.val n.val).1.natAbs ≤ maxCos c (radiusClass c m) ∧
    (table c (radiusClass c m) p.val n.val).2.natAbs ≤ maxSin c (radiusClass c m))

def positiveCount (c : Certificate) (m : Mode) (t : Index) : ℕ :=
  (t.1.val.filter (fun i => sign c m i = 1)).card
def negativeCount (c : Certificate) (m : Mode) (t : Index) : ℕ :=
  (t.1.val.filter (fun i => sign c m i = -1)).card

def coefficientNumerator (c : Certificate) (m : Mode) (t : Index) : ℤ :=
  let p := positiveCount c m t
  let n := negativeCount c m t
  roundedCos c m * (table c (radiusClass c m) p n).1 +
    roundedSin c m * (table c (radiusClass c m) p n).2 - remainder c m*tableScale

def matrixNumerator (c : Certificate) (f : FourierCertificate) (t : Index)
    (i j : Fin 15) : ℤ :=
  ∑ m : Mode, coefficientNumerator c m t * frequency f m i.succ * frequency f m j.succ

def coefficientMatrix (c : Certificate) (f : FourierCertificate) (t : Index) :
    Matrix (Fin 15) (Fin 15) ℚ :=
  fun i j => (matrixNumerator c f t i j : ℚ)/(matrixScale : ℚ)

/-- Check every sixth-order index using the finite type's enumeration. -/
def checkIndices {ι : Type*} [Fintype ι] (test : ι → Bool) : Bool :=
  (Finset.univ : Finset ι).checkAll test

theorem checkIndices_eq_true {ι : Type*} [Fintype ι] {test : ι → Bool} :
    checkIndices test = true ↔ ∀ t, test t = true := by
  simp only [checkIndices, Finset.checkAll_eq_true, Finset.mem_univ, true_implies]

attribute [irreducible] checkIndices

def checkMatrices (c : Certificate) (f : FourierCertificate) : Bool :=
  checkIndices fun t => Exact.Matrix.RationalLDL.check
    (coefficientMatrix c f t-(gamma+eta) • (1 : Matrix (Fin 15) (Fin 15) ℚ))

def check (c : Certificate) (f : FourierCertificate) : Bool :=
  checkPhase c f && checkTrig c && checkTables c && checkRounded c f && checkBudget c f &&
    checkMatrices c f

/-- Cardinality here is a finite-type assertion; completeness does not rely on
matching a list length or on trusting a saved orbit count. -/
theorem index_card : Fintype.card Index = 54264 := by
  rw [Fintype.card_coe, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose]
  norm_num [Anchor, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

end DiskCovering.N25.Lower.Candidate.Sixth
