module

public import DiskCovering.N15.Root.Data
public import DiskCovering.N15.Root.System

@[expose] public section

/-!
Executable certificate checker for the *actual* 148-dimensional root box.
Every computation in this file is over ℚ.  The two successful numerical
checks are deliberately separate from the analytical contraction theorem:
`actual_check` alone is not a theorem that a root exists.
-/
namespace DiskCovering.N15.Root

structure Certificate where
  midpointNumerators : List ℤ
  midpointDenominator : ℕ
  inverseNumerators : Array (Array ℤ)
  inverseDenominator : ℕ
  deriving DecidableEq, Repr

def actual : Certificate :=
  ⟨centerNumerators, centerDenominator, inverseNumerators, inverseDenominator⟩

def Certificate.center (c : Certificate) (i : ℕ) : ℚ :=
  (c.midpointNumerators.getD i 0 : ℚ) / c.midpointDenominator

def Certificate.inverse (c : Certificate) (i j : Fin 148) : ℚ :=
  ((c.inverseNumerators.getD i.val #[]).getD j.val 0 : ℚ) / c.inverseDenominator

def Quadratic.partial (p : Quadratic) (z : ℕ → ℚ) (j : ℕ) : ℚ :=
  (p.linear.map (fun t => if t.2 = j then (t.1 : ℚ) else 0)).sum +
    (p.quadratic.map (fun t =>
      (t.1 : ℚ) * ((if t.2.1 = j then z t.2.2 else 0) +
        (if t.2.2 = j then z t.2.1 else 0)))).sum

/-- Twice the absolute coefficient mass of the quadratic part bounds
Jacobian variation in the sup norm.  It includes both incidences of a
square, and both incidences of a mixed monomial. -/
def Quadratic.curvature (p : Quadratic) : ℚ :=
  2 * (p.quadratic.map (fun t => |(t.1 : ℚ)|)).sum

def Certificate.value (c : Certificate) (i : Fin 148) : ℚ :=
  (polynomials.getD i.val ⟨0, [], []⟩).eval c.center

def Certificate.jacobian (c : Certificate) (i j : Fin 148) : ℚ :=
  (polynomials.getD i.val ⟨0, [], []⟩).partial c.center j.val

def Certificate.residual (c : Certificate) (i : Fin 148) : ℚ :=
  |∑ k : Fin 148, c.inverse i k * c.value k|

def Certificate.linearError (c : Certificate) (i : Fin 148) : ℚ :=
  ∑ j : Fin 148,
    |(if i = j then 1 else 0) -
      ∑ k : Fin 148, c.inverse i k * c.jacobian k j|

def Certificate.curvature (c : Certificate) (i : Fin 148) : ℚ :=
  ∑ k : Fin 148, |c.inverse i k| *
    (polynomials.getD k.val ⟨0, [], []⟩).curvature

def Certificate.checkAt (c : Certificate) (exponent : ℕ) : Bool :=
  let ρ : ℚ := 1 / 10 ^ exponent
  (List.finRange 148).all fun i =>
    decide (c.linearError i + ρ * c.curvature i < 1) &&
    decide (c.residual i + ρ * c.linearError i + ρ ^ 2 * c.curvature i < ρ)

def check (c : Certificate) : Bool :=
  decide (c.midpointNumerators.length = 148) &&
  decide (0 < c.midpointDenominator) &&
  decide (c.inverseNumerators.size = 148) &&
  c.inverseNumerators.all (fun row => decide (row.size = 148)) &&
  decide (0 < c.inverseDenominator) &&
  polynomials.all (Quadratic.check 148) && c.checkAt 60 && c.checkAt 80

def Certificate.RowBounds (c : Certificate) (exponent : ℕ) : Prop :=
  ∀ i : Fin 148,
    c.linearError i + (1 / 10 ^ exponent : ℚ) * c.curvature i < 1 ∧
    c.residual i + (1 / 10 ^ exponent : ℚ) * c.linearError i +
      (1 / 10 ^ exponent : ℚ) ^ 2 * c.curvature i < (1 / 10 ^ exponent : ℚ)

theorem checkAt_sound (c : Certificate) (e : ℕ) (h : c.checkAt e = true) :
    c.RowBounds e := by
  intro i
  have hi := List.all_eq_true.mp h i (by simp)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hi

end DiskCovering.N15.Root
