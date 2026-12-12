module

public import DiskCovering.N19.Lower.Residual.GramDual
public import DiskCovering.N19.Lower.Residual.CapacityLine

@[expose] public section

/-! Finite input representation for the original nine-vector half model.
Vector order: (e₀, e₁, u, w, z, v, p, q, t).  The last three vectors are
support centers, and the three free variables are their capacities.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfInput

open DiskCovering.N19.Lower.Residual.Hexagon.GramDual
open scoped BigOperators

abbrev GramEntry := (Fin 9 × Fin 9) × ℚ

/-- Sparse entries are already symmetrized: an original off-diagonal
coefficient is divided equally between its two ordered matrix entries. -/
def sparseForm (g : List GramEntry) (f : Fin 3 → ℚ) : Form 9 3 where
  gram i j := (g.map fun e => if e.1 = (i, j) then e.2 else 0).sum
  free := f

structure Row where
  form : Form 9 3
  rhs : ℚ
  deriving DecidableEq

def sparseRow (g : List GramEntry) (rhs : ℚ) : Row :=
  ⟨sparseForm g (fun _ => 0), rhs⟩

def capacityRow (j : Fin 3) (line : CapacityLine) : Row :=
  ⟨sparseForm [((⟨6 + j.val, by omega⟩, ⟨6 + j.val, by omega⟩), -line.slope)]
    (fun i => if i = j then 1 else 0), line.intercept⟩

/-- The same 45 source lines are used for each of the three support centers. -/
def capacityRows (lines : Array CapacityLine) : Array Row :=
  (lines.map (capacityRow 0)) ++ (lines.map (capacityRow 1)) ++
    (lines.map (capacityRow 2))

structure Rows where
  leRows : Array Row
  eqRows : Array Row
  deriving DecidableEq

def capacityObjective : Form 9 3 where
  gram _ _ := 0
  free _ := -1

def zeroObjective : Form 9 3 where
  gram _ _ := 0
  free _ := 0

def Rows.problem (rows : Rows) (objective : Form 9 3) :
    Problem 9 3 rows.leRows.size rows.eqRows.size where
  objective := objective
  leRow i := (rows.leRows[i]).form
  leRhs i := (rows.leRows[i]).rhs
  eqRow i := (rows.eqRows[i]).form
  eqRhs i := (rows.eqRows[i]).rhs

theorem capacityObjective_eval (v : Fin 9 → Point) (z : Fin 3 → ℝ) :
    -capacityObjective.eval v z = ∑ j, z j := by
  simp [capacityObjective, GramDual.Form.eval, Finset.sum_neg_distrib]

theorem zeroObjective_eval (v : Fin 9 → Point) (z : Fin 3 → ℝ) :
    zeroObjective.eval v z = 0 := by
  simp [zeroObjective, GramDual.Form.eval]

inductive Kind where
  | bound
  | infeasible
  deriving DecidableEq

def Kind.objective : Kind → Form 9 3
  | .bound => capacityObjective
  | .infeasible => zeroObjective

/-- Original box and role identifiers remain attached to every dual. -/
structure Input where
  leaf : Fin 217
  role : Fin 3
  boxLower : Fin 3 → ℚ
  boxUpper : Fin 3 → ℚ
  kind : Kind
  rows : Rows
  certificate : Certificate 9 rows.leRows.size rows.eqRows.size

def Input.problem (input : Input) := input.rows.problem input.kind.objective

def Input.check (input : Input) : Bool :=
  DiskCovering.N19.Lower.Residual.Hexagon.GramDual.check input.problem input.certificate &&
    match input.kind with
    | .bound => true
    | .infeasible => decide (input.certificate.upper < 0)

theorem Input.dual_checked (input : Input) (hc : input.check = true) :
    DiskCovering.N19.Lower.Residual.Hexagon.GramDual.check input.problem input.certificate = true := by
  exact (Bool.and_eq_true_iff.mp hc).1

/-- The theorem exported by each of the 625 actual bound certificates. -/
theorem Input.bound (input : Input) (hc : input.check = true)
    (hk : input.kind = .bound) (v : Fin 9 → Point) (z : Fin 3 → ℝ)
    (hfeasible : Feasible input.problem v z) :
    (∑ j, z j) ≤ (input.certificate.upper : ℝ) := by
  have h := DiskCovering.N19.Lower.Residual.Hexagon.GramDual.sound input.problem input.certificate
    (input.dual_checked hc) v z hfeasible
  have ho : input.problem.objective = capacityObjective := by
    simp [Input.problem, Rows.problem, hk, Kind.objective]
  rw [ho, capacityObjective_eval] at h
  exact h

/-- The theorem exported by each of the two actual infeasibility duals. -/
theorem Input.infeasible (input : Input) (hc : input.check = true)
    (hk : input.kind = .infeasible) (v : Fin 9 → Point) (z : Fin 3 → ℝ) :
    ¬ Feasible input.problem v z := by
  have hneg : input.certificate.upper < 0 := by
    have h := (Bool.and_eq_true_iff.mp hc).2
    simpa [hk] using h
  have ho : ∀ v z, input.problem.objective.eval v z = 0 := by
    intro v z
    simp [Input.problem, Rows.problem, hk, Kind.objective, zeroObjective_eval]
  exact DiskCovering.N19.Lower.Residual.Hexagon.GramDual.infeasible input.problem input.certificate
    (input.dual_checked hc) ho hneg v z

/-- Continuous realization is stated outside `Input` and the finite
checker.  For the original actual half geometries, `HalfRealization.build_sound`
and `HalfGeometryData.feasible` provide this bridge, and `HalfActual`
consumes it on the original source roles. -/
def RealizationGoal (input : Input) (admissible :
    (Fin 9 → Point) → (Fin 3 → ℝ) → Prop) : Prop :=
  ∀ v z, admissible v z → Feasible input.problem v z

end DiskCovering.N19.Lower.Residual.Hexagon.HalfInput
