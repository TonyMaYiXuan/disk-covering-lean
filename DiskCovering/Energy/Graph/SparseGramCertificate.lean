module

public import DiskCovering.Energy.Graph.GramAffineBound

@[expose] public section

/-!
# Lossless sparse inputs and a pure rational factor generator

The original row order, rational multipliers and packed off-diagonal convention
are retained.  A factor generator is not trusted: `checkInput` checks the exact
identity between its output and the matrix assembled from these original rows.
The private vertices are removed in reverse order, followed by an anchor LDL.

Bounds checks reject invalid indices; no index is reduced modulo the dimension.
`getD` defaults are used only by total computational functions.  All lengths
and source indices are checked before their result is accepted.
-/

namespace DiskCovering.Energy.Graph.Exact.SparseGram

open scoped BigOperators
open DiskCovering.Energy.Graph.GramAffineBound

structure PackedRow where
  kind : String
  gram : Array (Nat × Nat × ℚ)
  phase : Array (Nat × ℚ)
  rhs : ℚ
  deriving DecidableEq

def PackedRow.wellFormed (r : PackedRow) (n b : ℕ) : Bool :=
  r.gram.all (fun t => decide (t.1 < n ∧ t.2.1 < n ∧ t.1 ≤ t.2.1)) &&
    r.phase.all (fun t => decide (t.1 < b))

/-- A packed off-diagonal entry contributes half its value to each symmetric
matrix entry.  Duplicate entries, if present, are summed exactly.
-/
def PackedRow.gramCoefficient (r : PackedRow) (i j : ℕ) : ℚ :=
  (r.gram.toList.map fun t =>
    if i = t.1 ∧ j = t.2.1 then
      if t.1 = t.2.1 then t.2.2 else t.2.2 / 2
    else if i = t.2.1 ∧ j = t.1 then t.2.2 / 2 else 0).sum

def PackedRow.phaseCoefficient (r : PackedRow) (i : ℕ) : ℚ :=
  (r.phase.toList.map fun t => if i = t.1 then t.2 else 0).sum

def PackedRow.toRow (r : PackedRow) (n b : ℕ) : Row n b where
  kind := r.kind
  coefficient := Sum.elim
    (fun ij => r.gramCoefficient ij.1.val ij.2.val)
    (fun i => r.phaseCoefficient i.val)
  rhs := r.rhs

def PackedRow.zero : PackedRow := ⟨"zero", #[], #[], 0⟩

/-- Exact sparse necessary system and its rational dual witness.
Source labels and geometric face tables belong in the consuming instance. -/
structure Input where
  n : Nat
  b : Nat
  leRows : Array PackedRow
  eqRows : Array PackedRow
  leMultipliers : Array ℚ
  eqMultipliers : Array ℚ
  objective : PackedRow
  constant : ℚ
  ridge : ℚ
  bound : ℚ
  deriving DecidableEq

namespace Input

def problem (d : Input) : Problem d.n d.b d.leRows.size d.eqRows.size where
  leRow := fun k => d.leRows[k.val].toRow d.n d.b
  eqRow := fun k => d.eqRows[k.val].toRow d.n d.b

def matrix (d : Input) (i j : Fin d.n) : ℚ :=
  (∑ k : Fin d.leRows.size,
    d.leMultipliers.getD k.val 0 * d.leRows[k.val].gramCoefficient i.val j.val) +
  (∑ k : Fin d.eqRows.size,
    d.eqMultipliers.getD k.val 0 * d.eqRows[k.val].gramCoefficient i.val j.val) -
  d.objective.gramCoefficient i.val j.val +
  d.ridge * (if i = j then 1 else 0)

def wellFormed (d : Input) : Bool :=
  decide (d.b ≤ d.n ∧ d.leMultipliers.size = d.leRows.size ∧
    d.eqMultipliers.size = d.eqRows.size) &&
  d.leRows.all (fun r => r.wellFormed d.n d.b) &&
  d.eqRows.all (fun r => r.wellFormed d.n d.b) &&
  d.objective.wellFormed d.n d.b

end Input

/-- Working rational matrix; dimensions are fixed by the generating call. -/
abbrev RationalMatrix := Array (Array ℚ)

def matrixAt (M : RationalMatrix) (i j : Nat) : ℚ :=
  (M.getD i #[]).getD j 0

structure EliminationResult where
  remainder : RationalMatrix
  factors : Array (Array ℚ)
  pivots : Array ℚ

/-- One exact complete-square step.  The zero-pivot branch is total; a nonzero
residual row at such a pivot will fail the final coefficient identity.
-/
def eliminateVertex (n k : Nat) (s : EliminationResult) : EliminationResult :=
  let d := matrixAt s.remainder k k
  let row := (Array.range n).map fun i =>
    if i = k then 1 else matrixAt s.remainder i k / d
  let next := (Array.range n).map fun i =>
    (Array.range n).map fun j => matrixAt s.remainder i j -
      d * row.getD i 0 * row.getD j 0
  ⟨next, s.factors.push row, s.pivots.push d⟩

/-- Remove all private vertices before factoring the remaining anchor matrix.
The order uses genuine original indices and never wraps an out-of-range index.
-/
def factorInput (d : Input) : EliminationResult :=
  let initial : EliminationResult :=
    ⟨Array.ofFn (fun i : Fin d.n => Array.ofFn (fun j : Fin d.n => d.matrix i j)),
      #[], #[]⟩
  let privateOrder := ((List.range d.n).drop d.b).reverse
  let anchorOrder := List.range d.b
  (privateOrder ++ anchorOrder).foldl (fun s k => eliminateVertex d.n k s) initial

/-- Hold the computed arrays once before constructing accessor functions.
The generator is untrusted: the complete factor identity is checked below. -/
def gram (n : Nat) (s : EliminationResult) : DiskCovering.Energy.Graph.GramDomination.Certificate n n where
  factor := fun k i => (s.factors.getD k.val #[]).getD i.val 0
  pivot := fun k => s.pivots.getD k.val 0

def Input.dual (d : Input) (s : EliminationResult) :
    DualCertificate d.n d.b d.leRows.size d.eqRows.size d.n where
  leMultiplier := fun k => d.leMultipliers.getD k.val 0
  eqMultiplier := fun k => d.eqMultipliers.getD k.val 0
  objective := d.objective.toRow d.n d.b
  constant := d.constant
  ridge := d.ridge
  bound := d.bound
  gram := gram d.n s

theorem Input.dual_matrix (d : Input) (s : EliminationResult) :
    (d.dual s).matrix d.problem = d.matrix := by
  funext i j
  rfl

/-- Additional original-network conditions that justify calling the private
factors positive stars.  The PSD soundness theorem also checks their complete
full-matrix identity independently of these conditions.
-/
def Input.positivePrivateStars (d : Input) : Bool :=
  decide (∀ i : Fin d.n, d.b ≤ i.val →
    (∀ j : Fin d.n, j ≠ i → d.matrix i j ≤ 0) ∧
      0 < ∑ j : Fin d.n, d.matrix i j)

def checkInput (d : Input) : Bool :=
  let s := factorInput d
  let c := d.dual s
  d.wellFormed && d.positivePrivateStars && c.check d.problem

theorem checkInput_dual (d : Input) (hd : checkInput d = true) :
    (d.dual (factorInput d)).check d.problem = true := by
  have h : (d.wellFormed && d.positivePrivateStars) = true ∧
      (d.dual (factorInput d)).check d.problem = true := by
    simpa only [checkInput, Bool.and_eq_true] using hd
  exact h.2

/-- Public per-input semantic result, with every original necessary row exposed
as a premise for the geometric provider to discharge.
-/
theorem checkInput_sound (d : Input) (hd : checkInput d = true)
    (x y : Fin d.n → ℝ) (phase : Fin d.b → ℝ)
    (hle : ∀ k, (d.problem.leRow k).eval (coordinates x y phase) ≤
      (d.problem.leRow k).rhs)
    (heq : ∀ k, (d.problem.eqRow k).eval (coordinates x y phase) =
      (d.problem.eqRow k).rhs)
    (hnorm : ∀ i, (x i)^2 + (y i)^2 ≤ 1) :
    (d.objective.toRow d.n d.b).eval (coordinates x y phase) +
      (d.constant : ℝ) ≤ (d.bound : ℝ) :=
  (d.dual (factorInput d)).check_sound d.problem
    (checkInput_dual d hd) x y phase hle heq hnorm

/-- Lossless sharing of repeated original rows.  All indices are checked before
the assembled mathematical input can be accepted.  The `base` row arrays must
be empty, so no unconsumed second row list is hidden in the record.
-/
structure SourceInput where
  base : Input
  leIndices : Array Nat
  eqIndices : Array Nat

def SourceInput.assemble (s : SourceInput) (pool : Array PackedRow) : Input :=
  { s.base with
    leRows := s.leIndices.map (fun i => pool.getD i PackedRow.zero)
    eqRows := s.eqIndices.map (fun i => pool.getD i PackedRow.zero) }

def SourceInput.check (s : SourceInput) (pool : Array PackedRow) : Bool :=
  decide (s.base.leRows.size = 0 ∧ s.base.eqRows.size = 0) &&
    s.leIndices.all (fun i => decide (i < pool.size)) &&
    s.eqIndices.all (fun i => decide (i < pool.size)) &&
    checkInput (s.assemble pool)

theorem SourceInput.check_input (s : SourceInput) (pool : Array PackedRow)
    (hs : s.check pool = true) : checkInput (s.assemble pool) = true := by
  have h : (decide (s.base.leRows.size = 0 ∧ s.base.eqRows.size = 0) &&
      s.leIndices.all (fun i => decide (i < pool.size)) &&
      s.eqIndices.all (fun i => decide (i < pool.size))) = true ∧
      checkInput (s.assemble pool) = true := by
    simpa only [SourceInput.check, Bool.and_eq_true] using hs
  exact h.2

end DiskCovering.Energy.Graph.Exact.SparseGram
