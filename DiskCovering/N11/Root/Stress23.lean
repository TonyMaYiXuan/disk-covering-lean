module

public import DiskCovering.N11.Root.Gap

@[expose] public section

/-!
The exact fixed 23-by-23 stress problem.  Both the edge orbit map and the
22 retained force rows are concrete; there is no existential choice of an
invertible subsystem.  The saved rational certificate checks this matrix.

This module declares the fixed finite-solve and intermediate assembly interfaces.
It does not assert their proofs or assume them as global axioms.
-/

namespace DiskCovering.N11.Root.RootStress23
open Geometry.Basic (dot)

open Lower.Candidate DiskCovering.N11.Root.RootBalance11
open scoped BigOperators
noncomputable section

abbrev Edge := Lower.Candidate.Edge
abbrev Node := Lower.Candidate.Node

def edgeOrbit : Edge → Fin 23 :=
  (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 8 | 10 => 7 | 11 => 6 | 12 => 5 | 13 => 4 | 14 => 3 | 15 => 2 | 16 => 1 | 17 => 0 | 18 => 9 | 19 => 10 | 20 => 11 | 21 => 9 | 22 => 10 | 23 => 11 | 24 => 12 | 25 => 13 | 26 => 14 | 27 => 12 | 28 => 13 | 29 => 14 | 30 => 15 | 31 => 16 | 32 => 17 | 33 => 15 | 34 => 16 | 35 => 17 | 36 => 18 | 37 => 19 | 38 => 20 | 39 => 18 | 40 => 19 | 41 => 20 | 42 => 21 | 43 => 22 | _ => 22)

def vertexMirror : Node → Node :=
  (fun i => match i.val with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 2 | 7 => 1 | 8 => 0 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 13 | 13 => 12 | 14 => 15 | 15 => 14 | 16 => 17 | 17 => 16 | 18 => 19 | 19 => 18 | 20 => 21 | 21 => 20 | 22 => 23 | 23 => 22 | 24 => 25 | 25 => 24 | 26 => 27 | 27 => 26 | _ => 28)

def weights (u : Fin 23 → ℝ) (e : Edge) : ℝ := u (edgeOrbit e)
def basisWeights (k : Fin 23) (e : Edge) : ℝ := if edgeOrbit e = k then 1 else 0

/-- The first four rows are anchor tangents, then the two retained axial
forces, then both coordinates at each of the eight paired free vertices. -/
def rowVertex : Fin 22 → Node :=
  (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 11 | 5 => 28 | 6 => 12 | 7 => 12 | 8 => 14 | 9 => 14 | 10 => 16 | 11 => 16 | 12 => 18 | 13 => 18 | 14 => 20 | 15 => 20 | 16 => 22 | 17 => 22 | 18 => 24 | 19 => 24 | 20 => 26 | _ => 26)

def rowComponent : Fin 22 → Fin 3 :=
  (fun i => match i.val with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 1 | 12 => 0 | 13 => 1 | 14 => 0 | 15 => 1 | 16 => 0 | 17 => 1 | 18 => 0 | 19 => 1 | 20 => 0 | _ => 1)

def rowValue (row : Fin 22) (force : Node → Point) : ℝ :=
  let v := rowVertex row
  if rowComponent row = 0 then (force v).1
  else if rowComponent row = 1 then (force v).2
  else dot (force v) (quarterTurn (DiskCovering.N11.Root.RootJet11.scalarSourceNodes v))

def matrix : Matrix (Fin 23) (Fin 23) ℝ := fun i k =>
  if hi : i.val < 22 then
    rowValue ⟨i.val,hi⟩ (DiskCovering.N11.Root.RootAdapter11.force (basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes)
  else ∑ e : Edge, basisWeights k e

def rhs (i : Fin 23) : ℝ := if i = 22 then 1 else 0

/-- The actual A2 matrix certificate must prove exactly this fixed solve,
the existing proposal error, and positive edge weights.  No nonlinear solve
or new KKT point appears in the target. -/
def ActualSolveGoal : Prop :=
  ∃ u : Fin 23 → ℝ,
    (∀ i, ∑ k, matrix i k*u k = rhs i) ∧
    (∀ e, |weights u e-Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e| ≤ 1/10^35) ∧
    (∀ e, 0 < weights u e)

/-- The two omitted force rows are recovered from the two proportional
contact Jets. RootAssembly11.balanceBridge_of_matrixRows supplies this bridge
from its explicit finite MatrixRowsGoal. -/
def BalanceBridgeGoal : Prop :=
  DiskCovering.N11.Root.RootJet11.DualClosureGoal → ∀ u : Fin 23 → ℝ,
    (∀ i, ∑ k, matrix i k*u k = rhs i) →
    (∑ e, weights u e = 1) ∧
    (∀ v, v ∉ anchorSet →
      DiskCovering.N11.Root.RootAdapter11.force (weights u) DiskCovering.N11.Root.RootJet11.scalarSourceNodes v = (0,0)) ∧
    (∀ i, dot (DiskCovering.N11.Root.RootAdapter11.force (weights u) DiskCovering.N11.Root.RootJet11.scalarSourceNodes (anchorNode i))
      (quarterTurn (DiskCovering.N11.Root.RootJet11.scalarSourceNodes (anchorNode i))) = 0)

end
end DiskCovering.N11.Root.RootStress23
