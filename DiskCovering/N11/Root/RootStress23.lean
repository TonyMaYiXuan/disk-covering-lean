module

public import DiskCovering.N11.Root.RootGap

@[expose] public section

/-!
The exact fixed 23-by-23 stress problem.  Both the edge orbit map and the
22 retained force rows are concrete; there is no existential choice of an
invertible subsystem.  The saved rational certificate checks this matrix.

This module declares the fixed finite-solve and intermediate assembly interfaces.
It does not assert their proofs or assume them as global axioms.
-/

namespace DiskCovering.N11.RootStress23

open Candidate RootBalance11
open scoped BigOperators
noncomputable section

abbrev Edge := Candidate.Edge
abbrev Node := Candidate.Node

def edgeOrbit : Edge → Fin 23 :=
  ![0,1,2,3,4,5,6,7,8,8,7,6,5,4,3,2,1,0,
    9,10,11,9,10,11,12,13,14,12,13,14,
    15,16,17,15,16,17,18,19,20,18,19,20,21,22,22]

def vertexMirror : Node → Node :=
  ![8,7,6,5,4,3,2,1,0,9,10,11,13,12,15,14,17,16,19,18,
    21,20,23,22,25,24,27,26,28]

def weights (u : Fin 23 → ℝ) (e : Edge) : ℝ := u (edgeOrbit e)
def basisWeights (k : Fin 23) (e : Edge) : ℝ := if edgeOrbit e = k then 1 else 0

/-- The first four rows are anchor tangents, then the two retained axial
forces, then both coordinates at each of the eight paired free vertices. -/
def rowVertex : Fin 22 → Node :=
  ![0,1,2,3,11,28,12,12,14,14,16,16,18,18,20,20,22,22,24,24,26,26]

def rowComponent : Fin 22 → Fin 3 :=
  ![2,2,2,2,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]

def rowValue (row : Fin 22) (force : Node → Point) : ℝ :=
  let v := rowVertex row
  if rowComponent row = 0 then (force v).1
  else if rowComponent row = 1 then (force v).2
  else dot (force v) (quarterTurn (RootJet11.scalarSourceNodes v))

def matrix : Matrix (Fin 23) (Fin 23) ℝ := fun i k =>
  if hi : i.val < 22 then
    rowValue ⟨i.val,hi⟩ (RootAdapter11.force (basisWeights k) RootJet11.scalarSourceNodes)
  else ∑ e : Edge, basisWeights k e

def rhs (i : Fin 23) : ℝ := if i = 22 then 1 else 0

/-- The actual A2 matrix certificate must prove exactly this fixed solve,
the existing proposal error, and positive edge weights.  No nonlinear solve
or new KKT point appears in the target. -/
def ActualSolveGoal : Prop :=
  ∃ u : Fin 23 → ℝ,
    (∀ i, ∑ k, matrix i k*u k = rhs i) ∧
    (∀ e, |weights u e-CandidateResponse11.weights CandidateResponse11.actual e| ≤ 1/10^35) ∧
    (∀ e, 0 < weights u e)

/-- The two omitted force rows are recovered from the two proportional
contact Jets. RootFinish11.balanceBridge_of_matrixRows supplies this bridge
from its explicit finite MatrixRowsGoal. -/
def BalanceBridgeGoal : Prop :=
  RootJet11.DualClosureGoal → ∀ u : Fin 23 → ℝ,
    (∀ i, ∑ k, matrix i k*u k = rhs i) →
    (∑ e, weights u e = 1) ∧
    (∀ v, v ∉ anchorSet →
      RootAdapter11.force (weights u) RootJet11.scalarSourceNodes v = (0,0)) ∧
    (∀ i, dot (RootAdapter11.force (weights u) RootJet11.scalarSourceNodes (anchorNode i))
      (quarterTurn (RootJet11.scalarSourceNodes (anchorNode i))) = 0)

end
end DiskCovering.N11.RootStress23
