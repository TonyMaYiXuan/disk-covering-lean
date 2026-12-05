module

public import DiskCovering.N11.Root.RootStress23
public import DiskCovering.N11.Root.RootVirtualWork
public import DiskCovering.N11.Root.RootSourceAngles

@[expose] public section

/-!
Root endpoint definitionally equal to the public
DiskCovering.N11.Compressed.RootTask, without an import cycle into the final entry. The only additional structural obligation is the
finite matrix-to-symmetry-row identity stated explicitly below.
-/
namespace DiskCovering.N11.RootFinish11

open scoped BigOperators
open Candidate RootBalance11 RootJet11 RootStress23 RootVirtualWork11
noncomputable section

abbrev Node := Candidate.Node
abbrev Edge := Candidate.Edge
abbrev Anchor := Candidate.Anchor
abbrev Angle := Candidate.Angle

/-- This is a finite linear/index identity for the literal matrix, orbit map
and mirrored source nodes. It has no nonlinear or interval premise. -/
def MatrixRowsGoal : Prop := ∀ u : Fin 23 → ℝ,
  (∀ i, ∑ k, RootStress23.matrix i k*u k = RootStress23.rhs i) →
  (∑ e, RootStress23.weights u e = 1) ∧
  (∀ v : Node, v ∉ anchorSet → v ≠ 9 → v ≠ 10 →
    RootAdapter11.force (RootStress23.weights u) scalarSourceNodes v = (0,0)) ∧
  (∀ i : Anchor,
    DiskCovering.dot (RootAdapter11.force (RootStress23.weights u) scalarSourceNodes (anchorNode i))
      (quarterTurn (scalarSourceNodes (anchorNode i))) = 0) ∧
  (RootAdapter11.force (RootStress23.weights u) scalarSourceNodes 9).2 = 0 ∧
  (RootAdapter11.force (RootStress23.weights u) scalarSourceNodes 10).2 = 0

theorem balanceBridge_of_matrixRows (hmatrix : MatrixRowsGoal) : BalanceBridgeGoal := by
  intro hG u hsolve
  obtain ⟨hs,hfree,htan,h9y,h10y⟩ := hmatrix u hsolve
  obtain ⟨h9,h10⟩ := recover_omitted_forces hG (RootStress23.weights u)
    hfree htan h9y h10y
  refine ⟨hs,?_,htan⟩
  intro v hv
  by_cases h9v : v = 9
  · simpa only [h9v] using h9
  by_cases h10v : v = 10
  · simpa only [h10v] using h10
  exact hfree v hv h9v h10v

def nextAnchor : Anchor → Anchor := ![1,2,3,4,5,6,7,8,0]
def gapCenter : Anchor → Node := ![12,14,16,18,19,17,15,13,10]
def gapLeftEdge : Anchor → Edge := ![1,3,5,7,9,11,13,15,17]
def gapRightEdge : Anchor → Edge := ![2,4,6,8,10,12,14,16,0]

theorem gapLeftEdge_binding (i : Anchor) :
    edges (gapLeftEdge i) = (anchorNode i,gapCenter i) := by
  fin_cases i <;> rfl

theorem gapRightEdge_binding (i : Anchor) :
    edges (gapRightEdge i) = (anchorNode (nextAnchor i),gapCenter i) := by
  fin_cases i <;> rfl

theorem cyclicGap_cos (θ : Angle) (i : Anchor) :
    Real.cos (RootFacts11.cyclicGap θ i) =
      DiskCovering.dot (circlePoint θ i) (circlePoint θ (nextAnchor i)) := by
  fin_cases i <;>
    simp [RootFacts11.cyclicGap,nextAnchor,circlePoint,DiskCovering.dot,
      Real.cos_sub,Real.cos_add] <;> ring

/-- The nine source gaps use the same cosine check and two exact rods each.
No new table of nine inverse-trigonometric intervals is required. -/
theorem actual_gap_bounds (hG : DualClosureGoal)
    (hangle : RootGap11.SourceAngleGeometryGoal) (i : Anchor) :
    0 ≤ RootFacts11.cyclicGap RootGap11.sourceAngle i ∧
      RootFacts11.cyclicGap RootGap11.sourceAngle i ≤ (CandidateInput.gapCap : ℝ) := by
  have hl := source_rods_squared hG (gapLeftEdge i)
  have hr := source_rods_squared hG (gapRightEdge i)
  rw [gapLeftEdge_binding] at hl
  rw [gapRightEdge_binding] at hr
  have hc : Real.cos (RootFacts11.cyclicGap RootGap11.sourceAngle i) =
      DiskCovering.dot (scalarSourceNodes (anchorNode i))
        (scalarSourceNodes (anchorNode (nextAnchor i))) := by
    rw [hangle.1 i,hangle.1 (nextAnchor i)]
    exact cyclicGap_cos RootGap11.sourceAngle i
  exact ⟨(hangle.2 i).1,
    (RootGap11.gap_lt_cap_of_common_center
      (scalarSourceNodes (anchorNode i)) (scalarSourceNodes (anchorNode (nextAnchor i)))
      (scalarSourceNodes (gapCenter i)) (RootFacts11.cyclicGap RootGap11.sourceAngle i)
      (source_anchor_norm hG i) (source_anchor_norm hG (nextAnchor i))
      hl.le hr.le hc (hangle.2 i)).le⟩

/-- The final root output is the exact public RootTask: scalar closure and
one RootFacts value for the same existing algebraic radius/shape.
No further integration or 110-variable KKT work item is needed. -/
theorem root_task_of_parts (hG : DualClosureGoal) (hsolve : ActualSolveGoal)
    (hmatrix : MatrixRowsGoal) :
    candidateParameters.closure = 0 ∧ Nonempty RootFacts11.RootFacts := by
  have hangle := RootSourceAngles11.sourceAngleGeometry
  obtain ⟨u,hM,hclose,hpos⟩ := hsolve
  obtain ⟨hs,hfree,htan⟩ := balanceBridge_of_matrixRows hmatrix hG u hM
  refine ⟨scalar_closure_of_dual_closure hG,?_⟩
  exact ⟨RootAdapter11.assembleWithoutKKT (RootStress23.weights u)
    RootGap11.sourceAngle scalarSourceNodes hpos hs hclose hangle.1
    (actual_gap_bounds hG hangle) hfree (source_rods_squared hG) htan⟩


end
end DiskCovering.N11.RootFinish11
