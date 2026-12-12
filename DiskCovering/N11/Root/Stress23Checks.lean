module

public import DiskCovering.N11.Root.Stress23FiniteDefs

@[expose] public section

/-!
The remaining stress obligations are finite rational/index propositions.
The semantic proof takes these premises explicitly and binds the original
real matrix; this record asserts no continuous geometric facts.
-/
set_option maxHeartbeats 800000
namespace DiskCovering.N11.Root.RootStress23Actual11
open Lower.Candidate DiskCovering.N11.Root.RootJet11 DiskCovering.N11.Root.RootStress23 DiskCovering.N11.Root.RootFinish11 DiskCovering.N11.Root.RootAdapter11 DiskCovering.N11.Root.RootBalance11

structure Checks : Prop where
  ySqrtCheck : sqrtCheck yInputBox yBox
  eDenominatorPositive : 0 < eDenominatorBox.lo
  eComputedSubset : Exact.Interval.CheckSubset eComputedBox eBox
  fSqrtCheck : sqrtCheck fInputBox fBox
  xShapeRatioDataCheck_true : xShapeRatioDataCheck = true
  bShapeRatioDataCheck_true : bShapeRatioDataCheck = true
  rShapeRatioDataCheck_true : rShapeRatioDataCheck = true
  q0DenPositive : 0 < q0DenBox.lo
  q1DenPositive : 0 < q1DenBox.lo
  q2DenPositive : 0 < q2DenBox.lo
  q3HeightPositive : 0 < q3Box.y.lo
  normalizedTableCheck_true : normalizedTableCheck
  sourceIntervalArrayDimensions : DiskCovering.N11.Root.RootStress23Data11.shapeIntervals.size = 3 ∧
        DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals.size = 29 ∧
        (∀ v : Node, (DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals[v.val]!).size = 2)
  matrixPerturbationCheck_true : matrixPerturbationCheck
  sourceMatrixDataDimensions : DiskCovering.N11.Root.RootStress23Data11.matrixCenter.size = 23 ∧
        DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner.size = 23 ∧
        (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.matrixCenter[i.val]!).size = 23) ∧
        (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner[i.val]!).size = 23) ∧
        DiskCovering.N11.Root.RootStress23Data11.untrustedWeightProposal.size = 23 ∧
        DiskCovering.N11.Root.RootStress23Data11.rhs.size = 23
  stressRationalChecks_true : stressRationalChecks
  shapeRPositive : 0 < shapeR.lo
  proposalMagnitudeCheck_true : ∀ k : Fin 23, |proposalQ k| < 1
  responseBudget : ∀ e : Edge,
    |proposalQ (DiskCovering.N11.Root.RootStress23.edgeOrbit e) - responseWeightQ e| +
      (1 : ℚ)/10^45 ≤ (1 : ℚ)/10^35


/-- Finite conditions are indexed so each accepted batch can be evaluated
and cached separately. The index does not replace any arithmetic predicate. -/
abbrev CheckIndex := Fin 19

def condition : CheckIndex → Prop
  | ⟨0, _⟩ => sqrtCheck yInputBox yBox
  | ⟨1, _⟩ => 0 < eDenominatorBox.lo
  | ⟨2, _⟩ => Exact.Interval.CheckSubset eComputedBox eBox
  | ⟨3, _⟩ => sqrtCheck fInputBox fBox
  | ⟨4, _⟩ => xShapeRatioDataCheck = true
  | ⟨5, _⟩ => bShapeRatioDataCheck = true
  | ⟨6, _⟩ => rShapeRatioDataCheck = true
  | ⟨7, _⟩ => 0 < q0DenBox.lo
  | ⟨8, _⟩ => 0 < q1DenBox.lo
  | ⟨9, _⟩ => 0 < q2DenBox.lo
  | ⟨10, _⟩ => 0 < q3Box.y.lo
  | ⟨11, _⟩ => normalizedTableCheck
  | ⟨12, _⟩ => DiskCovering.N11.Root.RootStress23Data11.shapeIntervals.size = 3 ∧
        DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals.size = 29 ∧
        (∀ v : Node, (DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals[v.val]!).size = 2)
  | ⟨13, _⟩ => matrixPerturbationCheckSparse
  | ⟨14, _⟩ => DiskCovering.N11.Root.RootStress23Data11.matrixCenter.size = 23 ∧
        DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner.size = 23 ∧
        (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.matrixCenter[i.val]!).size = 23) ∧
        (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner[i.val]!).size = 23) ∧
        DiskCovering.N11.Root.RootStress23Data11.untrustedWeightProposal.size = 23 ∧
        DiskCovering.N11.Root.RootStress23Data11.rhs.size = 23
  | ⟨15, _⟩ => stressRationalChecks
  | ⟨16, _⟩ => 0 < shapeR.lo
  | ⟨17, _⟩ => ∀ k : Fin 23, |proposalQ k| < 1
  | ⟨18, _⟩ => ∀ e : Edge,
    |proposalQ (DiskCovering.N11.Root.RootStress23.edgeOrbit e) - responseWeightQ e| +
      (1 : ℚ)/10^45 ≤ (1 : ℚ)/10^35
  | ⟨k + 19, hk⟩ => by omega

/-- Select one decidable condition directly. Nested strict `Fin.cases` would
execute discarded earlier gates, including the full matrix test. -/
instance conditionDecidable (i : CheckIndex) : Decidable (condition i) :=
  match i with
  | ⟨0, _⟩ => by
    change Decidable (sqrtCheck yInputBox yBox)
    infer_instance
  | ⟨1, _⟩ => by
    change Decidable (0 < eDenominatorBox.lo)
    infer_instance
  | ⟨2, _⟩ => by
    change Decidable (Exact.Interval.CheckSubset eComputedBox eBox)
    infer_instance
  | ⟨3, _⟩ => by
    change Decidable (sqrtCheck fInputBox fBox)
    infer_instance
  | ⟨4, _⟩ => by
    change Decidable (xShapeRatioDataCheck = true)
    infer_instance
  | ⟨5, _⟩ => by
    change Decidable (bShapeRatioDataCheck = true)
    infer_instance
  | ⟨6, _⟩ => by
    change Decidable (rShapeRatioDataCheck = true)
    infer_instance
  | ⟨7, _⟩ => by
    change Decidable (0 < q0DenBox.lo)
    infer_instance
  | ⟨8, _⟩ => by
    change Decidable (0 < q1DenBox.lo)
    infer_instance
  | ⟨9, _⟩ => by
    change Decidable (0 < q2DenBox.lo)
    infer_instance
  | ⟨10, _⟩ => by
    change Decidable (0 < q3Box.y.lo)
    infer_instance
  | ⟨11, _⟩ => by
    change Decidable (normalizedTableCheck)
    unfold normalizedTableCheck
    infer_instance
  | ⟨12, _⟩ => by
    change Decidable (DiskCovering.N11.Root.RootStress23Data11.shapeIntervals.size = 3 ∧
        DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals.size = 29 ∧
        (∀ v : Node, (DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals[v.val]!).size = 2))
    infer_instance
  | ⟨13, _⟩ => by
    change Decidable (matrixPerturbationCheckSparse)
    unfold matrixPerturbationCheckSparse
    infer_instance
  | ⟨14, _⟩ => by
    change Decidable (DiskCovering.N11.Root.RootStress23Data11.matrixCenter.size = 23 ∧
        DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner.size = 23 ∧
        (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.matrixCenter[i.val]!).size = 23) ∧
        (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner[i.val]!).size = 23) ∧
        DiskCovering.N11.Root.RootStress23Data11.untrustedWeightProposal.size = 23 ∧
        DiskCovering.N11.Root.RootStress23Data11.rhs.size = 23)
    infer_instance
  | ⟨15, _⟩ => by
    change Decidable (stressRationalChecks)
    unfold stressRationalChecks proposalPositivityCheck responseProposalErrorCheck
    infer_instance
  | ⟨16, _⟩ => by
    change Decidable (0 < shapeR.lo)
    infer_instance
  | ⟨17, _⟩ => by
    change Decidable (∀ k : Fin 23, |proposalQ k| < 1)
    infer_instance
  | ⟨18, _⟩ => by
    change Decidable (∀ e : Edge,
    |proposalQ (DiskCovering.N11.Root.RootStress23.edgeOrbit e) - responseWeightQ e| +
      (1 : ℚ)/10^45 ≤ (1 : ℚ)/10^35)
    infer_instance
  | ⟨k + 19, hk⟩ => by omega

def checkStress23 (indices : List CheckIndex) : Bool :=
  indices.all fun i => decide (condition i)

def actualCheckIndices : List CheckIndex := List.finRange 19

theorem condition_of_check {indices : List CheckIndex}
    (h : checkStress23 indices = true) {i : CheckIndex} (hi : i ∈ indices) :
    condition i := by
  exact of_decide_eq_true ((List.all_eq_true.mp h) i hi)

theorem check_append (a b : List CheckIndex) :
    checkStress23 (a ++ b) = (checkStress23 a && checkStress23 b) := by
  exact List.all_append

theorem checks_of_full_check (h : checkStress23 actualCheckIndices = true) : Checks := by
  have hc (i : CheckIndex) : condition i :=
    condition_of_check (indices := actualCheckIndices) h (List.mem_finRange i)
  exact ⟨hc 0, hc 1, hc 2, hc 3, hc 4, hc 5, hc 6, hc 7, hc 8, hc 9,
    hc 10, hc 11, hc 12, matrixPerturbationCheckSparse_iff.mp (hc 13),
    hc 14, hc 15, hc 16, hc 17, hc 18⟩


end DiskCovering.N11.Root.RootStress23Actual11
