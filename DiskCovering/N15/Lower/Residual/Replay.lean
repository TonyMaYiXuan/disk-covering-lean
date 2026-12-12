module

public import DiskCovering.N15.Lower.Residual.ActualData
meta import DiskCovering.N15.Lower.Residual.ActualData

@[expose] public section

/-! The finite evaluation gate and its semantic consumers.
Malformed decoding gives an empty array and is rejected by the explicit
157-case and 10-anchor shape checks; it can never be accepted as an empty
universal quantifier.
-/

namespace DiskCovering.N15.Lower.Residual.Forest
open Geometry.Basic (sqNorm)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def emptyCase : ForestCase := ⟨⟨0,[]⟩,⟨0,#[]⟩,#[]⟩

def actualCase (i : Fin 157) : ForestCase := actualCases.getD i.val emptyCase

abbrev candidateIndex : Fin 157 := ⟨156, by decide +kernel⟩
abbrev candidateCase : ForestCase := actualCase candidateIndex

def caseLocalCheck (i : Fin 157) : AngleBox → Bool :=
  if i.val = 156 then DiskCovering.N15.Lower.Candidate.ballCheck actualReference else fun _ => false

def actualCheck : Bool :=
  (parseForestCases actualPayload).isSome &&
  (parseReference referencePayload).isSome &&
  decide (actualCases.size = 157 ∧ actualReference.size = 10) &&
  (List.finRange 157).all (fun i => (actualCase i).check (caseLocalCheck i)) &&
  decide (candidateCase.model.B = 11 ∧ candidateCase.matrix.n = 11)

theorem actual_check : actualCheck = true := by
  native_decide

theorem actual_shape : actualCases.size = 157 ∧ actualReference.size = 10 := by
  have h := actual_check
  simp only [actualCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact h.1.1.2

theorem actual_case_checked (i : Fin 157) :
    (actualCase i).check (caseLocalCheck i) = true := by
  have h := actual_check
  simp only [actualCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact List.all_eq_true.mp h.1.2 i (by simp)

theorem candidate_dimensions : candidateCase.model.B = 11 ∧
    candidateCase.matrix.n = 11 := by
  have h := actual_check
  simp only [actualCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact h.2

/-- All 156 actual noncandidate trees rule out their complete difference
domains. Only the realization and the original necessary angle constraints
are hypotheses; every tree, force balance, arc enclosure and strict margin
is evaluated in Lean at `actual_check`. -/
theorem noncandidate_excludes (i : Fin 156)
    {u : Nat → ℝ} {p : Nat → Point} {r : ℝ}
    (hreal : Realizes (actualCase ⟨i.val,by omega⟩) u p r) : False := by
  have h := actual_case_checked ⟨i.val,by omega⟩
  have hne : i.val ≠ 156 := by omega
  have hc : (actualCase ⟨i.val,by omega⟩).check (fun _ => false) = true := by
    simpa only [caseLocalCheck,hne,ite_false] using h
  exact ForestCase.excludes hc hreal

/-- The original candidate tree localizes all ten nonfixed anchors at once.
It makes no assertion that the free centers were close before localization.
Root existence, unit reference anchors and the reference-box inclusion are
consumed explicitly here; the local uniqueness theorem is separate. -/
theorem candidate_localizes
    {u : Nat → ℝ} {p : Nat → Point} {r : ℝ}
    (hreal : Realizes candidateCase u p r)
    (q : Fin 10 → Point)
    (href : ∀ i, (DiskCovering.N15.Lower.Candidate.referenceAt actualReference i.val).Contains (q i))
    (hunit : ∀ i, sqNorm (q i) = 1) :
    (∑ i : Fin 10, sqDist (p (i.val+1)) (q i)) < 169/10000 := by
  have h := actual_case_checked candidateIndex
  have hc : candidateCase.check (DiskCovering.N15.Lower.Candidate.ballCheck actualReference) = true := by
    simpa only [caseLocalCheck,candidateIndex,ite_eq_left rfl,ite_true] using h
  apply ForestCase.sound hc hreal
  intro b hb hbox
  have hbox11 : b.Contains 11 u := by
    simpa only [candidate_dimensions.2] using hbox
  have hball := DiskCovering.N15.Lower.Candidate.ballCheck_sound hb q u href hunit hbox11
  have ha := hreal.2.2.1
  have heq (i : Fin 10) : p (i.val+1) = Geometry.UnitDiskVoronoi.boundaryPoint (u (i.val+1)) :=
    ha (i.val+1) (by rw [candidate_dimensions.1]; omega)
  simpa only [heq] using hball

end DiskCovering.N15.Lower.Residual.Forest
