module

public import DiskCovering.N17.Lower.Candidate.StageInput
meta import DiskCovering.N17.Lower.Candidate.StageInput
public import DiskCovering.N17.Lower.Candidate.AllChecks
meta import DiskCovering.N17.Lower.Candidate.AllChecks

@[expose] public section

/-! Sequential use of all original candidate claims.

The first twelve proofs all use state 0; only after all twelve have been
proved is state 1 available.  The same rule holds for the second twelve
and the final two.  Reflection is applied to a second physical realization
when proving the five remaining independent centered intervals.
-/

namespace DiskCovering.N17.Lower.Candidate.Stages

open scoped BigOperators
open Exact.Interval

theorem initial_state (X : PhysicalRealization) : Input.state0.Holds (phase X.gap) := by
  have hs := X.gap_sum
  have h0 := And.intro (X.gap_nonneg 0) (X.gap_upper 0)
  have h1 := And.intro (X.gap_nonneg 1) (X.gap_upper 1)
  have h2 := And.intro (X.gap_nonneg 2) (X.gap_upper 2)
  have h3 := And.intro (X.gap_nonneg 3) (X.gap_upper 3)
  have h4 := And.intro (X.gap_nonneg 4) (X.gap_upper 4)
  have h5 := And.intro (X.gap_nonneg 5) (X.gap_upper 5)
  have h6 := And.intro (X.gap_nonneg 6) (X.gap_upper 6)
  have h7 := And.intro (X.gap_nonneg 7) (X.gap_upper 7)
  have h8 := And.intro (X.gap_nonneg 8) (X.gap_upper 8)
  have h9 := And.intro (X.gap_nonneg 9) (X.gap_upper 9)
  have h10 := And.intro (X.gap_nonneg 10) (X.gap_upper 10)
  have h11 := And.intro (X.gap_nonneg 11) (X.gap_upper 11)
  norm_num [gapUpper,Fin.sum_univ_succ, Fin.succ] at hs h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨?_,by simp [Input.state0]⟩
  intro i
  constructor <;> fin_cases i <;>
    norm_num [Input.state0,Input.phase0,phase,Fin.sum_univ_succ, Fin.succ] <;>
    linarith

theorem first_step (s : Fin 2)
    (hparent : ∀ X : PhysicalRealization,
      (Input.state ⟨s.val,by omega⟩).Holds (phase X.gap))
    (hclaims : ∀ X : PhysicalRealization,
      (Input.state ⟨s.val,by omega⟩).Holds (phase X.gap) →
      ∀ k : Fin 12, (Input.claim ⟨12*s.val+k.val,by omega⟩).Holds (phase X.gap)) :
    ∀ X : PhysicalRealization,
      (Input.state ⟨s.val+1,by omega⟩).Holds (phase X.gap) := by
  let child := Input.state ⟨s.val+1,by omega⟩
  have hfirst : ∀ X : PhysicalRealization, ∀ i : Fin 5,
      Contains (child.centered ⟨i.val,by omega⟩)
        (DiskCovering.N17.Lower.Candidate.Reflection.centered (phase X.gap) ⟨i.val,by omega⟩) := by
    intro X i
    have hl := hclaims X (hparent X) ⟨2*i.val,by omega⟩
    have hh := hclaims X (hparent X) ⟨2*i.val+1,by omega⟩
    rw [Input.first_lower] at hl
    have hu := Input.first_upper s i
    simp only [Nat.add_assoc] at hu
    rw [hu] at hh
    dsimp [Claim.Holds,Claim.value] at hl hh
    dsimp [Contains,child]
    push_cast at hl
    constructor <;> linarith
  have hten := State.centered_of_first_five child
    (Input.reflection_checks ⟨s.val,by omega⟩) hfirst
  intro X
  apply State.holds_of_centered child (Input.transport_checks ⟨s.val,by omega⟩)
    (phase X.gap) (phase_zero X.gap)
  · have hl := hclaims X (hparent X) 10
    have hh := hclaims X (hparent X) 11
    change (Input.claim ⟨12*s.val+10,by omega⟩).Holds (phase X.gap) at hl
    change (Input.claim ⟨12*s.val+11,by omega⟩).Holds (phase X.gap) at hh
    rw [Input.span_lower] at hl
    rw [Input.span_upper] at hh
    dsimp [Claim.Holds,Claim.value] at hl hh
    dsimp [Contains,child]
    push_cast at hl
    constructor <;> linarith
  · exact hten X

theorem last_step
    (hparent : ∀ X : PhysicalRealization, Input.state2.Holds (phase X.gap))
    (hclaims : ∀ X : PhysicalRealization, Input.state2.Holds (phase X.gap) →
      (Input.claim 24).Holds (phase X.gap) ∧ (Input.claim 25).Holds (phase X.gap)) :
    ∀ X : PhysicalRealization, Input.state3.Holds (phase X.gap) := by
  intro X
  apply State.holds_of_centered Input.state3 (Input.transport_checks 2)
    (phase X.gap) (phase_zero X.gap)
  · obtain ⟨hl,hh⟩ := hclaims X (hparent X)
    rw [Input.last_lower] at hl
    rw [Input.last_upper] at hh
    dsimp [Claim.Holds,Claim.value] at hl hh
    dsimp [Contains]
    push_cast at hl
    constructor <;> linarith
  · intro i
    rw [Input.last_centered]
    exact (hparent X).2 (by rfl) i

/-- The full real hypotheses actually consumed by one source affine proof.
This is an explicit semantic obligation, not a field in finite certificate
data and not an assertion that the physical model has already supplied it. -/
noncomputable def NecessaryRows (i : Fin 26) (X : PhysicalRealization) : Prop :=
  (∀ k, ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.leRow k).eval
    (Energy.Graph.GramAffineBound.coordinates (fun j => (X.node j).1) (fun j => (X.node j).2) X.gap) ≤
    ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.leRow k).rhs) ∧
  (∀ k, ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.eqRow k).eval
    (Energy.Graph.GramAffineBound.coordinates (fun j => (X.node j).1) (fun j => (X.node j).2) X.gap) =
    ((DiskCovering.N17.Lower.Candidate.AllData.input i).problem.eqRow k).rhs)

theorem claim_of_rows (i : Fin 26) (X : PhysicalRealization) (hrows : NecessaryRows i X) :
    (Input.claim i).Holds (phase X.gap) := by
  exact DiskCovering.N17.Lower.Candidate.AllChecks.target_bound i (fun j => (X.node j).1) (fun j => (X.node j).2)
    X.gap hrows.1 hrows.2 X.norm

def parentIndex (i : Fin 26) : Fin 4 :=
  if i.val < 12 then 0 else if i.val < 24 then 1 else 2

/-- Bind the stage used by the proof to the parent recorded by the actual
per-objective source view. No child bound is available within a stage. -/
theorem actual_parent_binding : ∀ i : Fin 26,
    (parentIndex i).val = DiskCovering.N17.Lower.Candidate.AllData.parentStages.getD i.val 0 := by
  native_decide

theorem first_parent_index (s : Fin 2) (k : Fin 12) :
    parentIndex ⟨12*s.val+k.val,by omega⟩ = ⟨s.val,by omega⟩ := by
  revert s k
  native_decide

theorem final_parent_indices : parentIndex 24 = 2 ∧ parentIndex 25 = 2 := by
  native_decide

/-- All twenty-six row-semantic applications are made in their frozen
parent domain, including the two final span objectives. -/
theorem final_box_of_rows
    (hrows : ∀ i : Fin 26, ∀ X : PhysicalRealization,
      (Input.state (parentIndex i)).Holds (phase X.gap) → NecessaryRows i X)
    (X : PhysicalRealization) :
    DiskCovering.N17.Lower.Candidate.Localization.PhaseBox (fun i : Fin 11 => phase X.gap i.succ) := by
  have h0 : ∀ X : PhysicalRealization, (Input.state 0).Holds (phase X.gap) := initial_state
  have hstep (s : Fin 2) (Y : PhysicalRealization)
      (hy : (Input.state ⟨s.val,by omega⟩).Holds (phase Y.gap)) (k : Fin 12) :
      (Input.claim ⟨12*s.val+k.val,by omega⟩).Holds (phase Y.gap) := by
    apply claim_of_rows
    apply hrows
    simpa only [first_parent_index] using hy
  have h1 := first_step 0 h0 (hstep 0)
  have h2 := first_step 1 h1 (hstep 1)
  have h3 := last_step h2 (by
    intro Y hy
    constructor
    · apply claim_of_rows
      apply hrows
      exact hy
    · apply claim_of_rows
      apply hrows
      exact hy)
  intro i
  have h := (h3 X).1 i.succ
  have he := Input.final_phase_binding i
  simpa only [Contains,he.1,he.2] using h

end DiskCovering.N17.Lower.Candidate.Stages
