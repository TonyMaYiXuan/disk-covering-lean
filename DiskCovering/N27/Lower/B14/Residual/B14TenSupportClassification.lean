module

public import DiskCovering.N27.Lower.B14.Residual.B14TenSupportChecks
meta import DiskCovering.N27.Lower.B14.Residual.B14TenSupportChecks
public import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
meta import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram

@[expose] public section


/-! All actual B14 ten-shell supports, including nonconsecutive repeats
and every folded short walk. The two physical-owner budgets imply the
exact count domain. Full-domain sources then leave eighteen actual words,
with one owner and one shell transport carried to all later face maps. -/
namespace DiskCovering.N27.Residual.B14TenSupportClassification
open Classification B14TenRelabel B14TenSupportCensus
noncomputable section

theorem Case.sound {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=14) (hk : C.interfaceShell.card=10)
    (c : B14TenSupportCensus.Case)
    (h : c.check (BoundaryLabels.support C hB hk)=true) :
    ∃ i : Fin 18,∃ r : B14TenRelabel.Data,
      Relabels r (B14TenTargets.support i) (BoundaryLabels.support C hB hk) := by
  cases c with
  | invalid => simp only [B14TenSupportCensus.Case.check,Bool.false_eq_true] at h
  | source id r center image =>
      let actual := BoundaryGraphRealization.realization C hB hk
      let mapping := sourceMap center image
      have checked : mapping.check
          ((BoundaryGraphRealization.graph (BoundaryLabels.support C hB hk)).reframe (frame r))
          (B14TenSources.data id)=true := h
      let I := (actual.reframe (frame r)).incidence mapping (B14TenSources.data id) checked
      exact False.elim (B14TenSources.excluded C (BoundaryLabels.ownerCount C hB)
        id (frame r) (frame_valid r) I)
  | survivor id r => exact ⟨id,r,of_decide_eq_true h⟩

private theorem ten_count_gate : ∀ K m : Fin 11,
    PhaseSupportDomain.CountBudget 14 10 K.val m.val →
      8≤K.val ∧ 10≤K.val+m.val := by native_decide

private theorem apply_ten_count_gate (K m : Nat)
    (h : PhaseSupportDomain.CountBudget 14 10 K m) : 8 ≤ K ∧ 10 ≤ K + m := by
  have hm : K + m ≤ 10 := h.1
  exact ten_count_gate ⟨K, by omega⟩ ⟨m, by omega⟩ h

theorem actual_counts {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=14) (hk : C.interfaceShell.card=10) :
    8≤(SupportAccounting.used (BoundaryLabels.support C hB hk)).card ∧
      10≤(SupportAccounting.used (BoundaryLabels.support C hB hk)).card+
        (SupportAccounting.repeated (BoundaryLabels.support C hB hk)).card := by
  exact apply_ten_count_gate _ _ (PhaseSupportDomain.actual_count_budget C hB hk)

theorem actual_survivor {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=14) (hk : C.interfaceShell.card=10) :
    ∃ i : Fin 18,∃ r : B14TenRelabel.Data,
      Relabels r (B14TenTargets.support i) (BoundaryLabels.support C hB hk) := by
  let u := BoundaryLabels.support C hB hk
  have hu : Valid u := by
    refine ⟨(actual_counts C hB hk).1,(actual_counts C hB hk).2,?_,?_⟩
    · intro j
      simpa only [B14TenRelabel.rotate_shell] using
        BoundaryLabels.support_neighbor_span C hB hk j
    · intro j
      simpa only [B14TenRelabel.rotate_shell] using
        BoundaryLabels.support_two_step_span C hB (by decide : 14≤16) hk j
  have hhit : PhaseSupportGap.HitsEvery 4 u := SupportGapExtras.b14_hits_every_four C hB hk
  let base := u 0
  let v := normalize base u
  have hv : Valid v := normalize_valid base u hu
  have hvhit : PhaseSupportGap.HitsEvery 4 v := normalize_hits base u hhit
  have hvzero : v 0=0 := unshift_zero (u 0)
  obtain ⟨code,hcode⟩ := exists_code v hv hvzero
  have htarget : supportCode base code=u := by
    rw [supportCode,support_rebase]
    change (fun j => PhaseSupportGap.shift base (supportCode 0 code j))=u
    rw [hcode]
    funext j
    exact shift_unshift base (u j)
  have checked := table.complete all_blocks code
    (by simpa only [hcode] using hv) (by simpa only [hcode] using hvhit) base
  rw [htarget] at checked
  exact Case.sound C hB hk (table.entry code base) checked

theorem actual_diagram {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=14) (hk : C.interfaceShell.card=10) :
    ∃ i : Fin 18,Nonempty (ActualBoundaryDiagram C (B14TenTargets.support i)) := by
  obtain ⟨i,r,hr⟩ := actual_survivor C hB hk
  exact ⟨i,⟨{owner_count:=hB,shell_count:=hk,relabel:=B14TenRelabel.toBoundary r,support_binding:=hr}⟩⟩


end
end DiskCovering.N27.Residual.B14TenSupportClassification
