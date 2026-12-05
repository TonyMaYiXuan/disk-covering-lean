module

public import DiskCovering.N27.Lower.B15.Residual.B15SupportChecks
public import DiskCovering.N27.Lower.B15.Residual.OrdinaryActual

@[expose] public section

/-!
Actual B15,k9 classification to the fifteen retained support words.

The actual input is only the strict competitor and its two cardinalities.
It supplies short paths, at least eight distinct physical supporters, and
the proved six-owner gap obstruction. Every possible encoded support is
then checked against a shared-center source map or a retained word.
The resulting two dihedral maps are part of the output and are carried to
the central-graph continuation; no normalized owner label is silently
identified with the original label.
-/
namespace DiskCovering.N27.Residual.B15SupportClassification

open Classification B15SupportRelabel B15SupportCensus
noncomputable section

theorem Case.sound {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=9) (c : B15SupportCensus.Case)
    (h : c.check (BoundaryLabels.support C hB hk)=true) :
    ∃ i : Fin 15,∃ r : B15SupportRelabel.Data,
      Relabels r (B15SupportTargets.support i) (BoundaryLabels.support C hB hk) := by
  cases c with
  | gap => simp only [B15SupportCensus.Case.check,Bool.false_eq_true] at h
  | source id r center image =>
      let actual := BoundaryGraphRealization.realization C hB hk
      let mapping := sourceMap center image
      have checked : mapping.check
          ((BoundaryGraphRealization.graph (BoundaryLabels.support C hB hk)).reframe (frame r))
          (B15Ordinary.allData id)=true := h
      let I := (actual.reframe (frame r)).incidence mapping (B15Ordinary.allData id) checked
      exact False.elim (OrdinaryActual.excluded C (BoundaryLabels.ownerCount C hB)
        id (frame r) (frame_valid r) I)
  | survivor id r =>
      refine ⟨id,r,?_⟩
      exact of_decide_eq_true h

theorem rotate_shell (j : Fin 9) : finRotate 9 j=nextShell j := by
  apply Fin.ext
  rw [FiniteDirectedCycles.finRotate_val]
  rfl

/-- Every actual nine-shell B15 competitor has one of the fifteen original
support words, with an explicit global owner/shell relabeling. -/
theorem actual_survivor {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=9) :
    ∃ i : Fin 15,∃ r : B15SupportRelabel.Data,
      Relabels r (B15SupportTargets.support i) (BoundaryLabels.support C hB hk) := by
  let u := BoundaryLabels.support C hB hk
  have hraw := BoundaryLabels.fifteen_nine_raw_conditions C hB hk
  have hu : Valid u := by
    refine ⟨SupportAccounting.nine_fifteen_used_ge_eight u
      (BoundaryLabels.paid_bound C hB hk),?_,?_⟩
    · intro j
      simpa only [rotate_shell] using hraw.2.2.1 j
    · intro j
      simpa only [rotate_shell] using hraw.2.2.2 j
  have hhit : SupportGap.HitsEverySix u := SupportGap.boundary_hits_every_six C hB hk
  let base := u 0
  let v := normalize base u
  have hv : Valid v := normalize_valid base u hu
  have hvhit : SupportGap.HitsEverySix v := normalize_hits base u hhit
  have hvzero : v 0=0 := unshift_zero (u 0)
  obtain ⟨code,hcode⟩ := exists_code v hv hvzero
  have htarget : supportCode base code=u := by
    rw [supportCode,support_rebase]
    change (fun j => SupportGap.shift base (supportCode 0 code j))=u
    rw [hcode]
    funext j
    exact SupportGap.shift_unshift base (u j)
  have checked := table.complete all_blocks code
    (by simpa only [hcode] using hv) (by simpa only [hcode] using hvhit) base
  rw [htarget] at checked
  exact Case.sound C hB hk (table.entry code base) checked

end
end DiskCovering.N27.Residual.B15SupportClassification
