module

public import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks
meta import DiskCovering.N27.Lower.B15.Residual.B15TenSupportChecks
public import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
meta import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram

@[expose] public section


/-! Actual a=0 B15 ten-shell supports enter the complete original word
catalogue. All scalar, short-path and cyclic-order inputs are derived
from the same original BoundaryLabels.support assignment. -/
namespace DiskCovering.N27.Residual.B15TenSupportClassification
open Classification B15TenRelabel B15TenSupportCensus
noncomputable section

private theorem count_gate : ∀ K M : Fin 11,K.val+M.val≤10 → M.val≤K.val →
    OneDeepTwelveProfiles.scalarAdmissible 15 K.val M.val=true → 6≤K.val := by native_decide

private theorem apply_count_gate (K M : Nat) (hKM : K + M ≤ 10) (hMK : M ≤ K)
    (h : OneDeepTwelveProfiles.scalarAdmissible 15 K M = true) : 6 ≤ K :=
  count_gate ⟨K, by omega⟩ ⟨M, by omega⟩ hKM hMK h

theorem actual_valid {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=10) :
    Valid (BoundaryLabels.support C hB hk) := by
  refine ⟨?_,?_,?_⟩
  · have h := C.boundary_scalar_admissible C.actualBoundary
    simpa only [BoundaryLabels.support,SupportAccounting.reindex_used_card,
      SupportAccounting.reindex_repeated_card,hB] using h
  · intro j
    simpa only [B15TenRelabel.rotate_shell] using BoundaryLabels.support_neighbor_span C hB hk j
  · intro j
    simpa only [B15TenRelabel.rotate_shell] using
      BoundaryLabels.support_two_step_span C hB (by decide : 15≤16) hk j

theorem actual_survivor {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=10) (ha : C.outsideBlock.card=0) :
    ∃ w : Fin 2967,∃ r : B15TenRelabel.Data,
      Relabels r (B15TenTargets.support w) (BoundaryLabels.support C hB hk) := by
  let u := BoundaryLabels.support C hB hk
  have hu : Valid u := actual_valid C hB hk
  have hKM : (SupportAccounting.used u).card+(SupportAccounting.repeated u).card≤10 :=
    SupportAccounting.used_add_repeated_le u
  have hMK := SupportAccounting.repeated_le_used u
  have hused : 6≤(SupportAccounting.used u).card :=
    apply_count_gate (SupportAccounting.used u).card (SupportAccounting.repeated u).card
      hKM hMK hu.1
  have horder := MixedSupportOrder.raw_cyclic_ordered C hB hk ha (by decide : 15≤17) hused
  let base := u 0
  let v := normalize base u
  have hv : Valid v := normalize_valid base u hu
  have hvzero : v 0=0 := unshift_zero base
  obtain ⟨code,hcode⟩ := exists_code v hv hvzero
  have htarget : supportCode base code=u := by
    rw [supportCode,support_rebase]
    change (fun j => PhaseSupportGap.shift base (supportCode 0 code j))=u
    rw [hcode]
    funext j
    exact shift_unshift base (u j)
  have checked := table.complete all_blocks code (by simpa only [hcode] using hv)
    base (by simpa only [htarget] using horder)
  exact ⟨(table.entry code base).1,(table.entry code base).2,by
    simpa only [htarget] using checked⟩

theorem actual_diagram {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=10) (ha : C.outsideBlock.card=0) :
    ∃ w : Fin 2967,Nonempty (ActualBoundaryDiagram C (B15TenTargets.support w)) := by
  obtain ⟨w,r,hr⟩ := actual_survivor C hB hk ha
  exact ⟨w,⟨{owner_count:=hB,shell_count:=hk,relabel:=B15TenRelabel.toBoundary r,support_binding:=hr}⟩⟩


end
end DiskCovering.N27.Residual.B15TenSupportClassification
