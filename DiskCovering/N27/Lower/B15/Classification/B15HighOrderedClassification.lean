module

public import DiskCovering.N27.Lower.B15.Classification.B15TenOrderedSupportData
public import DiskCovering.N27.Lower.B15.Classification.B15ElevenSupportData
public import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram

@[expose] public section

/-! Complete normalized word transport for the two fifteen-owner
high-shell parents.  The a=1 entry consumes the proved original-label
attachment collar order; the finite catalogue has no order hypothesis. -/
namespace DiskCovering.N27.Classification.B15HighOrderedClassification
open Exact BoundaryDihedral OrderedSupportWords SupportAccounting
open Residual MixedSupportOrder
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_relabel_of_table {k m : ℕ} (hk0 : 0<k) (hk11 : k≤11)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=k)
    (ha : C.outsideBlock.card≤1) (t : OrderedSupportCatalogue.Table)
    (ht : t.check (m:=m) (by decide : 0<15) hk0 3 B15HighSupportDomain.valid=true) :
    ∃ w : Fin (m+1),∃ r : BoundaryDihedral.Data 15 k,
      Relabels r (t.support (by decide) 3 w) (BoundaryLabels.support C hB hk) := by
  let u := BoundaryLabels.support C hB hk
  have horder := B15HighSupportDomain.actual_order C hB hk hk11 ha
  have hused := B15HighSupportDomain.actual_used C hB hk hk11
  obtain ⟨w,hw,htwo,r,hr⟩ := OrderedSupportWords.extract
    (by omega : 15=15 ∨ 15=16) (by omega : k≤17) hk0 u horder hused
    (BoundaryLabels.support_neighbor_span C hB hk)
    (BoundaryLabels.support_two_step_span C hB (by decide : 15≤16) hk)
  have hv : B15HighSupportDomain.valid w=true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true htwo,?_⟩
    rw [relabel_used (by decide : 15≤17) (by omega : k≤17) r hr,
      relabel_repeated (by decide : 15≤17) (by omega : k≤17) r hr]
    exact B15HighSupportDomain.actual_scalar C hB hk
  let answer := t.entry (m:=m) (by decide : 0<15) hk0 3 w
  have had : Relabels answer.2 (t.support (by decide) 3 answer.1)
      (OrderedSupportWords.support (by decide) w) :=
    t.complete (by decide) hk0 3 B15HighSupportDomain.valid ht w hw hv
  exact ⟨answer.1,BoundaryDihedral.compose r answer.2,
    relabels_compose (by decide : 15≤17) (by omega : k≤17) r answer.2 hr had⟩

abbrev supportTen (w : Fin 2967) : Fin 10 → Fin 15 :=
  B15TenOrderedSupportData.table.support (by decide) 3 w

abbrev supportEleven (w : Fin 12088) : Fin 11 → Fin 15 :=
  B15ElevenSupportData.table.support (by decide) 3 w

theorem ten_relabel (hB : C.owners.card=15) (hk : C.interfaceShell.card=10)
    (ha : C.outsideBlock.card≤1) :
    ∃ w : Fin 2967,∃ r : BoundaryDihedral.Data 15 10,
      Relabels r (supportTen w) (BoundaryLabels.support C hB hk) :=
  actual_relabel_of_table C (by decide) (by decide) hB hk ha
    B15TenOrderedSupportData.table B15TenOrderedSupportData.checked

theorem eleven_relabel (hB : C.owners.card=15) (hk : C.interfaceShell.card=11)
    (ha : C.outsideBlock.card=0) :
    ∃ w : Fin 12088,∃ r : BoundaryDihedral.Data 15 11,
      Relabels r (supportEleven w) (BoundaryLabels.support C hB hk) :=
  actual_relabel_of_table C (by decide) (by decide) hB hk (by omega)
    B15ElevenSupportData.table B15ElevenSupportData.checked


end
end DiskCovering.N27.Classification.B15HighOrderedClassification
