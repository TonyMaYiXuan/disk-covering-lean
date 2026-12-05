module

public import DiskCovering.N27.Lower.ClassifiedLower
meta import DiskCovering.N27.Lower.ClassifiedLower
public import DiskCovering.N27.Root.Radius
meta import DiskCovering.N27.Root.Radius
public import DiskCovering.N27.Lower.B14.Classification.B14NineParentInterface
meta import DiskCovering.N27.Lower.B14.Classification.B14NineParentInterface
public import DiskCovering.N27.Lower.Classification.OneDeepEightComplete
meta import DiskCovering.N27.Lower.Classification.OneDeepEightComplete
public import DiskCovering.N27.Lower.B14.Classification.OneDeepTwelveComplete
meta import DiskCovering.N27.Lower.B14.Classification.OneDeepTwelveComplete
public import DiskCovering.N27.Lower.B15.Classification.OneDeepFifteenTenComplete
meta import DiskCovering.N27.Lower.B15.Classification.OneDeepFifteenTenComplete
public import DiskCovering.N27.Lower.B14.Classification.B14TenComplete
meta import DiskCovering.N27.Lower.B14.Classification.B14TenComplete
public import DiskCovering.N27.Lower.B16.Classification.B16EightComplete
meta import DiskCovering.N27.Lower.B16.Classification.B16EightComplete
public import DiskCovering.N27.Lower.B14.Classification.B14ElevenComplete
meta import DiskCovering.N27.Lower.B14.Classification.B14ElevenComplete
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepActual
meta import DiskCovering.N27.Lower.B16.Classification.B16OneDeepActual
public import DiskCovering.N27.Lower.B15.Classification.B15TenTwoDeepComplete
meta import DiskCovering.N27.Lower.B15.Classification.B15TenTwoDeepComplete
public import DiskCovering.N27.Lower.B15.Classification.B15ElevenOneDeepComplete
meta import DiskCovering.N27.Lower.B15.Classification.B15ElevenOneDeepComplete
public import DiskCovering.N27.Lower.B15.Classification.B15TenOneDeepAttachmentComplete
meta import DiskCovering.N27.Lower.B15.Classification.B15TenOneDeepAttachmentComplete

@[expose] public section


/-! All thirty-five ordinary parent exclusions are consumed here.
The B14 nine-shell ten-parent branch consumes the classified representative adapter.
Each remaining provider starts from the original actual competitor. The residual
set is proved empty by the literal parent table, after every geometric
and same-label source provider has been supplied. -/
namespace DiskCovering.N27.Residual
open Classification ClassifiedLower

def completedOtherParents : Finset ParentDomain :=
  otherParents.filter fun p => (p.owners=14 ∧ (p.shell=9 ∨ p.shell=10)) ∨ (p.shell=8 ∧ p.deep=1) ∨
    (p.owners=14 ∧ p.deep=1) ∨
    (p.owners=15 ∧ p.shell=10 ∧ p.deep=1 ∧ p.auxiliary=0) ∨
    (p.owners=16 ∧ p.shell=8) ∨
    (p.owners=14 ∧ p.shell=11 ∧ p.deep=2 ∧ p.auxiliary=0) ∨
    (p.owners=16 ∧ p.shell=9 ∧ p.deep=1 ∧ p.auxiliary≤1) ∨
    (p.owners=15 ∧ p.shell=10 ∧ p.deep=2 ∧ p.auxiliary=0) ∨
    (p.owners=15 ∧ p.shell=11 ∧ p.deep=1 ∧ p.auxiliary=0) ∨
    (p.owners=15 ∧ p.shell=10 ∧ p.deep=1 ∧ p.auxiliary=1)

def pendingOtherParents : Finset ParentDomain := otherParents \ completedOtherParents

theorem completed_other_count : completedOtherParents.card=35 := by native_decide
theorem pending_other_count : pendingOtherParents.card=0 := by native_decide
theorem pending_other_empty : pendingOtherParents=∅ := by native_decide

theorem completed_other_excluded : ∀ p∈completedOtherParents,ParentExcluded radius p := by
  intro p hp C hC
  have h := (Finset.mem_filter.mp hp).2
  have howners : C.owners.card=p.owners := congrArg ParentDomain.owners hC
  have hshell : C.interfaceShell.card=p.shell := congrArg ParentDomain.shell hC
  rcases h with ⟨h14,hk⟩ | ⟨h8,h1⟩ | ⟨h14,h1⟩ | ⟨h15,h10,h1,h0⟩ | ⟨h16,h8⟩ |
      ⟨h14,h11,h2,h0⟩ | ⟨h16,h9,h1,ha⟩ | ⟨h15,h10,h2,h0⟩ |
      ⟨h15,h11,h1,h0⟩ | ⟨h15,h10,h1,ha1⟩
  · rcases hk with h9 | h10
    · exact B14NineExclusion.parent_excluded radius p
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h14, h9⟩) C hC
    · exact C.fourteen_ten_excluded (howners.trans h14) (hshell.trans h10)
  · exact C.parent_eight_oneDeep_excluded p hC h8 h1
  · exact C.parent_fourteen_oneDeep_excluded p hC h14 h1
  · exact C.fifteen_ten_oneDeep_excluded (howners.trans h15) (hshell.trans h10)
      ((congrArg ParentDomain.deep hC).trans h1)
      ((congrArg ParentDomain.auxiliary hC).trans h0)
  · exact b16_eight_excluded C (howners.trans h16) (hshell.trans h8)
  · exact C.fourteen_eleven_twoDeep_excluded (howners.trans h14) (hshell.trans h11)
      ((congrArg ParentDomain.deep hC).trans h2)
      ((congrArg ParentDomain.auxiliary hC).trans h0)
  · apply C.sixteen_nine_oneDeep_excluded (howners.trans h16) (hshell.trans h9)
      ((congrArg ParentDomain.deep hC).trans h1)
    have haux : C.outsideBlock.card = p.auxiliary := congrArg ParentDomain.auxiliary hC
    exact haux.symm ▸ ha
  · exact C.fifteen_ten_twoDeep_excluded (howners.trans h15) (hshell.trans h10)
      ((congrArg ParentDomain.deep hC).trans h2)
      ((congrArg ParentDomain.auxiliary hC).trans h0)
  · exact C.fifteen_eleven_oneDeep_excluded (howners.trans h15) (hshell.trans h11)
      ((congrArg ParentDomain.deep hC).trans h1)
      ((congrArg ParentDomain.auxiliary hC).trans h0)
  · exact C.fifteen_ten_oneDeep_attachment_excluded (howners.trans h15) (hshell.trans h10)
      ((congrArg ParentDomain.deep hC).trans h1)
      ((congrArg ParentDomain.auxiliary hC).trans ha1)

def PendingOtherLayerGoal : Prop := ∀ p∈pendingOtherParents,ParentExcluded radius p

theorem other_of_pending (h : PendingOtherLayerGoal) : OtherLayerGoal radius := by
  intro p hp
  by_cases hc : p∈completedOtherParents
  · exact completed_other_excluded p hc
  · exact h p (Finset.mem_sdiff.mpr ⟨hp,hc⟩)

theorem pending_other_complete : PendingOtherLayerGoal := by
  intro p hp
  rw [pending_other_empty] at hp
  exact False.elim (Finset.notMem_empty p hp)

theorem other_layer_complete : OtherLayerGoal radius := other_of_pending pending_other_complete



end DiskCovering.N27.Residual
