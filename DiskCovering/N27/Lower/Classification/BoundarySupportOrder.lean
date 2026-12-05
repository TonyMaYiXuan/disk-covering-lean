module

public import DiskCovering.N27.Lower.Classification.OwnerSpan
public import DiskCovering.N27.Lower.Classification.PhysicalPriceCover

@[expose] public section

/-! A single owner-cycle index for every actual shell support. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi CentralPatchBoundary ShortPaths
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def supportCycleIndex (i : Fin D.size) : Fin C.ownerCycle.count :=
  C.ownerCycleEquiv.symm (C.boundarySupportOwner D i)

theorem supportCycleIndex_label (i : Fin D.size) :
    C.ownerCycle.owner (C.supportCycleIndex D i) = D.support i := by
  have h := C.cycleOwnerIndex_label (C.supportCycleIndex D i)
  change C.ownerEnumeration (C.ownerCycleEquiv (C.supportCycleIndex D i)) = _ at h
  dsimp only [supportCycleIndex] at h
  rw [Equiv.apply_symm_apply] at h
  rw [C.boundarySupportOwner_label D i] at h
  exact h.symm

theorem supportCycleIndex_injective (hk : D.size = 9) (hb : C.owners.card = 14) :
    Function.Injective (C.supportCycleIndex D) := by
  intro i j hij
  apply C.nine_shell_physical_support_injective D hk hb
  rw [← C.supportCycleIndex_label D i, ← C.supportCycleIndex_label D j, hij]

theorem supportCycleIndex_neighbor_span (i : Fin D.size) :
    cyclicSpan (C.supportCycleIndex D i) (C.supportCycleIndex D (finRotate D.size i)) ≤
      C.owners.card - 12 := by
  apply C.owner_common_neighbor_span
    (v := D.vertex (finRotate D.size i))
  · rw [C.supportCycleIndex_label D i]
    exact C.central_support_right_adj D i
  · rw [C.supportCycleIndex_label D (finRotate D.size i)]
    obtain ⟨hne,p,ha,hb⟩ := C.central_support_left_adj D (finRotate D.size i)
    exact ⟨Ne.symm hne,p,hb,ha⟩

end
end DiskCovering.N27.Classification.ActualCompetitor
