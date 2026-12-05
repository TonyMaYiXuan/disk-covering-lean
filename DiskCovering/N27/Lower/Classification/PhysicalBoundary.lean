module

public import DiskCovering.N27.Lower.Classification.BoundarySupport
public import DiskCovering.N27.Lower.Classification.OwnerCycle
public import DiskCovering.N27.Lower.Classification.SupportAccounting

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi CentralPatchBoundary
open scoped BigOperators
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def ownerEnumeration (j : Fin C.owners.card) : Fin C.siteCount :=
  (C.owners.equivFin.symm j).val

theorem ownerEnumeration_mem (j : Fin C.owners.card) :
    C.ownerEnumeration j ∈ C.owners :=
  (C.owners.equivFin.symm j).property

theorem ownerEnumeration_injective : Function.Injective C.ownerEnumeration := by
  intro i j hij
  exact C.owners.equivFin.symm.injective (Subtype.ext hij)

def cycleOwnerIndex (i : Fin C.ownerCycle.count) : Fin C.owners.card :=
  C.owners.equivFin ⟨C.ownerCycle.owner i, (C.ownerCycle_exact _).mpr ⟨i, rfl⟩⟩

theorem cycleOwnerIndex_bijective : Function.Bijective C.cycleOwnerIndex := by
  constructor
  · intro i j hij
    have hlabel := congrArg Subtype.val (C.owners.equivFin.injective hij)
    exact C.ownerCycle.owner_injective hlabel
  · intro j
    obtain ⟨i, hi⟩ := (C.ownerCycle_exact (C.ownerEnumeration j)).mp
      (C.ownerEnumeration_mem j)
    refine ⟨i, ?_⟩
    apply C.owners.equivFin.symm.injective
    dsimp only [cycleOwnerIndex]
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext hi

def ownerCycleEquiv : Fin C.ownerCycle.count ≃ Fin C.owners.card :=
  Equiv.ofBijective C.cycleOwnerIndex C.cycleOwnerIndex_bijective

theorem cycleOwnerIndex_label (i : Fin C.ownerCycle.count) :
    C.ownerEnumeration (C.cycleOwnerIndex i) = C.ownerCycle.owner i := by
  simp [ownerEnumeration, cycleOwnerIndex]

def ownerHalfAngle (j : Fin C.owners.card) : ℝ :=
  C.ownerCycle.halfArc (C.ownerCycleEquiv.symm j)

theorem ownerHalfAngle_sum : (∑ j : Fin C.owners.card, C.ownerHalfAngle j) = Real.pi := by
  calc
    _ = ∑ i : Fin C.ownerCycle.count, C.ownerCycle.halfArc i :=
      Equiv.sum_comp C.ownerCycleEquiv.symm C.ownerCycle.halfArc
    _ = Real.pi := C.ownerCycle.halfArc_sum

def boundarySupportOwner (D : Data C.centers C.block) (i : Fin D.size) :
    Fin C.owners.card :=
  C.owners.equivFin ⟨D.support i, D.support_outer i⟩

theorem boundarySupportOwner_label (D : Data C.centers C.block) (i : Fin D.size) :
    C.ownerEnumeration (C.boundarySupportOwner D i) = D.support i := by
  simp [ownerEnumeration, boundarySupportOwner]

/-- The three original rods use the same outside-face witness. -/
theorem boundarySupport_three_rods (D : Data C.centers C.block) (i : Fin D.size) :
    sqDist (C.faceWitness (D.outsideFace i)) (C.centers (D.support i)) ≤
        C.coveringRadius ^ 2 ∧
    sqDist (C.faceWitness (D.outsideFace i)) (C.centers (D.vertex i)) ≤
        C.coveringRadius ^ 2 ∧
    sqDist (C.faceWitness (D.outsideFace i))
        (C.centers (D.vertex (finRotate D.size i))) ≤ C.coveringRadius ^ 2 := by
  refine ⟨C.faceWitness_rods _ ?_, C.faceWitness_rods _ ?_, C.faceWitness_rods _ ?_⟩
  all_goals rw [D.outside_vertices]; simp

end
end DiskCovering.N27.Classification.ActualCompetitor
