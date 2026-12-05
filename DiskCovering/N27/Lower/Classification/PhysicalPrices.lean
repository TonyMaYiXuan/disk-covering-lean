module

public import DiskCovering.N27.Lower.Classification.PhysicalBoundary
public import DiskCovering.N27.Lower.Classification.SupportGeometry

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi RelativeBoundaryAngle
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def ownerRadial (o : Fin C.owners.card) : ℝ :=
  length (C.centers (C.ownerEnumeration o))

theorem ownerRadial_mem (o : Fin C.owners.card) :
    C.ownerRadial o ∈ Set.Icc (1-upperRadius) 1 := by
  constructor
  · have hf := C.owner_far (C.ownerEnumeration_mem o)
    dsimp [ownerRadial]
    linarith [C.below_upper]
  · exact length_le_of_sq_le (by norm_num)
      (by simpa using (unitDisk_iff _).mp (C.prepared.normalized (C.ownerEnumeration o)))

theorem ownerHalfAngle_le_footprint (o : Fin C.owners.card) :
    C.ownerHalfAngle o ≤ SupportPrices.footprint (C.ownerRadial o) := by
  let i := C.ownerCycleEquiv.symm o
  have hi : C.cycleOwnerIndex i = o := C.ownerCycleEquiv.apply_symm_apply o
  have hlabel := C.cycleOwnerIndex_label i
  rw [hi] at hlabel
  have hends := C.ownerCycle.arc_endpoints i
  have ha := cell_distance_le C.covers_actual hends.1
  have hb := cell_distance_le C.covers_actual hends.2
  have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
  have hp (t : ℝ) : unitPoint (2*Real.pi*t) = boundaryPoint t := by
    simp only [unitPoint,PolarChordDistance.polarPoint,boundaryPoint,one_mul]
  have hhalf0 := C.ownerCycle.halfArc_pos i
  have hhalf1 := C.ownerCycle.halfArc_lt_pi_div_six
    C.prepared.normalizedCover C.radius_lt_half i
  have he : (2*Real.pi*C.ownerCycle.turns i.succ-
      2*Real.pi*C.ownerCycle.turns i.castSucc)/2 = C.ownerCycle.halfArc i := by
    unfold RadialBoundaryCycle.BoundaryCycle.halfArc
    ring
  have hc : 0 < length (C.centers (C.ownerCycle.owner i)) := by
    rw [← hlabel]
    have hd := (C.ownerRadial_mem o).1
    change 1-upperRadius ≤ length (C.centers (C.ownerEnumeration o)) at hd
    linarith [upperRadius_lt_one]
  have h := SupportPrices.halfArc_le_footprint hc
    (a := 2*Real.pi*C.ownerCycle.turns i.castSucc)
    (b := 2*Real.pi*C.ownerCycle.turns i.succ)
    (by linarith) (by linarith [Real.pi_pos])
    (by rw [hp]; exact ha.trans hrad)
    (by rw [hp]; exact hb.trans hrad)
  rw [he,← hlabel] at h
  exact h

def singleSupportCapacity (o : Fin C.owners.card) : ℝ :=
  SupportPrices.singleCapacity (C.ownerRadial o)

def multipleSupportCapacity (o : Fin C.owners.card) : ℝ :=
  SupportPrices.multipleCapacity (C.ownerRadial o)


end
end DiskCovering.N27.Classification.ActualCompetitor
