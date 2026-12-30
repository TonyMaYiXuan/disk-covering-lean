module

public import DiskCovering.N21.Lower.Classification.B13WheelTransport
public import DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork

@[expose] public section

/-! Actual B13 wheel exclusions on the common physical role network. -/

namespace DiskCovering.N21.Lower.Classification.B13WheelCyclicTransport

open DiskCovering.N21.Lower.Residual Residual.B13WheelData Residual.B13WheelExclusion.B13WheelData DiskCovering.N21.Lower.Classification.B13WheelTransport
open scoped BigOperators
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} {hB : D.B=13}
    {offset : Fin 13} {reversed : Bool}

theorem bigfan_impossible (j : Fin 396)
    (L : DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (bigfanLayout j) offset reversed)
    (hR : R≤(upperRadius : ℝ)) : False := by
  have hc : boundaryArcCap≤cap := by norm_num [boundaryArcCap,cap]
  have hb (i : Fin 13) : (Bigfan.angles j).base i=
      (i.val : ℚ)*cap-Residual.B13WheelData.offset (sharedReferences.getD (Bigfan.witnessIndex j).val 0).val i := rfl
  have hd (i h : Fin 13) : (Bigfan.angles j).displacement i h=
      Residual.B13WheelData.offset (sharedReferences.getD (Bigfan.witnessIndex j).val 0).val i-
        ((13 : ℚ)*cap-1)*(if h.val < i.val then 1 else 0) := rfl
  let x := DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB cap offset reversed
  have ha (k : Fin 78) :
      sqDist (L.position ((Bigfan.actual j).anchor (pairs k).1))
        (L.position ((Bigfan.actual j).anchor (pairs k).2))=
      sqDist (Residual.AngleEnergy.point (Bigfan.angles j) x (pairs k).1)
        (Residual.AngleEnergy.point (Bigfan.angles j) x (pairs k).2) :=
    L.anchor_distances hR (bigfan_layout_check j) (Bigfan.angles j) cap hc
      (Residual.B13WheelData.offset (sharedReferences.getD (Bigfan.witnessIndex j).val 0).val) hb hd (pairs k).1 (pairs k).2
  have he := DiskCovering.N21.Lower.Residual.sound_distances (Bigfan.actual j)
    (Residual.B13WheelExclusion.actual_bigfan_check j) x
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_nonneg D hB hR cap hc offset reversed)
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_sum D hB hR cap hc offset reversed)
    L.position (D.rho^2) ha (L.rods_from_cover (bigfan_layout_check j))
  have hsmall : D.rho≤(U : ℝ) := by
    have hu := D.rho_lt.trans_le hR
    simpa only [upperRadius,U] using hu.le
  have hsq : D.rho^2≤((U^2 : ℚ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ D.radius_nonneg hsmall 2
  exact (not_lt_of_ge hsq) he

theorem outerear_impossible (j : Fin 3)
    (L : DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (outerearLayout j) offset reversed)
    (hR : R≤(upperRadius : ℝ)) : False := by
  have hc : boundaryArcCap≤cap := by norm_num [boundaryArcCap,cap]
  have hb (i : Fin 13) : (OuterEar.angles j).base i=
      (i.val : ℚ)*cap-Residual.B13WheelData.offset (sharedReferences.getD (OuterEar.witnessIndex j).val 0).val i := rfl
  have hd (i h : Fin 13) : (OuterEar.angles j).displacement i h=
      Residual.B13WheelData.offset (sharedReferences.getD (OuterEar.witnessIndex j).val 0).val i-
        ((13 : ℚ)*cap-1)*(if h.val < i.val then 1 else 0) := rfl
  let x := DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB cap offset reversed
  have ha (k : Fin 78) :
      sqDist (L.position ((OuterEar.actual j).anchor (pairs k).1))
        (L.position ((OuterEar.actual j).anchor (pairs k).2))=
      sqDist (Residual.AngleEnergy.point (OuterEar.angles j) x (pairs k).1)
        (Residual.AngleEnergy.point (OuterEar.angles j) x (pairs k).2) :=
    L.anchor_distances hR (outerear_layout_check j) (OuterEar.angles j) cap hc
      (Residual.B13WheelData.offset (sharedReferences.getD (OuterEar.witnessIndex j).val 0).val) hb hd (pairs k).1 (pairs k).2
  have he := DiskCovering.N21.Lower.Residual.sound_distances (OuterEar.actual j)
    (Residual.B13WheelExclusion.actual_ear_check j) x
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_nonneg D hB hR cap hc offset reversed)
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_sum D hB hR cap hc offset reversed)
    L.position (D.rho^2) ha (L.rods_from_cover (outerear_layout_check j))
  have hsmall : D.rho≤(U : ℝ) := by
    have hu := D.rho_lt.trans_le hR
    simpa only [upperRadius,U] using hu.le
  have hsq : D.rho^2≤((U^2 : ℚ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ D.radius_nonneg hsmall 2
  exact (not_lt_of_ge hsq) he

end
end DiskCovering.N21.Lower.Classification.B13WheelCyclicTransport
