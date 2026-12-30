module

public import DiskCovering.N21.Lower.Classification.B13Transport
public import DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork

@[expose] public section

/-! Full original separator/ear exclusions in the actual chosen cyclic frame. -/
namespace DiskCovering.N21.Lower.Classification.B13ResidualCyclicTransport
open DiskCovering.N21.Lower.Residual
open scoped BigOperators

namespace Separator
open B13Transport.Separator
open Residual.B13SeparatorData
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R}
    {hB : D.B=13} {frame : Fin 13} {reversed : Bool}
    {j : Fin 20664}

abbrev Incidences := DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (layout j) frame reversed

theorem impossible (L : Incidences (D := D) (hB := hB) (j := j) (frame := frame) (reversed := reversed))
    (hR : R ≤ (upperRadius : ℝ)) : False := by
  have hc : boundaryArcCap ≤ cap := by norm_num [boundaryArcCap, cap]
  let offset : Fin 13 → ℚ := fun i => slack * (i.val : ℚ) / 13
  have hb (i : Fin 13) : (angles j).base i = (i.val : ℚ) * cap - offset i := by
    dsimp [angles, Residual.B13SeparatorData.anglesOf, offset, slack]
    ring
  have hd (i h : Fin 13) : (angles j).displacement i h =
      offset i - ((13 : ℚ) * cap - 1) * (if h.val < i.val then 1 else 0) := by
    dsimp [angles, Residual.B13SeparatorData.anglesOf, offset, slack]
    ring
  have hsmall : D.rho ≤ (U : ℝ) := by
    have hu := D.rho_lt.trans_le hR
    simpa only [upperRadius, U] using hu.le
  apply Residual.B13SeparatorExclusion.not_realizable_distances j (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB cap frame reversed)
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_nonneg D hB hR cap hc frame reversed) (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_sum D hB hR cap hc frame reversed)
    L.position D.rho D.radius_nonneg hsmall
  · intro k
    exact L.anchor_distances hR (layout_check_all j) (angles j) cap hc offset
      hb hd (pairs k).1 (pairs k).2
  · exact L.rods_from_cover (layout_check_all j)

end
end Separator

namespace Ear
open B13Transport.Ear
open Residual.B13EarData
open Residual.B13SeparatorData (U cap slack pairs)
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R}
    {hB : D.B=13} {frame : Fin 13} {reversed : Bool}
    {j : Fin 1113}

abbrev Incidences := DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (layout j) frame reversed

theorem impossible (L : Incidences (D := D) (hB := hB) (j := j) (frame := frame) (reversed := reversed))
    (hR : R ≤ (upperRadius : ℝ)) : False := by
  have hc : boundaryArcCap ≤ cap := by norm_num [boundaryArcCap, cap]
  let offset : Fin 13 → ℚ := fun i => slack * (i.val : ℚ) / 13
  have hb (i : Fin 13) : (angles j).base i = (i.val : ℚ) * cap - offset i := by
    dsimp [angles, Residual.B13SeparatorData.anglesOf, offset, slack]
    ring
  have hd (i h : Fin 13) : (angles j).displacement i h =
      offset i - ((13 : ℚ) * cap - 1) * (if h.val < i.val then 1 else 0) := by
    dsimp [angles, Residual.B13SeparatorData.anglesOf, offset, slack]
    ring
  have hsmall : D.rho ≤ (U : ℝ) := by
    have hu := D.rho_lt.trans_le hR
    simpa only [upperRadius, U] using hu.le
  apply Residual.B13EarExclusion.not_realizable j (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB cap frame reversed)
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_nonneg D hB hR cap hc frame reversed) (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_sum D hB hR cap hc frame reversed)
    L.position D.rho D.radius_nonneg hsmall
  · intro k
    exact L.anchor_distances hR (layout_check_all j) (angles j) cap hc offset
      hb hd (pairs k).1 (pairs k).2
  · exact L.rods_from_cover (layout_check_all j)

end
end Ear

end DiskCovering.N21.Lower.Classification.B13ResidualCyclicTransport
