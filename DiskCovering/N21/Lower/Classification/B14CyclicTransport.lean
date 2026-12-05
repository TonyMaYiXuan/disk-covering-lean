module

public import DiskCovering.N21.Lower.Classification.B14K7Transport
public import DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork

@[expose] public section

/-! Physical seven-ring residual transport in one actual common cyclic frame. -/
namespace DiskCovering.N21.Classification.B14CyclicTransport
open Residual
open scoped BigOperators

namespace K7
open B14K7Transport
open B14K7Data
open B14Common (U cap slack pairs)
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R}
    {hB : D.B=14} {frame : Fin 14} {reversed : Bool}
    {j : Fin 19800}

abbrev Incidences :=
  CyclicOwnerFaceNetwork.Incidences D hB (layout j) frame reversed

theorem actual_deficit_cap (hR : R ≤ (upperRadius : ℝ)) (i : Fin 14) :
    CyclicBoundary.deficit D hB cap frame reversed i ≤ (CappedMatrix.cap : ℝ) := by
  have hc : boundaryArcCap ≤ cap := by norm_num [boundaryArcCap, cap]
  have hh := CyclicBoundary.deficit_le D hB hR cap hc frame reversed i
  norm_num [cap, CappedMatrix.cap] at hh ⊢
  exact hh

theorem impossible (L : Incidences (D := D) (hB := hB) (j := j) (frame := frame) (reversed := reversed))
    (hR : R ≤ (upperRadius : ℝ)) : False := by
  have hc : boundaryArcCap ≤ cap := by norm_num [boundaryArcCap, cap]
  let offset : Fin 14 → ℚ := fun i => slack * (i.val : ℚ) / 14
  have hb (i : Fin 14) : (angles j).base i = (i.val : ℚ) * cap - offset i := by
    dsimp [angles, B14Common.angles, offset, slack]
    ring
  have hd (i h : Fin 14) : (angles j).displacement i h =
      offset i - ((14 : ℚ) * cap - 1) * (if h.val < i.val then 1 else 0) := by
    dsimp [angles, B14Common.angles, offset, slack]
    ring
  have hsmall : D.rho ≤ (U : ℝ) := by
    have hu := D.rho_lt.trans_le hR
    simpa only [upperRadius, U] using hu.le
  apply B14K7Actual.not_realizable j (CyclicBoundary.deficit D hB cap frame reversed)
    (CyclicBoundary.deficit_nonneg D hB hR cap hc frame reversed) (actual_deficit_cap hR)
    (CyclicBoundary.deficit_sum D hB hR cap hc frame reversed) L.position D.rho D.radius_nonneg hsmall
  · intro k
    exact L.anchor_distances hR (layout_check_all j) (angles j) cap hc offset
      hb hd (pairs k).1 (pairs k).2
  · exact L.rods_from_cover (layout_check_all j)

end
end K7

end DiskCovering.N21.Classification.B14CyclicTransport
