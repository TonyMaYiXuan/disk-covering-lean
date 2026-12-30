module

public import DiskCovering.N21.Lower.Classification.B14WheelTransport
public import DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork

@[expose] public section

/-! Physical six-wheel residual transport in one actual common cyclic frame. -/
namespace DiskCovering.N21.Lower.Classification.B14CyclicTransport
open DiskCovering.N21.Lower.Residual
open scoped BigOperators

namespace Wheel
open DiskCovering.N21.Lower.Classification.B14WheelTransport
open Residual.B14WheelData
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R}
    {hB : D.B=14} {frame : Fin 14} {reversed : Bool}

theorem easy_impossible (j : Fin 9)
    (L : DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (layout (easyIndex j)) frame reversed)
    (hR : R ≤ (upperRadius : ℝ)) : False := by
  let a := Residual.B14Common.angles (easy j).response
  have hc : boundaryArcCap ≤ Residual.B14Common.cap := by
    norm_num [boundaryArcCap,Residual.B14Common.cap]
  let offset : Fin 14 → ℚ := fun i => Residual.B14Common.slack * (i.val : ℚ) / 14
  have hb (i : Fin 14) : a.base i =
      (i.val : ℚ) * Residual.B14Common.cap - offset i := by
    dsimp [a,Residual.B14Common.angles,offset,Residual.B14Common.slack]
    ring
  have hd (i h : Fin 14) : a.displacement i h =
      offset i - ((14 : ℚ) * Residual.B14Common.cap - 1) *
        (if h.val < i.val then 1 else 0) := by
    dsimp [a,Residual.B14Common.angles,offset,Residual.B14Common.slack]
    ring
  have hcap (i : Fin 14) :
      DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB Residual.B14Common.cap frame reversed i ≤ (Residual.CappedMatrix.cap : ℝ) := by
    have h := DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_le D hB hR Residual.B14Common.cap hc frame reversed i
    norm_num [Residual.B14Common.cap,Residual.CappedMatrix.cap] at h ⊢
    exact h
  have hsmall : D.rho ≤ (Residual.B14Common.U : ℝ) := by
    have h := D.rho_lt.trans_le hR
    simpa only [upperRadius,Residual.B14Common.U] using h.le
  refine Residual.B14WheelExclusion.easy_not_realizable j (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB Residual.B14Common.cap frame reversed)
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_nonneg D hB hR Residual.B14Common.cap hc frame reversed) hcap
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_sum D hB hR Residual.B14Common.cap hc frame reversed)
    L.position D.rho D.radius_nonneg hsmall ?_ ?_
  · intro k
    exact L.anchor_distances hR (layout_check_all (easyIndex j)) a
      Residual.B14Common.cap hc offset hb hd (Residual.B14Common.pairs k).1 (Residual.B14Common.pairs k).2
  · exact L.rods_from_cover (layout_check_all (easyIndex j))

theorem strong_impossible (j : Fin 3)
    (L : DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (layout (strongIndex j)) frame reversed)
    (hR : R ≤ (upperRadius : ℝ)) : False := by
  have hc : boundaryArcCap ≤ arcCap := by norm_num [boundaryArcCap,arcCap]
  let offset : Fin 14 → ℚ := fun i => (i.val : ℚ) * arcCap - referencePrefix j i
  have hb (i : Fin 14) : (strongAngles j).base i =
      (i.val : ℚ) * arcCap - offset i := by
    dsimp [strongAngles,offset]
    ring
  have hd (i h : Fin 14) : (strongAngles j).displacement i h =
      offset i - ((14 : ℚ) * arcCap - 1) *
        (if h.val < i.val then 1 else 0) := rfl
  have hcap (i : Fin 14) :
      DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB arcCap frame reversed i ≤ (deficitCap : ℝ) := by
    have h := DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_le D hB hR arcCap hc frame reversed i
    simpa only [deficitCap, slack, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat] using h
  have hsmall : D.rho ≤ (Residual.B14Common.U : ℝ) := by
    have h := D.rho_lt.trans_le hR
    simpa only [upperRadius,Residual.B14Common.U] using h.le
  refine Residual.B14WheelExclusion.strong_not_realizable j (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB arcCap frame reversed)
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_nonneg D hB hR arcCap hc frame reversed) hcap
    (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit_sum D hB hR arcCap hc frame reversed)
    L.position D.rho D.radius_nonneg hsmall ?_ ?_
  · intro k
    exact L.anchor_distances hR (layout_check_all (strongIndex j))
      (strongAngles j) arcCap hc offset hb hd
      (Residual.B14Common.pairs k).1 (Residual.B14Common.pairs k).2
  · exact L.rods_from_cover (layout_check_all (strongIndex j))

theorem impossible (j : Fin 12)
    (L : DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (layout j) frame reversed)
    (hR : R ≤ (upperRadius : ℝ)) : False := by
  by_cases hj : j.val < 9
  · let q : Fin 9 := ⟨j.val,hj⟩
    have he : easyIndex q = j := Fin.ext rfl
    exact easy_impossible q (by rw [he]; exact L) hR
  · let q : Fin 3 := ⟨j.val-9,by omega⟩
    have he : strongIndex q = j := by
      apply Fin.ext
      dsimp [q, strongIndex]
      omega
    exact strong_impossible q (by rw [he]; exact L) hR

end
end Wheel

end DiskCovering.N21.Lower.Classification.B14CyclicTransport
