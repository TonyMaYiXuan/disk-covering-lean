module

public import DiskCovering.N23.Lower.Classification.SharedEarPatchPairGeometry
public import DiskCovering.N23.Lower.Classification.SharedEarPhaseExact
public import DiskCovering.N23.Lower.Classification.SharedNormalPatchGeometry
public import DiskCovering.N23.Lower.Geometry.SharedEarMixedPath
public import DiskCovering.N23.Lower.Residual.R1.CappedMixedBudget

@[expose] public section

/-! Mixed-route bounds on the original shared short ears. Both routes
use the same original points and the same root phases. -/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedEarPhase
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem patch_phase_net_at (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {e : ℝ} (he : 0 ≤ e) (hek : e ≤ Real.pi*(8/125)) :
    edgeTurn D S f.val-e*edgePhase D S f.val ≤
      ∑ j : Fin 2,exactPort e (8/125) (a (chargeOwner D S hz (.inr (f,j)))) := by
  have h := short_patch_exact_phase_price_at D S hz f hf (ha _) (ha _)
    (hrad _) (hrad _) (by norm_num : (0 : ℝ) < 8/125) he hek
    (by
      have h0 := loss_lower (ha (chargeOwner D S hz (.inr (f,0))))
      have h1 := loss_lower (ha (chargeOwner D S hz (.inr (f,1))))
      change 4 / 125 ≤ loss (a (D.supportOwner (portEdge D S hz f.val 0))) at h0
      change 4 / 125 ≤ loss (a (D.supportOwner (portEdge D S hz f.val 1))) at h1
      linarith only [h0,h1])
  have ht := edgeTurn_le_edgeView D S f.val
  rw [Fin.sum_univ_two]
  change _ ≤ exactPort e (8/125) (a (D.supportOwner (portEdge D S hz f.val 0))) +
    exactPort e (8/125) (a (D.supportOwner (portEdge D S hz f.val 1)))
  linarith only [h,ht]

namespace SharedPatchPair
variable {D S} {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz)

theorem mixed_second_path_at
    (hleft : ShortPatch D S hz P.left) (hright : ShortPatch D S hz P.right)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o))) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val ≤
      basicCapacity .G U (a P.owner)+
        DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (a (chargeOwner D S hz (.inr (P.left,P.leftFar))))+
        DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (a (chargeOwner D S hz (.inr (P.right,P.rightFar)))) := by
  exact P.turns_le_abs.trans (DiskCovering.N23.Lower.Geometry.SharedEarMixedPath.patch_pair
    (ha P.owner) (ha _) (ha _) (hrad P.owner)
    (D.support_witness_shadow_radius_at _ (hrad _))
    (D.support_witness_shadow_radius_at _ (hrad _))
    (P.left_tip_in_owner hleft) P.point_in_owner (P.right_tip_in_owner hright)
    P.left_witness_end (P.left_witness_tip hleft)
    (P.right_witness_tip hright) P.right_witness_end P.left_turn P.right_turn)

theorem mixed_net_at
    (hleft : ShortPatch D S hz P.left) (hright : ShortPatch D S hz P.right)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {α e : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (he : 0 ≤ e)
    (hek : e ≤ Real.pi*(8/125)) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      (α*e)*(edgePhase D S P.left.val+edgePhase D S P.right.val) ≤
      Residual.R1.CappedMixedBudget.sharedValue 2 α e (a P.owner)+
        Residual.R1.CappedMixedBudget.farValue α e
          (a (chargeOwner D S hz (.inr (P.left,P.leftFar))))+
        Residual.R1.CappedMixedBudget.farValue α e
          (a (chargeOwner D S hz (.inr (P.right,P.rightFar)))) := by
  have hl := patch_phase_net_at D S hz P.left hleft a ha hrad he hek
  have hr := patch_phase_net_at D S hz P.right hright a ha hrad he hek
  have hsum (f : PatchFace D S) (j : Fin 2) :
      (∑ k : Fin 2,exactPort e (8/125) (a (chargeOwner D S hz (.inr (f,k)))))=
        exactPort e (8/125) (a (chargeOwner D S hz (.inr (f,j))))+
        exactPort e (8/125) (a (chargeOwner D S hz (.inr (f,otherPort j)))) := by
    fin_cases j <;> simp only [Fin.sum_univ_two,otherPort] <;> norm_num; ring
  rw [hsum P.left P.leftPort] at hl
  rw [hsum P.right P.rightPort,←P.repeated] at hr
  have hfirst := mul_le_mul_of_nonneg_left (add_le_add hl hr) hα.1
  have hsecond := mul_le_mul_of_nonneg_left
    (P.mixed_second_path_at hleft hright a ha hrad) (sub_nonneg.mpr hα.2)
  unfold Residual.R1.CappedMixedBudget.sharedValue Residual.R1.CappedMixedBudget.farValue
  dsimp only [leftFar,rightFar,owner] at *
  nlinarith only [hfirst,hsecond]

end SharedPatchPair

namespace SharedNormalPatch
variable {D S} {hz : ShellNeighbors D S} (P : SharedNormalPatch D S hz)

theorem mixed_second_path_at (hshort : ShortPatch D S hz P.patch)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o))) :
    edgeTurn D S P.normal.val+edgeTurn D S P.patch.val ≤
      basicCapacity .G U (a P.owner)+DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (a P.farOwner) := by
  exact P.turns_le_abs.trans (DiskCovering.N23.Lower.Geometry.SharedEarMixedPath.normal_patch
    (ha P.owner) (ha P.farOwner) (hrad P.owner) (P.far_witness_radius_at (hrad P.farOwner))
    P.normal_end_in_owner P.point_in_owner (P.tip_in_owner hshort)
    (P.far_witness_tip hshort) P.far_witness_end P.ear_turn)

theorem mixed_net_at (hshort : ShortPatch D S hz P.patch)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {α e : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (he : e ∈ Set.Icc (0 : ℝ) (3/10)) (hek : e ≤ Real.pi*(8/125)) :
    edgeTurn D S P.normal.val+edgeTurn D S P.patch.val-
      (α*e)*(edgePhase D S P.normal.val+edgePhase D S P.patch.val) ≤
      Residual.R1.CappedMixedBudget.sharedValue 1 α e (a P.owner)+
        Residual.R1.CappedMixedBudget.farValue α e (a P.farOwner) := by
  have hn := normal_phase_shadow_at D S P.normal (ha P.owner) (hrad P.owner) he
  have hview := edgeTurn_le_edgeView D S P.normal.val
  have hnormal : edgeTurn D S P.normal.val-e*edgePhase D S P.normal.val ≤
      pricedEnvelope .E U e (a P.owner) := by linarith only [hn,hview]
  have hp := patch_phase_net_at D S hz P.patch hshort a ha hrad he.1 hek
  have hsum : (∑ j : Fin 2,exactPort e (8/125)
      (a (chargeOwner D S hz (.inr (P.patch,j)))))=
      exactPort e (8/125) (a (chargeOwner D S hz (.inr (P.patch,P.sharedPort))))+
        exactPort e (8/125) (a P.farOwner) := by
    by_cases hj : P.sharedPort=0
    · simp only [Fin.sum_univ_two,farOwner,farPort,otherPort,hj,ite_true,
        chargeOwner,chargeEdge]
    · have hj1 : P.sharedPort=1 := by omega
      simp only [Fin.sum_univ_two,farOwner,farPort,otherPort,hj1,
        show (1 : Fin 2) ≠ 0 by decide,ite_false,chargeOwner,chargeEdge]
      ring
  rw [hsum,←P.repeated] at hp
  have hfirst := mul_le_mul_of_nonneg_left (add_le_add hnormal hp) hα.1
  have hsecond := mul_le_mul_of_nonneg_left
    (P.mixed_second_path_at hshort a ha hrad) (sub_nonneg.mpr hα.2)
  unfold Residual.R1.CappedMixedBudget.sharedValue Residual.R1.CappedMixedBudget.farValue
  dsimp only [owner,normalEdge,chargeOwner,chargeEdge] at *
  nlinarith only [hfirst,hsecond]

end SharedNormalPatch
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
