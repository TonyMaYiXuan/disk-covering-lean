module

public import DiskCovering.N27.Lower.Classification.SupportHemisphere
public import DiskCovering.N27.Lower.Classification.ShellArcData
public import DiskCovering.N27.Lower.Classification.ShortPathBounds

@[expose] public section

/-! The short owner-arc obstruction keeps the seam and both closed
endpoints. An arc of FIVE owner gaps can contain SIX different owners.
Thus the B17 jump of twelve is included, once a support lift has placed
all remaining supports in its complementary five-gap arc. -/
namespace DiskCovering.N27.Classification.SupportOwnerArc

open UnitDiskVoronoi CentralPatchBoundary PolarChordDistance ShortPaths
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem position_eq {n : ℕ} (a b : Fin n) :
    ShellArcData.position a b =
      if a.val ≤ b.val then b.val-a.val else n-(a.val-b.val) := by
  unfold ShellArcData.position
  by_cases hab : a.val ≤ b.val
  · rw [ite_eq_left hab]
    have he : b.val+n-a.val = (b.val-a.val)+n := by omega
    rw [he,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_right hab,Nat.mod_eq_of_lt (by omega : b.val+n-a.val < n)]
    omega

theorem ownerPhase_monotone : Monotone C.ownerPhase := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (C.ownerCycle.turns_strict.monotone hab)
    (by positivity : 0 ≤ 2*Real.pi)

/-- One lift relative to a fixed real owner anchor. This adds a full
period exactly when crossing the original owner-cycle seam. -/
def phaseLift (base i : Fin C.ownerCycle.count) : ℝ :=
  C.ownerPhase i.succ + if i.val < base.val then 2*Real.pi else 0

theorem phaseLift_point (base i : Fin C.ownerCycle.count) :
    ActualPhaseNetwork.anchor C i = polarPoint 1 (phaseLift C base i) := by
  have hbase : ActualPhaseNetwork.anchor C i = polarPoint 1 (C.ownerPhase i.succ) := by
    simp only [ActualPhaseNetwork.anchor,RadialBoundaryCycle.BoundaryCycle.switch,
      ActualCompetitor.ownerPhase,boundaryPoint,polarPoint,one_mul]
  rw [hbase]
  by_cases hi : i.val < base.val
  · simp only [phaseLift,ite_eq_left hi,polarPoint,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · simp only [phaseLift,ite_eq_right hi,add_zero]

theorem phaseLift_bounds (base i : Fin C.ownerCycle.count) :
    0 ≤ phaseLift C base i-C.ownerPhase base.succ ∧
      phaseLift C base i-C.ownerPhase base.succ ≤
        (ShellArcData.position base i : ℝ)*gapCap := by
  by_cases hi : i.val < base.val
  · have h0 := ownerPhase_monotone C
      (show (0 : Fin (C.ownerCycle.count+1)) ≤ i.succ by simp)
    have hlast := ownerPhase_monotone C
      (show base.succ ≤ Fin.last C.ownerCycle.count by
        change base.val+1 ≤ C.ownerCycle.count
        omega)
    have hup := C.ownerPhase_complement_bound i.succ base.succ (by
      change i.val+1 ≤ base.val+1
      omega)
    have hind : C.ownerCycle.count-(base.succ.val-i.succ.val) =
        ShellArcData.position base i := by
      rw [position_eq,ite_eq_right (by omega : ¬ base.val ≤ i.val)]
      simp only [Fin.val_succ]
      omega
    rw [hind] at hup
    simp only [phaseLift,ite_eq_left hi]
    exact ⟨by linarith [C.ownerPhase_period],by linarith only [hup]⟩
  · have hge : base.val ≤ i.val := by omega
    have hlo := ownerPhase_monotone C
      (show base.succ ≤ i.succ by change base.val+1 ≤ i.val+1; omega)
    have hup := C.ownerPhase_difference_bound base.succ i.succ (by
      change base.val+1 ≤ i.val+1
      omega)
    have hind : i.succ.val-base.succ.val = ShellArcData.position base i := by
      rw [position_eq,ite_eq_left hge]
      simp only [Fin.val_succ]
      omega
    rw [hind] at hup
    simp only [phaseLift,ite_eq_right hi,add_zero]
    exact ⟨sub_nonneg.mpr hlo,hup⟩

/-- A complete actual support family cannot fit in a closed owner arc
with five gaps, irrespective of how its shell supports were ordered. -/
theorem not_in_five_gap_arc (D : Data C.centers C.block)
    (base : Fin C.ownerCycle.count)
    (hall : ∀ j : Fin D.size,
      ShellArcData.position base (C.supportCycleIndex D j) ≤ 5) : False := by
  let L := C.ownerPhase base.succ
  let u := polarPoint (-1) (L+Real.pi/2)
  apply C.support_anchors_not_in_closed_hemisphere D u
    (by simp only [u,sqNorm_polarPoint]; norm_num)
  intro j
  let θ := phaseLift C base (C.supportCycleIndex D j)
  have hb := phaseLift_bounds C base (C.supportCycleIndex D j)
  have hcount : (ShellArcData.position base (C.supportCycleIndex D j) : ℝ) ≤ 5 := by
    exact_mod_cast hall j
  have hwidth : θ-L ≤ 5*gapCap :=
    hb.2.trans (mul_le_mul_of_nonneg_right hcount (by norm_num [gapCap]))
  have hlow : 0 ≤ θ-L := hb.1
  have hsmall : 5*gapCap < Real.pi := by
    norm_num [gapCap]
    linarith [Real.pi_gt_three]
  have hcos : 0 ≤ Real.cos ((L+Real.pi/2)-θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  rw [phaseLift_point C base (C.supportCycleIndex D j)]
  change dot (polarPoint 1 θ) (polarPoint (-1) (L+Real.pi/2)) ≤ 0
  rw [dot_polarPoint]
  nlinarith only [hcos]



end
end DiskCovering.N27.Classification.SupportOwnerArc
