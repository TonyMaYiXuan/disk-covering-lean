module

public import DiskCovering.N27.Lower.Classification.BoundaryLabels
meta import DiskCovering.N27.Lower.Classification.BoundaryLabels
public import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalParent
meta import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalParent
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
meta import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open UnitDiskVoronoi PhaseClosure
open scoped BigOperators

def successor (i : Fin 17) : Fin 17 := i+1

private theorem rotate_owner (i : Fin 17) : successor i = finRotate 17 i := by
  apply Fin.ext
  simp [successor,Fin.val_add]

noncomputable def area17 (q : Fin 17 → Point) : ℝ :=
  (1/2 : ℝ)* ∑ i : Fin 17, cross (q i) (q (successor i))

noncomputable def mirror (r : Bool) (p : Point) : Point := if r then (p.1,-p.2) else p

theorem mirror_norm (r : Bool) (p : Point) : sqNorm (mirror r p) = sqNorm p := by
  cases r <;> simp [mirror,sqNorm]

theorem mirror_dist (r : Bool) (a b : Point) :
    sqDist (mirror r a) (mirror r b) = sqDist a b := by
  cases r
  · rfl
  · dsimp [mirror,sqDist]
    ring

private theorem frame_laws : ∀ base : Fin 17, ∀ r : Bool,
    Function.Bijective (OwnerFrames.gap base r) ∧ ∀ i : Fin 17,
    (if r then OwnerFrames.gap base r i = OwnerFrames.anchor base r (successor i) ∧
      successor (OwnerFrames.gap base r i) = OwnerFrames.anchor base r i
     else OwnerFrames.gap base r i = OwnerFrames.anchor base r i ∧
      successor (OwnerFrames.gap base r i) = OwnerFrames.anchor base r (successor i)) ∧
    ((OwnerFrames.owner base r i = OwnerFrames.anchor base r i ∧
      OwnerFrames.owner base r (successor i) = successor (OwnerFrames.anchor base r i)) ∨
     (OwnerFrames.owner base r (successor i) = OwnerFrames.anchor base r i ∧
      OwnerFrames.owner base r i = successor (OwnerFrames.anchor base r i))) := by native_decide

private theorem symcross (r : Bool) (a b : Point) :
    cross (mirror r a) (mirror r b) = if r then cross b a else cross a b := by
  cases r
  · rfl
  · dsimp [mirror,cross]
    ring

theorem frame_area (base : Fin 17) (r : Bool) (q : Fin 17 → Point) :
    area17 (fun i => mirror r (q (OwnerFrames.anchor base r i))) = area17 q := by
  have hb := frame_laws base r
  have h (i : Fin 17) : cross (mirror r (q (OwnerFrames.anchor base r i)))
      (mirror r (q (OwnerFrames.anchor base r (successor i)))) =
    cross (q (OwnerFrames.gap base r i)) (q (successor (OwnerFrames.gap base r i))) := by
    have e := (hb.2 i).1
    rw [symcross]
    cases hr : r <;> simp only [hr,ite_true,Bool.false_eq_true,ite_false] at e ⊢ <;> rw [e.2,e.1]
  unfold area17
  simp only [h]
  apply congrArg (fun a : ℝ => (1/2 : ℝ)*a)
  exact Equiv.sum_comp (Equiv.ofBijective (OwnerFrames.gap base r) hb.1)
    (fun i => cross (q i) (q (successor i)))

theorem frame_arms (base : Fin 17) (r : Bool) (i : Fin 17) :
    (OwnerFrames.owner base r i = OwnerFrames.anchor base r i ∧
      OwnerFrames.owner base r (successor i) = successor (OwnerFrames.anchor base r i)) ∨
    (OwnerFrames.owner base r (successor i) = OwnerFrames.anchor base r i ∧
      OwnerFrames.owner base r i = successor (OwnerFrames.anchor base r i)) :=
  ((frame_laws base r).2 i).2

private theorem sines :
    RationalTrig.checkSinRadian (465791/1000000) (4491296/10000000) 1 = true ∧
    RationalTrig.checkSinRadian (2279/10000) (225931/1000000) 1 = true := by native_decide

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card=17)

def actualAnchor (i : Fin 17) := C.ownerCycle.switch (BoundaryLabels.ownerIndex C hB i)
def actualOwner (i : Fin 17) := C.ownerCycle.owner (BoundaryLabels.ownerIndex C hB i)
def actualGap (i : Fin 17) := C.responsibilityAngle (BoundaryLabels.ownerIndex C hB (successor i))

theorem index_next (i : Fin 17) :
    C.ownerCycle.next (BoundaryLabels.ownerIndex C hB i) =
      BoundaryLabels.ownerIndex C hB (successor i) := by
  simpa only [← rotate_owner] using BoundaryLabels.ownerIndex_rotate C hB i

theorem actual_arms (i : Fin 17) :
    sqDist (actualAnchor C hB i) (C.centers (actualOwner C hB i)) ≤ C.coveringRadius^2 ∧
    sqDist (actualAnchor C hB i) (C.centers (actualOwner C hB (successor i))) ≤
      C.coveringRadius^2 := by
  have hs := C.ownerCycle.switch_cells (BoundaryLabels.ownerIndex C hB i)
  exact ⟨cell_distance_le C.covers_actual hs.1,by
    simpa only [actualAnchor,actualOwner,index_next] using cell_distance_le C.covers_actual hs.2⟩

theorem cross_gap (i : Fin 17) :
    cross (actualAnchor C hB i) (actualAnchor C hB (successor i)) =
      Real.sin (actualGap C hB i) := by
  let j := BoundaryLabels.ownerIndex C hB (successor i)
  have he : actualAnchor C hB i = BoundaryCenterWinding.arcStart C.ownerCycle j := by
    change C.ownerCycle.switch _ = _
    rw [BoundaryCenterWinding.switch_eq_arcStart_next,index_next]
  rw [he]
  change cross (boundaryPoint (C.ownerCycle.turns j.castSucc))
    (boundaryPoint (C.ownerCycle.turns j.succ)) = Real.sin (2*(Real.pi*
      (C.ownerCycle.turns j.succ-C.ownerCycle.turns j.castSucc)))
  rw [show 2*(Real.pi*(C.ownerCycle.turns j.succ-C.ownerCycle.turns j.castSucc)) =
    2*Real.pi*C.ownerCycle.turns j.succ-2*Real.pi*C.ownerCycle.turns j.castSucc by ring,
    Real.sin_sub]
  dsimp [cross,boundaryPoint]
  ring

theorem actual_lower : (30323/10000 : ℝ) < area17 (actualAnchor C hB) := by
  let cap : ℝ := 465791/1000000
  have hcap : ∀ i, 0 ≤ actualGap C hB i ∧ actualGap C hB i ≤ cap := by
    intro i
    refine ⟨(C.responsibilityAngle_pos _).le,?_⟩
    have ht := C.ownerPhase_step_tight (BoundaryLabels.ownerIndex C hB (successor i))
    dsimp [ActualCompetitor.ownerPhase,ActualCompetitor.responsibilityAngle,
      RadialBoundaryCycle.BoundaryCycle.halfArc,cap,actualGap] at ht ⊢
    linarith
  have hsum : (∑ i, actualGap C hB i) = 2*Real.pi := by
    let e := Equiv.ofBijective successor (show Function.Bijective successor by decide)
    have a := Equiv.sum_comp e (fun i => C.responsibilityAngle (BoundaryLabels.ownerIndex C hB i))
    have b := Equiv.sum_comp (finCongr (BoundaryLabels.ownerCount C hB).symm) C.responsibilityAngle
    exact a.trans (b.trans C.responsibilityAngle_sum)
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have h₁ : (4491296/10000000 : ℝ) ≤ Real.sin cap := by
    simpa only [cap,Rat.cast_div,Rat.cast_ofNat] using
      (RationalTrig.sinRadianBounds_sound _ _ _ sines.1).1
  have h₂ : (225931/1000000 : ℝ) ≤ Real.sin (2279/10000 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (RationalTrig.sinRadianBounds_sound _ _ _ sines.2).1
  have hm : Real.sin (2279/10000 : ℝ) ≤ Real.sin (2*Real.pi-13*cap) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by dsimp [cap]; linarith)
      (by dsimp [cap]; linarith)
  have hs := CircleAnchorArea.sineArea_lower_two_pi_concave (actualGap C hB) 13
    (show 0≤cap by norm_num [cap]) (by dsimp [cap]; linarith) hcap hsum
    (by dsimp [cap]; linarith) (by dsimp [cap]; linarith)
  unfold area17
  simp only [cross_gap]
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [h₁,h₂,hm,hs]

end
end DiskCovering.N27.Classification.Area17
