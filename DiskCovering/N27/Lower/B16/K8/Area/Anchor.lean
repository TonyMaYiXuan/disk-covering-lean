module

public import DiskCovering.N27.Lower.B16.K8.Area.RowGeometry
meta import DiskCovering.N27.Lower.B16.K8.Area.RowGeometry
public import DiskCovering.N27.Lower.B16.Elimination.EightRelabel
meta import DiskCovering.N27.Lower.B16.Elimination.EightRelabel
public import DiskCovering.N27.Lower.Classification.Bundle06
meta import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
meta import DiskCovering.N27.Lower.Classification.ShortPathBounds
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
meta import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Elimination.Residual.B16EightRelabel
open scoped BigOperators

def mirror (reverse : Bool) (p : Point) : Point := if reverse then (p.1,-p.2) else p

theorem mirror_unit (r : Bool) (p : Point) : sqNorm (mirror r p)=sqNorm p := by
  cases r <;> simp [mirror,sqNorm]

theorem mirror_distance (r : Bool) (p q : Point) :
    sqDist (mirror r p) (mirror r q)=sqDist p q := by
  cases r <;> dsimp [mirror,sqDist] ; ring

private theorem frame_gaps : ∀ r : Bool, ∀ b : Fin 16,
    let d : Data := ⟨r,b,false,0⟩
    Function.Bijective (gap d) ∧ ∀ i,
      if r then gap d i = anchor d (successor i) ∧ successor (gap d i) = anchor d i
      else gap d i = anchor d i ∧ successor (gap d i) = anchor d (successor i) := by
  native_decide

private theorem reflected_cross (r : Bool) (a b : Point) :
    cross (mirror r a) (mirror r b) = if r then cross b a else cross a b := by
  cases r <;> dsimp [mirror,cross] ; ring

theorem frame_area (r : Data) (q : Fin 16 → Point) :
    area16 (fun i => mirror r.ownerReverse (q (anchor r i))) = area16 q := by
  have hp := frame_gaps r.ownerReverse r.ownerBase
  have hx (i : Fin 16) :
      cross (mirror r.ownerReverse (q (anchor r i)))
        (mirror r.ownerReverse (q (anchor r (successor i)))) =
      cross (q (gap r i)) (q (successor (gap r i))) := by
    have hf : (if r.ownerReverse then
        gap r i=anchor r (successor i) ∧ successor (gap r i)=anchor r i
        else gap r i=anchor r i ∧ successor (gap r i)=anchor r (successor i)) := hp.2 i
    rw [reflected_cross]
    cases h : r.ownerReverse <;> simp only [h,ite_true,ite_false,Bool.false_eq_true] at hf ⊢ <;>
      rw [hf.2,hf.1]
  unfold area16
  simp only [hx]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective (gap r) hp.1)
    (fun i => cross (q i) (q (successor i)))

private theorem sines :
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (465791/1000000) (4491296/10000000) 1 = true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (2279/10000) (225931/1000000) 1 = true := by native_decide

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card=16)

def actualAnchor (i : Fin 16) := C.ownerCycle.switch (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB i)
def actualOwner (i : Fin 16) := C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB i)
def actualGap (i : Fin 16) := C.responsibilityAngle (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB (successor i))

private theorem index_next (i : Fin 16) :
    C.ownerCycle.next (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB i) =
      DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB (successor i) := by
  simpa only [rotate_owner,show nextOwner = successor from rfl] using
    DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex_rotate C hB i

theorem actual_arms (i : Fin 16) :
    sqDist (actualAnchor C hB i) (C.centers (actualOwner C hB i)) ≤ C.coveringRadius^2 ∧
    sqDist (actualAnchor C hB i) (C.centers (actualOwner C hB (successor i))) ≤
      C.coveringRadius^2 := by
  have hs := C.ownerCycle.switch_cells (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB i)
  exact ⟨cell_distance_le C.covers_actual hs.1,by
    simpa only [actualAnchor,actualOwner,index_next] using cell_distance_le C.covers_actual hs.2⟩

private theorem cross_gap (i : Fin 16) :
    cross (actualAnchor C hB i) (actualAnchor C hB (successor i)) =
      Real.sin (actualGap C hB i) := by
  let j := DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB (successor i)
  have he : actualAnchor C hB i = DiskCovering.Geometry.Radial.BoundaryCenterWinding.arcStart C.ownerCycle j := by
    change C.ownerCycle.switch _ = _
    rw [DiskCovering.Geometry.Radial.BoundaryCenterWinding.switch_eq_arcStart_next,index_next]
  rw [he]
  change cross (boundaryPoint (C.ownerCycle.turns j.castSucc))
    (boundaryPoint (C.ownerCycle.turns j.succ)) = Real.sin (2*(Real.pi*
      (C.ownerCycle.turns j.succ-C.ownerCycle.turns j.castSucc)))
  rw [show 2*(Real.pi*(C.ownerCycle.turns j.succ-C.ownerCycle.turns j.castSucc)) =
    2*Real.pi*C.ownerCycle.turns j.succ-2*Real.pi*C.ownerCycle.turns j.castSucc by ring,
    Real.sin_sub]
  dsimp [cross,boundaryPoint]
  ring

theorem actual_lower : (30323/10000 : ℝ) < area16 (actualAnchor C hB) := by
  let cap : ℝ := 465791/1000000
  have hcap : ∀ i, 0 ≤ actualGap C hB i ∧ actualGap C hB i ≤ cap := by
    intro i
    refine ⟨(C.responsibilityAngle_pos _).le,?_⟩
    have ht := C.ownerPhase_step_tight (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB (successor i))
    dsimp [DiskCovering.N27.Lower.Classification.ActualCompetitor.ownerPhase,DiskCovering.N27.Lower.Classification.ActualCompetitor.responsibilityAngle,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc,cap,actualGap] at ht ⊢
    linarith
  have hsum : (∑ i, actualGap C hB i) = 2*Real.pi := by
    let e := Equiv.ofBijective successor (show Function.Bijective successor by decide)
    have a := Equiv.sum_comp e (fun i => C.responsibilityAngle (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB i))
    have b := Equiv.sum_comp (finCongr (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerCount C hB).symm) C.responsibilityAngle
    exact a.trans (b.trans C.responsibilityAngle_sum)
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have h₁ : (4491296/10000000 : ℝ) ≤ Real.sin cap := by
    simpa only [cap,Rat.cast_div,Rat.cast_ofNat] using
      (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ sines.1).1
  have h₂ : (225931/1000000 : ℝ) ≤ Real.sin (2279/10000 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ sines.2).1
  have hm : Real.sin (2279/10000 : ℝ) ≤ Real.sin (2*Real.pi-13*cap) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by dsimp [cap]; linarith)
      (by dsimp [cap]; linarith)
  have hs := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (actualGap C hB) 13
    (show 0≤cap by norm_num [cap]) (by dsimp [cap]; linarith) hcap hsum
    (by dsimp [cap]; linarith) (by dsimp [cap]; linarith)
  unfold area16
  simp only [cross_gap]
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [h₁,h₂,hm,hs]

end
end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
