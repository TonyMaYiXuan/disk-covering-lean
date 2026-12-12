module

public import DiskCovering.N27.Lower.B14.K9.Bundle00
meta import DiskCovering.N27.Lower.B14.K9.Bundle00
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
meta import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross sqNorm)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Classification.NineShellLabels
open scoped BigOperators

private theorem checked_sines :
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (465791/1000000) (4491296/10000000) 1 = true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (2279/10000) (225931/1000000) 1 = true := by native_decide

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def actualAnchor (hB : C.owners.card = 14) (i : Fin 14) : Point :=
  C.ownerCycle.switch (ownerIndex C hB i)

theorem actualAnchor_unit (hB : C.owners.card = 14) (i : Fin 14) :
    sqNorm (actualAnchor C hB i) = 1 := C.ownerCycle.switch_unit _

theorem anchor_cross_gap (hB : C.owners.card = 14) (i : Fin 14) :
    cross (actualAnchor C hB i) (actualAnchor C hB (ownerNext i)) =
      Real.sin (gaps C hB i) := by
  let j := ownerIndex C hB (ownerNext i)
  have he : actualAnchor C hB i = DiskCovering.Geometry.Radial.BoundaryCenterWinding.arcStart C.ownerCycle j := by
    change C.ownerCycle.switch _ = _
    rw [DiskCovering.Geometry.Radial.BoundaryCenterWinding.switch_eq_arcStart_next, ownerIndex_next]
  rw [he]
  change cross (boundaryPoint (C.ownerCycle.turns j.castSucc))
    (boundaryPoint (C.ownerCycle.turns j.succ)) = Real.sin (2*(Real.pi*
      (C.ownerCycle.turns j.succ-C.ownerCycle.turns j.castSucc)))
  rw [show 2*(Real.pi*(C.ownerCycle.turns j.succ-C.ownerCycle.turns j.castSucc)) =
    2*Real.pi*C.ownerCycle.turns j.succ-2*Real.pi*C.ownerCycle.turns j.castSucc by ring,
    Real.sin_sub]
  dsimp [cross,boundaryPoint]
  ring

/-- Sharp concave two-endpoint bound on the actual fourteen switch gaps.
The same anchors appear in their signed order and in all boundary rods. -/
theorem anchor_area_lower (hB : C.owners.card = 14) :
    (30323/10000 : ℝ) < Energy.Analytic.CircleAnchorArea.area ownerNext (actualAnchor C hB) := by
  let cap : ℝ := 465791 / 1000000
  have hg := K9.Classification.NineShellLabels.gaps_domain C hB
  have hcap0 : 0 ≤ cap := by norm_num [cap]
  have hπlo := Real.pi_gt_d20
  have hπhi := Real.pi_lt_d20
  have hl : (13 : ℝ)*cap ≤ 2*Real.pi := by dsimp [cap]; linarith
  have hu : 2*Real.pi ≤ (14 : ℝ)*cap := by dsimp [cap]; linarith
  have h1 := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ checked_sines.1
  have h2 := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ checked_sines.2
  have hc : (4491296/10000000 : ℝ) ≤ Real.sin cap := by
    simpa only [cap,Rat.cast_div,Rat.cast_ofNat] using h1.1
  have hsmall : (225931/1000000 : ℝ) ≤ Real.sin (2279/10000 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h2.1
  have hm : Real.sin (2279/10000 : ℝ) ≤ Real.sin (2*Real.pi-13*cap) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by dsimp [cap]; linarith)
      (by dsimp [cap]; linarith)
  have hg' : ∀ i, 0 ≤ gaps C hB i ∧ gaps C hB i ≤ cap := by
    intro i
    simpa only [angleCap,cap,Rat.cast_div,Rat.cast_ofNat] using hg.1 i
  have hs := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (gaps C hB) 13
    hcap0 (by dsimp [cap]; linarith) hg' hg.2 hl hu
  have he : Energy.Analytic.CircleAnchorArea.area ownerNext (actualAnchor C hB) =
      (1/2 : ℝ) * ∑ i : Fin 14, Real.sin (gaps C hB i) := by
    unfold Energy.Analytic.CircleAnchorArea.area
    simp only [anchor_cross_gap]
  rw [he]
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hc,hsmall,hm,hs]

end
end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
