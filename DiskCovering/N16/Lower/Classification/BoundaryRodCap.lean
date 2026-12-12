module

public import DiskCovering.N16.Lower.Classification.Input
meta import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.Geometry
meta import DiskCovering.N16.Lower.Classification.Geometry
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
meta import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

/-! Four- and six-rod short-arc constants for actual unit-circle anchors. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root

noncomputable section

private theorem fourRod_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (21143/200000) (6164506/10000000) 2 = true := by
  native_decide

private theorem sixRod_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (37566/200000) (9246710/10000000) 2 = true := by
  native_decide

theorem fourRod_sine_margin :
    4*(Input.forceUpper : ℝ) < 2*Real.sin (Real.pi*(21143/100000)) := by
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ fourRod_sine_check).1
  have he : 2*Real.pi*((21143/200000 : ℚ) : ℝ) = Real.pi*(21143/100000 : ℝ) := by
    norm_num
    ring
  rw [he] at h
  norm_num [Input.forceUpper] at h ⊢
  linarith

theorem sixRod_sine_margin :
    6*(Input.forceUpper : ℝ) < 2*Real.sin (Real.pi*(37566/100000)) := by
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sixRod_sine_check).1
  have he : 2*Real.pi*((37566/200000 : ℚ) : ℝ) = Real.pi*(37566/100000 : ℝ) := by
    norm_num
    ring
  rw [he] at h
  norm_num [Input.forceUpper] at h ⊢
  linarith

/-- On the unit circle, a chord below the `c` chord cannot connect two
    points whose forward arc lies in `[c,1-c]`. -/
theorem shortArc_of_sine (c δ : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 1/2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hbranch : δ < 1-c)
    (hsin : Real.sin (Real.pi*δ) < Real.sin (Real.pi*c)) : δ < c :=
  Geometry.FiniteComplex.FiniteRodArc.shortArc_of_sine c δ hc0 hc2 hδ0 hδ1 hbranch hsin

/-- A real rod path bounds the forward anchor arc once its long branch is
    excluded by the actual responsibility-arc budget. -/
theorem shortArc_of_rod_length (n : ℕ) (c ρ u v : ℝ)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 1/2) (_hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (Input.forceUpper : ℝ))
    (hδ0 : 0 ≤ v-u) (hδ1 : v-u ≤ 1) (hbranch : v-u < 1-c)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ n*ρ)
    (hmargin : (n : ℝ)*(Input.forceUpper : ℝ) < 2*Real.sin (Real.pi*c)) :
    v-u < c :=
  Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length n (Input.forceUpper : ℝ) c ρ u v
    hc0 hc2 hρ hδ0 hδ1 hbranch hrod hmargin

theorem fourRod_shortArc (ρ u v : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (Input.forceUpper : ℝ))
    (hδ0 : 0 ≤ v-u) (hδ1 : v-u ≤ 1) (hbranch : v-u < 1-21143/100000)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 4*ρ) :
    v-u < 21143/100000 := by
  exact shortArc_of_rod_length 4 _ ρ u v (by norm_num) (by norm_num) hρ0 hρ
    hδ0 hδ1 hbranch hrod fourRod_sine_margin

theorem sixRod_shortArc (ρ u v : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (Input.forceUpper : ℝ))
    (hδ0 : 0 ≤ v-u) (hδ1 : v-u ≤ 1) (hbranch : v-u < 1-37566/100000)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 6*ρ) :
    v-u < 37566/100000 := by
  exact shortArc_of_rod_length 6 _ ρ u v (by norm_num) (by norm_num) hρ0 hρ
    hδ0 hδ1 hbranch hrod sixRod_sine_margin

end
end DiskCovering.N16.Lower.Classification
