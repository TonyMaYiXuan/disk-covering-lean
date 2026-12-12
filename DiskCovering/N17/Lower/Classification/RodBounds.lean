module

public import DiskCovering.N17.Lower.Classification.ArcBounds
meta import DiskCovering.N17.Lower.Classification.ArcBounds
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
meta import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

/-! The 17-disk four- and six-rod constants, using the shared rod/arc
semantics and the actual structural radius bound. -/
namespace DiskCovering.N17.Lower.Classification.RodBounds
open Geometry.Basic (length vsub)

open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteRodArc
noncomputable section

private theorem four_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (20370 / 200000) (5971492 / 10000000) 2 = true := by
  native_decide

private theorem six_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (35330 / 200000) (8956651 / 10000000) 2 = true := by
  native_decide

theorem four_sine_margin :
    4 * structuralUpper < 2 * Real.sin (Real.pi * (20370 / 100000)) := by
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ four_sine_check).1
  have he : 2 * Real.pi * ((20370 / 200000 : ℚ) : ℝ) =
      Real.pi * (20370 / 100000 : ℝ) := by norm_num; ring
  rw [he] at h
  norm_num [structuralUpper] at h ⊢
  linarith

theorem six_sine_margin :
    6 * structuralUpper < 2 * Real.sin (Real.pi * (35330 / 100000)) := by
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ six_sine_check).1
  have he : 2 * Real.pi * ((35330 / 200000 : ℚ) : ℝ) =
      Real.pi * (35330 / 100000 : ℝ) := by norm_num; ring
  rw [he] at h
  norm_num [structuralUpper] at h ⊢
  linarith

theorem four_rod_short_arc (ρ u v : ℝ) (hρ : ρ ≤ structuralUpper)
    (hδ0 : 0 ≤ v - u) (hδ1 : v - u ≤ 1)
    (hbranch : v - u < 1 - 20370 / 100000)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 4 * ρ) :
    v - u < 20370 / 100000 :=
  shortArc_of_rod_length 4 structuralUpper _ ρ u v (by norm_num) (by norm_num)
    hρ hδ0 hδ1 hbranch hrod four_sine_margin

theorem six_rod_short_arc (ρ u v : ℝ) (hρ : ρ ≤ structuralUpper)
    (hδ0 : 0 ≤ v - u) (hδ1 : v - u ≤ 1)
    (hbranch : v - u < 1 - 35330 / 100000)
    (hrod : length (vsub (boundaryPoint u) (boundaryPoint v)) ≤ 6 * ρ) :
    v - u < 35330 / 100000 :=
  shortArc_of_rod_length 6 structuralUpper _ ρ u v (by norm_num) (by norm_num)
    hρ hδ0 hδ1 hbranch hrod six_sine_margin

end
end DiskCovering.N17.Lower.Classification.RodBounds
