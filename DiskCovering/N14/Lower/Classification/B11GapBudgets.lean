module

public import DiskCovering.N14.Lower.Classification.B11FootprintInput
public import DiskCovering.N14.Lower.Residual.EnergyModel245787
public import DiskCovering.N14.Lower.Residual.EnergyModel189521
public import DiskCovering.N14.Lower.Residual.EnergyModel208689
public import DiskCovering.N14.Lower.Residual.EnergyModel222142
public import DiskCovering.N14.Lower.Residual.EnergyModel195838

@[expose] public section

/-! The original seven B11 subset budgets are proved from the actual rods
and the complete boundary angle domain. The five exclusions here have no
extra gap-budget premise. Geometric classification still constructs their
FullModelRealization; that remaining obligation is not a data field. -/
namespace DiskCovering.N14.Lower.Classification.Residual
open scoped BigOperators
open DiskCovering.N14.Lower.Classification.B11FootprintInput
open DiskCovering.N14.Lower.Classification.RodFootprint DiskCovering.N14.Lower.Classification.ModelInput DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.Rod.BoundaryPhase

namespace Model245787
open DiskCovering.N14.Lower.Residual.Model245787 (bounds impossible_of_gap_budgets masks)

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model245787) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(DiskCovering.N14.Lower.Residual.B11Coordinates.cap : ℝ)-
        (DiskCovering.N14.Lower.Residual.B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 2, i=0 ∨ i=1 := by decide +kernel
  rcases cases k with rfl | rfl
  · have hs := DiskCovering.N14.Lower.Classification.RodFootprint.three_rods R input245787_0 input245787_0_check hρ
    have hcard : (masks 0).card=5 := by decide +kernel
    have he : (∑ i ∈ masks 0, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) =
        input245787_0.turn R.turn := by
      norm_num [masks,DiskCovering.Geometry.Radial.BoundaryPhase.gap,RodFootprint.Input.turn,RodFootprint.Input.frame,input245787_0,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,DiskCovering.N14.Lower.Residual.B11Coordinates.cap,DiskCovering.N14.Lower.Residual.B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]
  · have hs := DiskCovering.N14.Lower.Classification.RodFootprint.three_rods R input245787_1 input245787_1_check hρ
    have hcard : (masks 1).card=5 := by decide +kernel
    have he : (∑ i ∈ masks 1, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) =
        input245787_1.turn R.turn := by
      norm_num [masks,DiskCovering.Geometry.Radial.BoundaryPhase.gap,RodFootprint.Input.turn,RodFootprint.Input.frame,input245787_1,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,DiskCovering.N14.Lower.Residual.B11Coordinates.cap,DiskCovering.N14.Lower.Residual.B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model245787) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model245787

namespace Model189521
open DiskCovering.N14.Lower.Residual.Model189521 (bounds impossible_of_gap_budgets masks)

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model189521) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(DiskCovering.N14.Lower.Residual.B11Coordinates.cap : ℝ)-
        (DiskCovering.N14.Lower.Residual.B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 1, i=0 := by decide +kernel
  rcases cases k with rfl
  · have hs := DiskCovering.N14.Lower.Classification.RodFootprint.two_rods R input189521_0 input189521_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) =
        input189521_0.turn R.turn := by
      norm_num [masks,DiskCovering.Geometry.Radial.BoundaryPhase.gap,RodFootprint.Input.turn,RodFootprint.Input.frame,input189521_0,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,DiskCovering.N14.Lower.Residual.B11Coordinates.cap,DiskCovering.N14.Lower.Residual.B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model189521) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model189521

namespace Model208689
open DiskCovering.N14.Lower.Residual.Model208689 (bounds impossible_of_gap_budgets masks)

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model208689) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(DiskCovering.N14.Lower.Residual.B11Coordinates.cap : ℝ)-
        (DiskCovering.N14.Lower.Residual.B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 1, i=0 := by decide +kernel
  rcases cases k with rfl
  · have hs := DiskCovering.N14.Lower.Classification.RodFootprint.two_rods R input208689_0 input208689_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) =
        input208689_0.turn R.turn := by
      norm_num [masks,DiskCovering.Geometry.Radial.BoundaryPhase.gap,RodFootprint.Input.turn,RodFootprint.Input.frame,input208689_0,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,DiskCovering.N14.Lower.Residual.B11Coordinates.cap,DiskCovering.N14.Lower.Residual.B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model208689) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model208689

namespace Model222142
open DiskCovering.N14.Lower.Residual.Model222142 (bounds impossible_of_gap_budgets masks)

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model222142) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(DiskCovering.N14.Lower.Residual.B11Coordinates.cap : ℝ)-
        (DiskCovering.N14.Lower.Residual.B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 1, i=0 := by decide +kernel
  rcases cases k with rfl
  · have hs := DiskCovering.N14.Lower.Classification.RodFootprint.two_rods R input222142_0 input222142_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) =
        input222142_0.turn R.turn := by
      norm_num [masks,DiskCovering.Geometry.Radial.BoundaryPhase.gap,RodFootprint.Input.turn,RodFootprint.Input.frame,input222142_0,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,DiskCovering.N14.Lower.Residual.B11Coordinates.cap,DiskCovering.N14.Lower.Residual.B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model222142) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model222142

namespace Model195838
open DiskCovering.N14.Lower.Residual.Model195838 (bounds impossible_of_gap_budgets masks)

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model195838) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(DiskCovering.N14.Lower.Residual.B11Coordinates.cap : ℝ)-
        (DiskCovering.N14.Lower.Residual.B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 2, i=0 ∨ i=1 := by decide +kernel
  rcases cases k with rfl | rfl
  · have hs := DiskCovering.N14.Lower.Classification.RodFootprint.two_rods R input195838_0 input195838_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) =
        input195838_0.turn R.turn := by
      norm_num [masks,DiskCovering.Geometry.Radial.BoundaryPhase.gap,RodFootprint.Input.turn,RodFootprint.Input.frame,input195838_0,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,DiskCovering.N14.Lower.Residual.B11Coordinates.cap,DiskCovering.N14.Lower.Residual.B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]
  · have hs := DiskCovering.N14.Lower.Classification.RodFootprint.two_rods R input195838_1 input195838_1_check hρ
    have hcard : (masks 1).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 1, DiskCovering.Geometry.Radial.BoundaryPhase.gap 11 R.turn i) =
        input195838_1.turn R.turn := by
      norm_num [masks,DiskCovering.Geometry.Radial.BoundaryPhase.gap,RodFootprint.Input.turn,RodFootprint.Input.frame,input195838_1,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.turn,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,DiskCovering.N14.Lower.Residual.B11Coordinates.cap,DiskCovering.N14.Lower.Residual.B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model195838) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model195838

end DiskCovering.N14.Lower.Classification.Residual
