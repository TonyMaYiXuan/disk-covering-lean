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
namespace DiskCovering.N14.Residual
open scoped BigOperators
open Classification Classification.B11FootprintInput
open Classification.RodFootprint Classification.ModelInput BoundaryPhase

namespace Model245787

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model245787) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(B11Coordinates.cap : ℝ)-
        (B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 2, i=0 ∨ i=1 := by decide +kernel
  rcases cases k with rfl | rfl
  · have hs := RodFootprint.three_rods R input245787_0 input245787_0_check hρ
    have hcard : (masks 0).card=5 := by decide +kernel
    have he : (∑ i ∈ masks 0, BoundaryPhase.gap 11 R.turn i) =
        input245787_0.turn R.turn := by
      norm_num [masks,BoundaryPhase.gap,Input.turn,Input.frame,input245787_0,
        CyclicMap.turn,CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,B11Coordinates.cap,B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]
  · have hs := RodFootprint.three_rods R input245787_1 input245787_1_check hρ
    have hcard : (masks 1).card=5 := by decide +kernel
    have he : (∑ i ∈ masks 1, BoundaryPhase.gap 11 R.turn i) =
        input245787_1.turn R.turn := by
      norm_num [masks,BoundaryPhase.gap,Input.turn,Input.frame,input245787_1,
        CyclicMap.turn,CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,B11Coordinates.cap,B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model245787) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model245787

namespace Model189521

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model189521) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(B11Coordinates.cap : ℝ)-
        (B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 1, i=0 := by decide +kernel
  rcases cases k with rfl
  · have hs := RodFootprint.two_rods R input189521_0 input189521_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, BoundaryPhase.gap 11 R.turn i) =
        input189521_0.turn R.turn := by
      norm_num [masks,BoundaryPhase.gap,Input.turn,Input.frame,input189521_0,
        CyclicMap.turn,CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,B11Coordinates.cap,B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model189521) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model189521

namespace Model208689

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model208689) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(B11Coordinates.cap : ℝ)-
        (B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 1, i=0 := by decide +kernel
  rcases cases k with rfl
  · have hs := RodFootprint.two_rods R input208689_0 input208689_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, BoundaryPhase.gap 11 R.turn i) =
        input208689_0.turn R.turn := by
      norm_num [masks,BoundaryPhase.gap,Input.turn,Input.frame,input208689_0,
        CyclicMap.turn,CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,B11Coordinates.cap,B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model208689) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model208689

namespace Model222142

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model222142) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(B11Coordinates.cap : ℝ)-
        (B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 1, i=0 := by decide +kernel
  rcases cases k with rfl
  · have hs := RodFootprint.two_rods R input222142_0 input222142_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, BoundaryPhase.gap 11 R.turn i) =
        input222142_0.turn R.turn := by
      norm_num [masks,BoundaryPhase.gap,Input.turn,Input.frame,input222142_0,
        CyclicMap.turn,CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,B11Coordinates.cap,B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model222142) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model222142

namespace Model195838

theorem actual_gap_budgets {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model195838) (hρ : ρ<radiusMajorant) :
    ∀ k, (∑ i ∈ masks k, BoundaryPhase.gap 11 R.turn i) ≤
      ((masks k).card : ℝ)*(B11Coordinates.cap : ℝ)-
        (B11Coordinates.deficit : ℝ)*(bounds k : ℝ) := by
  intro k
  have cases : ∀ i : Fin 2, i=0 ∨ i=1 := by decide +kernel
  rcases cases k with rfl | rfl
  · have hs := RodFootprint.two_rods R input195838_0 input195838_0_check hρ
    have hcard : (masks 0).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 0, BoundaryPhase.gap 11 R.turn i) =
        input195838_0.turn R.turn := by
      norm_num [masks,BoundaryPhase.gap,Input.turn,Input.frame,input195838_0,
        CyclicMap.turn,CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,B11Coordinates.cap,B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]
  · have hs := RodFootprint.two_rods R input195838_1 input195838_1_check hρ
    have hcard : (masks 1).card=3 := by decide +kernel
    have he : (∑ i ∈ masks 1, BoundaryPhase.gap 11 R.turn i) =
        input195838_1.turn R.turn := by
      norm_num [masks,BoundaryPhase.gap,Input.turn,Input.frame,input195838_1,
        CyclicMap.turn,CyclicMap.index,R.turn_zero,R.turn_period]
      ring
    rw [he,hcard]
    convert! hs.le using 1
    norm_num [masks,bounds,B11Coordinates.cap,B11Coordinates.deficit,
      fourRodCap,fourRodCapRat,threeRodFootprintCap,threeRodFootprintCapRat]

theorem impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (R : FullModelRealization D model195838) (hρ : ρ<radiusMajorant) : False :=
  impossible_of_gap_budgets R hρ (actual_gap_budgets R hρ)

end Model195838

end DiskCovering.N14.Residual
