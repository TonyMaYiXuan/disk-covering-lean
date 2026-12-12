module

public import DiskCovering.N27.Root.Binding
public import DiskCovering.N27.Root.Contraction
public import Mathlib.LinearAlgebra.Matrix.Integer

@[expose] public section

namespace DiskCovering.N27.Root
noncomputable section
open DiskCovering.N27.Root.Circuit CircuitDerivatives.Circuit CircuitRanges.Circuit CircuitBounds.Circuit

def preconditionerMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  preconditionerQ.map ((↑) : ℚ → ℝ)

theorem preconditioner_injective : Function.Injective preconditionerMatrix.mulVec := by
  let A : Matrix (Fin 8) (Fin 8) ℝ := preconditionerMatrix
  let B : Matrix (Fin 8) (Fin 8) ℝ := preconditionerInverseQ.map ((↑) : ℚ → ℝ)
  have hi := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M.map ((↑) : ℚ → ℝ))
    inverse_mul_preconditionerQ
  rw [Matrix.map_mul_ratCast] at hi
  have hone : (1 : Matrix (Fin 8) (Fin 8) ℚ).map ((↑) : ℚ → ℝ) = 1 := by
    ext i j
    simp [Matrix.one_apply, Matrix.map_apply, apply_ite]
  rw [hone] at hi
  change B*A = 1 at hi
  intro p q hpq
  have hh := congrArg B.mulVec hpq
  change B.mulVec (A.mulVec p) = B.mulVec (A.mulVec q) at hh
  simpa only [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] using hh

/-- The original preconditioned circuit, with no replacement root system. -/
def rootMap (z : Vector) : Vector :=
  ![T0 z,T1 z,T2 z,T3 z,T4 z,T5 z,T6 z,T7 z]

theorem rootMap_binding (z : Vector) (hz : InBox z) :
    rootMap z = z - preconditionerMatrix.mulVec (Chart.system z) := by
  rw [← Circuit.system_binding z hz]
  ext i
  fin_cases i
  · change T0 z = z 0 - ∑ j : Fin 8, (preconditionerQ 0 j : ℝ)*Circuit.system z j
    exact T0_formula z
  · change T1 z = z 1 - ∑ j : Fin 8, (preconditionerQ 1 j : ℝ)*Circuit.system z j
    exact T1_formula z
  · change T2 z = z 2 - ∑ j : Fin 8, (preconditionerQ 2 j : ℝ)*Circuit.system z j
    exact T2_formula z
  · change T3 z = z 3 - ∑ j : Fin 8, (preconditionerQ 3 j : ℝ)*Circuit.system z j
    exact T3_formula z
  · change T4 z = z 4 - ∑ j : Fin 8, (preconditionerQ 4 j : ℝ)*Circuit.system z j
    exact T4_formula z
  · change T5 z = z 5 - ∑ j : Fin 8, (preconditionerQ 5 j : ℝ)*Circuit.system z j
    exact T5_formula z
  · change T6 z = z 6 - ∑ j : Fin 8, (preconditionerQ 6 j : ℝ)*Circuit.system z j
    exact T6_formula z
  · change T7 z = z 7 - ∑ j : Fin 8, (preconditionerQ 7 j : ℝ)*Circuit.system z j
    exact T7_formula z

def rootMapDerivative : Fin 8 → Fin 8 → Vector → ℝ := ![
  ![D00, D01, D02, D03, D04, D05, D06, D07],
  ![D10, D11, D12, D13, D14, D15, D16, D17],
  ![D20, D21, D22, D23, D24, D25, D26, D27],
  ![D30, D31, D32, D33, D34, D35, D36, D37],
  ![D40, D41, D42, D43, D44, D45, D46, D47],
  ![D50, D51, D52, D53, D54, D55, D56, D57],
  ![D60, D61, D62, D63, D64, D65, D66, D67],
  ![D70, D71, D72, D73, D74, D75, D76, D77]]

theorem rootMap_center (i : Fin 8) :
    |rootMap center i-center i| ≤ (boxRadiusQ : ℝ)/100 := by
  fin_cases i
  · exact T0_center
  · exact T1_center
  · exact T2_center
  · exact T3_center
  · exact T4_center
  · exact T5_center
  · exact T6_center
  · exact T7_center

theorem rootMap_hasDerivAt (z : Vector) (hz : InBox z) (i j : Fin 8) :
    HasDerivAt (fun t => rootMap (Function.update z j t) i)
      (rootMapDerivative i j z) (z j) := by
  fin_cases i <;> fin_cases j
  · exact drv4971_0 z hz
  · exact drv4971_1 z hz
  · exact drv4971_2 z hz
  · exact drv4971_3 z hz
  · exact drv4971_4 z hz
  · exact drv4971_5 z hz
  · exact drv4971_6 z hz
  · exact drv4971_7 z hz
  · exact drv4994_0 z hz
  · exact drv4994_1 z hz
  · exact drv4994_2 z hz
  · exact drv4994_3 z hz
  · exact drv4994_4 z hz
  · exact drv4994_5 z hz
  · exact drv4994_6 z hz
  · exact drv4994_7 z hz
  · exact drv5016_0 z hz
  · exact drv5016_1 z hz
  · exact drv5016_2 z hz
  · exact drv5016_3 z hz
  · exact drv5016_4 z hz
  · exact drv5016_5 z hz
  · exact drv5016_6 z hz
  · exact drv5016_7 z hz
  · exact drv5037_0 z hz
  · exact drv5037_1 z hz
  · exact drv5037_2 z hz
  · exact drv5037_3 z hz
  · exact drv5037_4 z hz
  · exact drv5037_5 z hz
  · exact drv5037_6 z hz
  · exact drv5037_7 z hz
  · exact drv5057_0 z hz
  · exact drv5057_1 z hz
  · exact drv5057_2 z hz
  · exact drv5057_3 z hz
  · exact drv5057_4 z hz
  · exact drv5057_5 z hz
  · exact drv5057_6 z hz
  · exact drv5057_7 z hz
  · exact drv5078_0 z hz
  · exact drv5078_1 z hz
  · exact drv5078_2 z hz
  · exact drv5078_3 z hz
  · exact drv5078_4 z hz
  · exact drv5078_5 z hz
  · exact drv5078_6 z hz
  · exact drv5078_7 z hz
  · exact drv5098_0 z hz
  · exact drv5098_1 z hz
  · exact drv5098_2 z hz
  · exact drv5098_3 z hz
  · exact drv5098_4 z hz
  · exact drv5098_5 z hz
  · exact drv5098_6 z hz
  · exact drv5098_7 z hz
  · exact drv5117_0 z hz
  · exact drv5117_1 z hz
  · exact drv5117_2 z hz
  · exact drv5117_3 z hz
  · exact drv5117_4 z hz
  · exact drv5117_5 z hz
  · exact drv5117_6 z hz
  · exact drv5117_7 z hz

theorem rootMap_derivative_bound (z : Vector) (hz : InBox z) (i j : Fin 8) :
    |rootMapDerivative i j z| ≤ (1 : ℝ)/800 := by
  fin_cases i <;> fin_cases j
  · exact D00_bound z hz
  · exact D01_bound z hz
  · exact D02_bound z hz
  · exact D03_bound z hz
  · exact D04_bound z hz
  · exact D05_bound z hz
  · exact D06_bound z hz
  · exact D07_bound z hz
  · exact D10_bound z hz
  · exact D11_bound z hz
  · exact D12_bound z hz
  · exact D13_bound z hz
  · exact D14_bound z hz
  · exact D15_bound z hz
  · exact D16_bound z hz
  · exact D17_bound z hz
  · exact D20_bound z hz
  · exact D21_bound z hz
  · exact D22_bound z hz
  · exact D23_bound z hz
  · exact D24_bound z hz
  · exact D25_bound z hz
  · exact D26_bound z hz
  · exact D27_bound z hz
  · exact D30_bound z hz
  · exact D31_bound z hz
  · exact D32_bound z hz
  · exact D33_bound z hz
  · exact D34_bound z hz
  · exact D35_bound z hz
  · exact D36_bound z hz
  · exact D37_bound z hz
  · exact D40_bound z hz
  · exact D41_bound z hz
  · exact D42_bound z hz
  · exact D43_bound z hz
  · exact D44_bound z hz
  · exact D45_bound z hz
  · exact D46_bound z hz
  · exact D47_bound z hz
  · exact D50_bound z hz
  · exact D51_bound z hz
  · exact D52_bound z hz
  · exact D53_bound z hz
  · exact D54_bound z hz
  · exact D55_bound z hz
  · exact D56_bound z hz
  · exact D57_bound z hz
  · exact D60_bound z hz
  · exact D61_bound z hz
  · exact D62_bound z hz
  · exact D63_bound z hz
  · exact D64_bound z hz
  · exact D65_bound z hz
  · exact D66_bound z hz
  · exact D67_bound z hz
  · exact D70_bound z hz
  · exact D71_bound z hz
  · exact D72_bound z hz
  · exact D73_bound z hz
  · exact D74_bound z hz
  · exact D75_bound z hz
  · exact D76_bound z hz
  · exact D77_bound z hz

/-- The actual retained stationary box contains exactly one root of
the original eight equations. The formal common-box theorem consumes all
64 actual derivative bounds and all eight center displacement bounds. -/
theorem exists_unique : ∃! z : Vector, IsRoot z :=
  exists_unique_of_preconditioned_bounds preconditionerMatrix rootMap rootMapDerivative
    preconditioner_injective rootMap_binding rootMap_center
    rootMap_hasDerivAt rootMap_derivative_bound

/-- Choice is used only after the proved existence-and-uniqueness theorem. -/
def exactRoot : Vector := Classical.choose exists_unique

theorem exactRoot_isRoot : IsRoot exactRoot :=
  (Classical.choose_spec exists_unique).1

theorem IsRoot.eq_exactRoot {z : Vector} (hz : IsRoot z) : z = exactRoot :=
  (Classical.choose_spec exists_unique).2 z hz

/-- The radius coordinate of the isolated root defining the actual configuration. -/
def radius : ℝ := exactRoot 4



end
end DiskCovering.N27.Root
