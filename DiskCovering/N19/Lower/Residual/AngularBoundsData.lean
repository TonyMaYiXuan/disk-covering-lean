module

public import DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData
meta import DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData

@[expose] public section

/-! Rational interval bounds for the three-edge Jensen anchor `527/15000`,
verified by the same-radius B14 arithmetic DAG. -/

namespace DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData

open Exact.Interval
open DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData
open scoped Exact.Interval.ArithmeticDAG

def b0 : Bounds := ⟨(1 / 13), (1 / 13)⟩
def b1 : Bounds := ⟨(27735009811261 / 100000000000000), (13867504905631 / 50000000000000)⟩
def b2 : Bounds := ⟨(1101506508433 / 10000000000000), (11015065084333 / 100000000000000)⟩
def b3 : Bounds := ⟨(3975659611423 / 4000000000000), (49695745142789 / 50000000000000)⟩
def b4 : Bounds := ⟨(30332914703 / 2500000000000), (1213316588121 / 100000000000000)⟩
def b5 : Bounds := ⟨(-1213316588121 / 100000000000000), (-30332914703 / 2500000000000)⟩
def b6 : Bounds := ⟨(3239495552093 / 50000000000000), (1619747776047 / 25000000000000)⟩
def b7 : Bounds := ⟨(6363465596761 / 25000000000000), (25453862387049 / 100000000000000)⟩
def b8 : Bounds := ⟨(-25453862387049 / 100000000000000), (-6363465596761 / 25000000000000)⟩
def b9 : Bounds := ⟨(36968813949263 / 50000000000000), (36968813949267 / 50000000000000)⟩
def b10 : Bounds := ⟨(360555127546391 / 100000000000000), (72111025509281 / 20000000000000)⟩
def b11 : Bounds := ⟨(133292954287153 / 50000000000000), (133292954287173 / 50000000000000)⟩
def b12 : Bounds := ⟨-1, -1⟩
def b13 : Bounds := ⟨(83292954287153 / 50000000000000), (83292954287173 / 50000000000000)⟩
def b14 : Bounds := ⟨(30014543503651 / 50000000000000), (30014543503659 / 50000000000000)⟩
def b15 : Bounds := ⟨(27750864935527 / 10000000000000), (69377162338851 / 25000000000000)⟩
def b16 : Bounds := ⟨(17750864935527 / 10000000000000), (44377162338851 / 25000000000000)⟩
def b17 : Bounds := ⟨(133232371950389 / 100000000000000), (133232371950441 / 100000000000000)⟩
def b18 : Bounds := ⟨(4240254792471 / 10000000000000), (4240254792473 / 10000000000000)⟩
def b19 : Bounds := ⟨(56493920367491 / 100000000000000), (56493920367541 / 100000000000000)⟩
def b20 : Bounds := ⟨(177010197468001 / 100000000000000), (177010197468159 / 100000000000000)⟩
def b21 : Bounds := ⟨(3670576416889 / 12500000000000), (234916890681 / 800000000000)⟩
def b22 : Bounds := ⟨(6497294563749 / 12500000000000), (51978356510063 / 100000000000000)⟩
def b23 : Bounds := ⟨(-51978356510063 / 100000000000000), (-6497294563749 / 12500000000000)⟩
def b24 : Bounds := ⟨4, 4⟩
def b25 : Bounds := ⟨(-69377162338851 / 25000000000000), (-27750864935527 / 10000000000000)⟩
def b26 : Bounds := ⟨(30622837661149 / 25000000000000), (12249135064473 / 10000000000000)⟩
def b27 : Bounds := ⟨(110675810656437 / 100000000000000), (110675810656499 / 100000000000000)⟩
def b28 : Bounds := ⟨(14085634270117 / 50000000000000), (28171268540257 / 100000000000000)⟩
def b29 : Bounds := ⟨(177485795247557 / 50000000000000), (88742897623851 / 25000000000000)⟩
def b30 : Bounds := ⟨(20847205579791 / 20000000000000), (104236027899087 / 100000000000000)⟩
def b31 : Bounds := ⟨(156214384408947 / 100000000000000), (3124287688183 / 2000000000000)⟩
def b32 : Bounds := ⟨(-1 / 2), (-1 / 2)⟩
def b33 : Bounds := ⟨(-3124287688183 / 4000000000000), (-78107192204473 / 100000000000000)⟩
def b34 : Bounds := ⟨(1 / 2), (1 / 2)⟩
def b35 : Bounds := ⟨(83292954287153 / 100000000000000), (83292954287173 / 100000000000000)⟩

theorem sinAnchor_check : Exact.Interval.RationalTrig.checkSinTurn (527 / 30000) ((1101506508433 / 10000000000000)) ((11015065084333 / 100000000000000)) = true := by
  native_decide

theorem sinAnchor_contains : Contains ⟨(1101506508433 / 10000000000000), (11015065084333 / 100000000000000)⟩
    (Real.sin (Real.pi * ((527 / 15000) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.sinTurnBounds_sound (527 / 30000) ((1101506508433 / 10000000000000)) ((11015065084333 / 100000000000000)) sinAnchor_check
  have he : 2 * Real.pi * (((527 / 30000) : ℚ) : ℝ) = Real.pi * ((527 / 15000) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

theorem cosAnchor_check : Exact.Interval.RationalTrig.checkCosTurn (527 / 30000) ((3975659611423 / 4000000000000)) ((49695745142789 / 50000000000000)) = true := by
  native_decide

theorem cosAnchor_contains : Contains ⟨(3975659611423 / 4000000000000), (49695745142789 / 50000000000000)⟩
    (Real.cos (Real.pi * ((527 / 15000) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.cosTurnBounds_sound (527 / 30000) ((3975659611423 / 4000000000000)) ((49695745142789 / 50000000000000)) cosAnchor_check
  have he : 2 * Real.pi * (((527 / 30000) : ℚ) : ℝ) = Real.pi * ((527 / 15000) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

end DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData

namespace DiskCovering.N19.Lower.Residual.Scalar.B14AnchorData
open DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData
open Hexagon.AngularBoundsData
open scoped Exact.Interval.ArithmeticDAG

arithmetic_dag_ranges v rHex b at ((527 / 15000) : ℝ)
  inputs [sinAnchor_contains, cosAnchor_contains]
  nodes [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]

end DiskCovering.N19.Lower.Residual.Scalar.B14AnchorData

namespace DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData
open Exact.Interval
theorem r14 : Contains b14 (DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData.v14 ((527 / 15000) : ℝ)) :=
  Scalar.B14AnchorData.rHex14

theorem sinUpper_check : Exact.Interval.RationalTrig.checkSinTurn (204949 / 2000000) ((60029209116391 / 100000000000000)) ((30014604558197 / 50000000000000)) = true := by
  native_decide

theorem sinUpper_contains : Contains ⟨(60029209116391 / 100000000000000), (30014604558197 / 50000000000000)⟩
    (Real.sin (Real.pi * ((204949 / 1000000) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.sinTurnBounds_sound (204949 / 2000000) ((60029209116391 / 100000000000000)) ((30014604558197 / 50000000000000)) sinUpper_check
  have he : 2 * Real.pi * (((204949 / 2000000) : ℚ) : ℝ) = Real.pi * ((204949 / 1000000) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

theorem cosLowerAngle_check : Exact.Interval.RationalTrig.checkCosTurn (77 / 200) (-1) ((-7501 / 10000)) = true := by
  native_decide

theorem cosLowerAngle_contains : Contains ⟨-1, (-7501 / 10000)⟩
    (Real.cos (Real.pi * ((77 / 100) : ℝ))) := by
  have h := Exact.Interval.RationalTrig.cosTurnBounds_sound (77 / 200) (-1) ((-7501 / 10000)) cosLowerAngle_check
  have he : 2 * Real.pi * (((77 / 200) : ℚ) : ℝ) = Real.pi * ((77 / 100) : ℝ) := by
    norm_num
    ring
  rw [he] at h
  exact h

end DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData
