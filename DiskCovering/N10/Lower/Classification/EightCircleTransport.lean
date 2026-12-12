module

public import DiskCovering.N10.Lower.Classification.BoundaryResidualTransport
public import DiskCovering.N10.Lower.Geometry.TwoDiskCommonPoint

@[expose] public section

/-!
Eight actual neighboring physical-circle intersections
and the nine actual boundary cuts are transported to the two-sided integer
lift required by the finite five-cycle obstruction. All index, seam, period,
three-distance and h-bound premises are derived here from those real data.
The final input contains no residual-point direction or separation claim.
-/

namespace DiskCovering.N10.Lower.Classification.EightCircleTransport
open Root (radius radius_coarse_bounds)
open DiskCovering.Geometry.Basic (length sqNorm)

open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
noncomputable section

def next (i : Fin 8) : Fin 8 := ⟨(i.val+1)%8,by omega⟩

def index (z : ℤ) : Fin 8 := ⟨(z%8).toNat,by omega⟩

theorem index_value (z : ℤ) : ((index z).val : ℤ) = z%8 := by
  dsimp [index]
  omega

theorem index_period (z : ℤ) : index (z+8) = index z := by
  apply Fin.ext
  dsimp [index]
  omega

theorem index_next (z : ℤ) : index (z+1) = next (index z) := by
  apply Fin.ext
  have hz := index_value z
  have hs := index_value (z+1)
  dsimp [next]
  omega

theorem index_nat_cast (i : Fin 8) : index (i.val : ℤ) = i := by
  fin_cases i <;> norm_num [index, Int.toNat]

structure Data where
  point : Fin 8 → Point
  center : Fin 8 → Point
  cut : Fin 9 → ℝ

structure Geometry (D : Data) : Prop where
  period : D.cut 8 = D.cut 0+2*Real.pi
  gap_positive : ∀ i : Fin 8, 0 < D.cut i.succ-D.cut i.castSucc
  gap_cap : ∀ i : Fin 8, D.cut i.succ-D.cut i.castSucc ≤ 2*Real.arcsin radius
  point_unit : ∀ i, sqNorm (D.point i) < 1
  point_left : ∀ i, sqDist (D.point i) (D.center i) = radius^2
  point_right : ∀ i, sqDist (D.point i) (D.center (next i)) = radius^2
  endpoint_left : ∀ i, sqDist (unitPoint (D.cut i.castSucc)) (D.center i) ≤ radius^2
  endpoint_right : ∀ i, sqDist (unitPoint (D.cut i.succ)) (D.center i) ≤ radius^2

def point (D : Data) (z : ℤ) : Point := D.point (index z)

def boundary (D : Data) (z : ℤ) : ℝ :=
  D.cut (index z).succ + ((z/8 : ℤ) : ℝ)*(2*Real.pi)

theorem unitPoint_int_period (a : ℝ) (k : ℤ) :
    unitPoint (a+(k : ℝ)*(2*Real.pi)) = unitPoint a := by
  simp only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem point_period (D : Data) (z : ℤ) : point D (z+8) = point D z := by
  simp only [point,index_period]

theorem boundary_period (D : Data) (z : ℤ) :
    boundary D (z+8) = boundary D z+2*Real.pi := by
  have hquot : (z+8)/8 = z/8+1 := by omega
  simp only [boundary,index_period,hquot]
  push_cast
  ring

theorem boundary_previous {D : Data} (h : Geometry D) (z : ℤ) :
    boundary D (z-1) = D.cut (index z).castSucc+((z/8 : ℤ) : ℝ)*(2*Real.pi) := by
  by_cases hzero : z%8 = 0
  · have hi : index z = 0 := by apply Fin.ext; dsimp [index]; omega
    have hp : index (z-1) = 7 := by apply Fin.ext; dsimp [index]; omega
    have hquot : (z-1)/8 = z/8-1 := by omega
    simp only [boundary,hi,hp,hquot]
    change D.cut 8+(((z/8-1 : ℤ) : ℝ))*(2*Real.pi) =
      D.cut 0+((z/8 : ℤ) : ℝ)*(2*Real.pi)
    rw [h.period]
    push_cast
    ring
  · have hindex : (index (z-1)).succ = (index z).castSucc := by
      apply Fin.ext
      have hz := index_value z
      have hp := index_value (z-1)
      simp only [Fin.val_succ,Fin.val_castSucc]
      omega
    have hquot : (z-1)/8 = z/8 := by omega
    simp only [boundary,hindex,hquot]

theorem gap_identity {D : Data} (h : Geometry D) (z : ℤ) :
    boundary D (z+1)-boundary D z =
      D.cut (index (z+1)).succ-D.cut (index (z+1)).castSucc := by
  have hp := boundary_previous h (z+1)
  rw [show z+1-1=z by ring] at hp
  rw [hp]
  unfold boundary
  ring

theorem gap_positive {D : Data} (h : Geometry D) (z : ℤ) :
    0 < boundary D (z+1)-boundary D z := by
  rw [gap_identity h]
  exact h.gap_positive _

theorem gap_cap {D : Data} (h : Geometry D) (z : ℤ) :
    boundary D (z+1)-boundary D z ≤ 2*DiskCovering.N10.Lower.Classification.ScalarGates.a := by
  rw [gap_identity h]
  exact h.gap_cap _

theorem unit_boundary (D : Data) (z : ℤ) :
    unitPoint (boundary D z) = unitPoint (D.cut (index z).succ) :=
  unitPoint_int_period _ _

theorem unit_boundary_previous {D : Data} (h : Geometry D) (z : ℤ) :
    unitPoint (boundary D (z-1)) = unitPoint (D.cut (index z).castSucc) := by
  rw [boundary_previous h,unitPoint_int_period]

theorem unit_right_eq_next_start {D : Data} (h : Geometry D) (i : Fin 8) :
    unitPoint (D.cut i.succ) = unitPoint (D.cut (next i).castSucc) := by
  fin_cases i <;> norm_num [next, Fin.succ, Fin.castSucc]
  rw [h.period, unitPoint_add_two_pi]

theorem boundary_left_distance {D : Data} (h : Geometry D) (z : ℤ) :
    sqDist (unitPoint (boundary D (z-1))) (D.center (index z)) ≤ radius^2 := by
  rw [unit_boundary_previous h]
  exact h.endpoint_left _

theorem boundary_center_left_distance {D : Data} (h : Geometry D) (z : ℤ) :
    sqDist (unitPoint (boundary D z)) (D.center (index z)) ≤ radius^2 := by
  rw [unit_boundary]
  exact h.endpoint_right _

theorem boundary_center_right_distance {D : Data} (h : Geometry D) (z : ℤ) :
    sqDist (unitPoint (boundary D z)) (D.center (next (index z))) ≤ radius^2 := by
  rw [unit_boundary,unit_right_eq_next_start h]
  exact h.endpoint_left _

theorem boundary_right_distance {D : Data} (h : Geometry D) (z : ℤ) :
    sqDist (unitPoint (boundary D (z+1))) (D.center (next (index z))) ≤ radius^2 := by
  rw [unit_boundary,index_next]
  exact h.endpoint_right _

def input {D : Data} (h : Geometry D) : DiskCovering.N10.Lower.Classification.BoundaryResidualTransport.Input where
  point := point D
  boundary := boundary D
  point_period := point_period D
  boundary_period := boundary_period D
  gap_nonneg z := (gap_positive h z).le
  gap_cap := gap_cap h
  close_central z := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (h.point_left (index z)).le (boundary_center_left_distance h z)
  close_previous z := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (h.point_left (index z)).le (boundary_left_distance h z)
  close_next z := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (h.point_right (index z)).le (boundary_right_distance h z)

/-- The h input of the finite obstruction is a consequence of actual two
circle incidences and three neighboring boundary cuts. -/
theorem height_lower {D : Data} (h : Geometry D) (z : ℤ) :
    height radius (boundary D (z+1)-boundary D (z-1)) ≤ length (point D z) := by
  have hr0 : 0 < radius := by linarith [radius_coarse_bounds.1]
  have hleft := gap_positive h (z-1)
  have hleftCap := gap_cap h (z-1)
  rw [show z-1+1=z by ring] at hleft hleftCap
  have hright := gap_positive h z
  have hrightCap := gap_cap h z
  have ha : DiskCovering.N10.Lower.Classification.ScalarGates.a ≤ Real.pi/2 := Real.arcsin_le_pi_div_two radius
  exact DiskCovering.N10.Lower.Geometry.TwoDiskCommonPoint.height_le_length_of_two_arcs
    hr0 radius_coarse_bounds.2 (h.point_unit (index z))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (h.point_left (index z)) (h.point_right (index z))
    (boundary_left_distance h z) (boundary_center_left_distance h z)
    (boundary_center_right_distance h z) (boundary_right_distance h z)

/-- No conditional radial/angle/separation field survives this export. -/
theorem no_two_disks {D : Data} (h : Geometry D) :
    ¬ ∃ centers : Fin 2 → Point, ∀ i : Fin 8, ∃ j : Fin 2,
      sqDist (D.point i) (centers j) ≤ radius^2 := by
  intro hc
  apply DiskCovering.N10.Lower.Classification.BoundaryResidualTransport.no_two_inner_disks_from_boundary_data (input h)
    (height_lower h)
  obtain ⟨centers,hcover⟩ := hc
  refine ⟨centers,?_⟩
  intro i
  simpa only [input,point,index_nat_cast] using hcover i

end
end DiskCovering.N10.Lower.Classification.EightCircleTransport
