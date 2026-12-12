module

public import DiskCovering.Geometry.Circle.CircleCenterBranch
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-!
True interval semantics of a small disk's unit-circle
footprint. Two contained unit endpoints contain their intervening short arc;
every strictly intermediate unit point is strictly inside the disk. The
strict statement is essential when perturbing an extremizing circle.
-/

namespace DiskCovering.Geometry.Circle.CircleArcConvexity
open DiskCovering.Geometry.Basic (dot dot_comm length_sq sqDist_eq sqNorm sqNorm_nonneg vadd vsmul vsub)

open Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Circle.CircleCenterBranch
noncomputable section

theorem unitPoint_eq_boundaryPoint (a : ℝ) :
    unitPoint a = DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (a/(2*Real.pi)) := by
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold unitPoint Wheel.PolarChordDistance.polarPoint DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint
  have hid : 2*Real.pi*(a/(2*Real.pi)) = a := by field_simp [hpine]
  simp only [hid, one_mul]

theorem unit_arc_mem_disk {c : Point} {a b x r : ℝ}
    (hr : r^2 < 1) (hax : a ≤ x) (hxb : x ≤ b) (hspan : b-a ≤ Real.pi)
    (ha : sqDist (unitPoint a) c ≤ r^2) (hb : sqDist (unitPoint b) c ≤ r^2) :
    sqDist (unitPoint x) c ≤ r^2 := by
  have htwoPi : 0 < 2*Real.pi := by positivity
  have hcap := DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_short_arc_cap
    ((div_le_div_iff_of_pos_right htwoPi).2 hax)
    ((div_le_div_iff_of_pos_right htwoPi).2 hxb)
    (show b/(2*Real.pi)-a/(2*Real.pi) ≤ 1/2 by
      rw [← sub_div]
      exact (div_le_iff₀ htwoPi).2 (by nlinarith [hspan]))
  rw [← unitPoint_eq_boundaryPoint a, ← unitPoint_eq_boundaryPoint b,
    ← unitPoint_eq_boundaryPoint x] at hcap
  exact DiskCovering.Geometry.Circle.CircularCap.distance_le (unitPoint_sqNorm a) (unitPoint_sqNorm b) hr ha hb hcap

theorem unit_pair_sum (a b : ℝ) :
    vadd (unitPoint a) (unitPoint b) =
      vsmul (2*Real.cos ((b-a)/2)) (unitPoint ((a+b)/2)) := by
  apply Prod.ext
  · simp only [vadd, vsmul, unitPoint, Wheel.PolarChordDistance.polarPoint, one_mul]
    calc
      _ = Real.cos ((a+b)/2-(b-a)/2)+Real.cos ((a+b)/2+(b-a)/2) := by
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.cos_sub,Real.cos_add]; ring
  · simp only [vadd, vsmul, unitPoint, Wheel.PolarChordDistance.polarPoint, one_mul]
    calc
      _ = Real.sin ((a+b)/2-(b-a)/2)+Real.sin ((a+b)/2+(b-a)/2) := by
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.sin_sub,Real.sin_add]; ring

theorem midpoint_strict {c : Point} {a b r : ℝ}
    (hr : r^2 < 1) (hab : a < b) (hspan : b-a < Real.pi)
    (ha : sqDist (unitPoint a) c ≤ r^2) (hb : sqDist (unitPoint b) c ≤ r^2) :
    sqDist (unitPoint ((a+b)/2)) c < r^2 := by
  let C := Real.cos ((b-a)/2)
  let M := unitPoint ((a+b)/2)
  have hc0 : 0 < C := by
    dsimp [C]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hc1 : C < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by norm_num : (0 : ℝ) ≤ 0)
      (show (b-a)/2 ≤ Real.pi by linarith [Real.pi_pos])
      (show 0 < (b-a)/2 by linarith)
    simpa only [Real.cos_zero] using h
  have hdots : dot c (unitPoint a)+dot c (unitPoint b) = 2*C*dot c M := by
    calc
      _ = dot c (vadd (unitPoint a) (unitPoint b)) := by unfold dot vadd; ring
      _ = _ := by rw [unit_pair_sum]; unfold dot vsmul; ring
  have hA : 1+sqNorm c-2*dot c (unitPoint a) ≤ r^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint a) c] using ha
  have hB : 1+sqNorm c-2*dot c (unitPoint b) ≤ r^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint b) c] using hb
  have hK : 0 < 1+sqNorm c-r^2 := by linarith [sqNorm_nonneg c]
  have hdot0 : 0 < dot c M := by
    by_contra! hnonpos
    have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*C by positivity) hnonpos
    nlinarith [hdots]
  have hstrict := mul_pos (sub_pos.mpr hc1) hdot0
  change sqDist M c < r^2
  rw [sqDist_eq,unitPoint_sqNorm,dot_comm M c]
  nlinarith [hdots,hstrict]

theorem unit_arc_mem_disk_strict {c : Point} {a b x r : ℝ}
    (hr : r^2 < 1) (hax : a < x) (hxb : x < b) (hspan : b-a < Real.pi)
    (ha : sqDist (unitPoint a) c ≤ r^2) (hb : sqDist (unitPoint b) c ≤ r^2) :
    sqDist (unitPoint x) c < r^2 := by
  by_cases hxmid : x ≤ (a+b)/2
  · let y := 2*x-a
    have hay : a < y := by dsimp [y]; linarith
    have hyb : y ≤ b := by dsimp [y]; linarith
    have hy := unit_arc_mem_disk hr hay.le hyb hspan.le ha hb
    have hm := midpoint_strict hr hay (by dsimp [y]; linarith) ha hy
    convert hm using 1
    congr 2; dsimp [y]; ring
  · let y := 2*x-b
    have hay : a ≤ y := by dsimp [y]; linarith
    have hyb : y < b := by dsimp [y]; linarith
    have hy := unit_arc_mem_disk hr hay hyb.le hspan.le ha hb
    have hm := midpoint_strict hr hyb (by dsimp [y]; linarith) hy hb
    convert hm using 1
    congr 2; dsimp [y]; ring

theorem short_arc_length_le {c : Point} {a b r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hab : a ≤ b) (hspan : b-a ≤ Real.pi)
    (ha : sqDist (unitPoint a) c ≤ r^2) (hb : sqDist (unitPoint b) c ≤ r^2) :
    b-a ≤ 2*Real.arcsin r := by
  have hd := Wheel.TwoDiskFiveCycle.same_disk_sqDist_le ha hb
  have hlen := DiskCovering.Geometry.Circle.CircleTriangleSine.unit_chord_length
    (Q := a) (x := b-a) (by linarith) hspan
  rw [show a+(b-a) = b by ring] at hlen
  have hsq := length_sq (vsub (unitPoint a) (unitPoint b))
  rw [hlen] at hsq
  change (2 * Real.sin ((b-a)/2))^2 = sqDist (unitPoint a) (unitPoint b) at hsq
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (b-a)/2 by linarith) (show (b-a)/2 ≤ Real.pi by linarith [Real.pi_pos])
  have hs : Real.sin ((b-a)/2) ≤ r := by nlinarith [hd,hsq]
  have harg : (b-a)/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have h := (Real.le_arcsin_iff_sin_le harg
    (show r ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith,hr1⟩)).2 hs
  linarith

theorem exists_left_mem_open {S : Set ℝ} {a lower : ℝ}
    (hopen : IsOpen S) (ha : a ∈ S) (hlower : lower < a) :
    ∃ a', lower < a' ∧ a' < a ∧ a' ∈ S := by
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ha)
  let epsilon := min delta (a-lower)/2
  have heps : 0 < epsilon := half_pos (lt_min hdelta (sub_pos.mpr hlower))
  have hepsD : epsilon < delta := by
    have h := min_le_left delta (a-lower)
    dsimp [epsilon] at *
    linarith
  have hepsL : epsilon < a-lower := by
    have h := min_le_right delta (a-lower)
    dsimp [epsilon] at *
    linarith
  refine ⟨a-epsilon,by linarith,by linarith,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,show a-epsilon-a = -epsilon by ring,
    abs_neg,abs_of_pos heps]
  exact hepsD

theorem exists_right_mem_open {S : Set ℝ} {a upper : ℝ}
    (hopen : IsOpen S) (ha : a ∈ S) (hupper : a < upper) :
    ∃ a', a < a' ∧ a' < upper ∧ a' ∈ S := by
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ha)
  let epsilon := min delta (upper-a)/2
  have heps : 0 < epsilon := half_pos (lt_min hdelta (sub_pos.mpr hupper))
  have hepsD : epsilon < delta := by
    have h := min_le_left delta (upper-a)
    dsimp [epsilon] at *
    linarith
  have hepsU : epsilon < upper-a := by
    have h := min_le_right delta (upper-a)
    dsimp [epsilon] at *
    linarith
  refine ⟨a+epsilon,by linarith,by linarith,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,show a+epsilon-a = epsilon by ring,abs_of_pos heps]
  exact hepsD

theorem open_disk_angles (c : Point) (r : ℝ) :
    IsOpen {a : ℝ | sqDist (unitPoint a) c < r^2} :=
  isOpen_lt (by fun_prop [sqDist,unitPoint,Wheel.PolarChordDistance.polarPoint]) continuous_const

end
end DiskCovering.Geometry.Circle.CircleArcConvexity
