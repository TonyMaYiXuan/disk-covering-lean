module

public import DiskCovering.N16.Lower.Classification.SmallCyclePrice

@[expose] public section

/-! Continuous soundness of the exact boundary-arc price cells. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length_vsub_swap)

open DiskCovering.N16.Root

open scoped BigOperators RealInnerProductSpace
open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

/-- A cell's radial lower bound follows from the two actual anchor rods. -/
theorem owner_norm_above_price_cell (k : ℕ) (s : SmallCycleInput k)
    (j : Fin s.B) (c : PriceCell) (hc : c.check = true)
    (hlo : (c.lo : ℝ) ≤ ownerArc k s j) :
    (c.radial : ℝ) < ‖pointComplex (s.owner j)‖ := by
  rcases c.sound hc with ⟨hc0, _, hcHi, _, _, hcRad, hRad, _, hCos, _⟩
  let u := s.boundary.angle ⟨j.val, by omega⟩
  let v := s.boundary.angle ⟨j.val+1, by omega⟩
  let a := ownerArc k s j
  have ha := ownerArc_bounds k s j
  have haEq : 2*Real.pi*a = v-u := ownerArc_mul k s j
  have hgap0 : 0 ≤ v-u := le_of_lt (s.boundary.gap_pos j)
  have hgapPi : v-u ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hcosArg : 2*Real.pi*((c.lo/2 : ℚ) : ℝ) = Real.pi*(c.lo : ℝ) := by
    push_cast
    ring
  rw [hcosArg] at hCos
  have hloPi : Real.pi*(c.lo : ℝ) ≤ Real.pi*a :=
    mul_le_mul_of_nonneg_left hlo (le_of_lt Real.pi_pos)
  have hcosMono : Real.cos (Real.pi*a) ≤ Real.cos (Real.pi*(c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show Real.pi*(c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos])
      (show Real.pi*a ∈ Set.Icc 0 Real.pi by
        constructor
        · exact mul_nonneg (le_of_lt Real.pi_pos) ha.1
        · nlinarith [Real.pi_pos]) hloPi
  have hu : ‖pointComplex (circlePoint u)‖ = 1 := pointComplex_circle_norm u
  have hv : ‖pointComplex (circlePoint v)‖ = 1 := pointComplex_circle_norm v
  have hrodU : ‖pointComplex (circlePoint u) - pointComplex (s.owner j)‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.left_rod j
  have hrodV : ‖pointComplex (circlePoint v) - pointComplex (s.owner j)‖ ≤ s.ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact s.boundary.right_rod j
  have hsum : ‖pointComplex (circlePoint u) + pointComplex (circlePoint v)‖ ≤
      2*(c.cosUpper : ℝ) := by
    rw [circle_sum_norm u v hgap0 hgapPi]
    have heq : (v-u)/2 = Real.pi*a := by nlinarith [haEq]
    rw [heq]
    linarith
  have hr := smallCycle_radius_le_sharp k s
  have hstrict : s.ρ^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial := by
    nlinarith [s.radius_nonneg]
  exact owner_norm_of_anchor_sum _ _ _ _ _ _ s.radius_nonneg hcRad hu hv hrodU hrodV hsum hstrict

/-- Every genuine supported edge pays an affine price in its own arc. -/
theorem smallCycle_edge_arc_price (k : ℕ) (s : SmallCycleInput k) (i : Fin k) :
    |signedIncrement (s.point i) (s.point (next i))| <
      2*Real.pi*(13/40-ownerArc k s (s.support i)) := by
  let j := s.support i
  let a := ownerArc k s j
  have ha := ownerArc_bounds k s j
  obtain ⟨ci, hlo, hhi⟩ := priceCells_cover a ha.1 ha.2
  let c := priceCells ci
  have hc : c.check = true := priceCells_checked ci
  rcases c.sound hc with ⟨hc0, hcOrder, hcHi, hs, hcR, hcC, hRad, hMargin, hCos, hSin⟩
  have hb := owner_norm_above_price_cell k s j c hc hlo
  let x := pointComplex (s.point i)
  let y := pointComplex (s.point (next i))
  let p := pointComplex (s.witness i)
  let b := pointComplex (s.owner j)
  have hpb : ‖p-b‖ ≤ s.ρ := by
    dsimp [p, b, j]
    rw [pointComplex_sub, pointComplex_norm]
    exact s.witness_owner_rod i
  have hnorm : ‖b‖ ≤ ‖p‖+s.ρ := by
    have h := norm_add_le p (b-p)
    have he : p+(b-p) = b := by ring
    rw [he, norm_sub_rev] at h
    linarith
  have hr := smallCycle_radius_le_sharp k s
  have hpr : s.ρ < ‖p‖ := by nlinarith [s.radius_nonneg]
  have hpLower : (c.radial : ℝ)-37/120 ≤ ‖p‖ := by linarith
  let β : ℝ := Real.pi*(13/40-(c.hi : ℝ))
  have hβ0 : 0 ≤ β := by
    apply mul_nonneg (le_of_lt Real.pi_pos)
    linarith
  have hβhalf : β ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left (show 13/40-(c.hi : ℝ) ≤ 1/2 by linarith)
      (le_of_lt Real.pi_pos)
    dsimp [β]
    nlinarith
  have hsinArg : 2*Real.pi*(((13/40-c.hi)/2 : ℚ) : ℝ) = β := by
    dsimp [β]
    push_cast
    ring
  rw [hsinArg] at hSin
  have hP0 : 0 ≤ (c.radial : ℝ)-37/120 := by linarith
  have hp2 : ((c.radial : ℝ)-37/120)^2 ≤ ‖p‖^2 := by
    nlinarith [norm_nonneg p]
  have hs2 : (c.sinLower : ℝ)^2 ≤ (Real.sin β)^2 := by nlinarith
  have hprod := mul_le_mul hp2 hs2 (sq_nonneg (c.sinLower : ℝ)) (sq_nonneg ‖p‖)
  have hmargin : s.ρ^2 < ‖p‖^2*(Real.sin β)^2 := by
    nlinarith [s.radius_nonneg]
  have hx : ‖x-p‖ ≤ s.ρ := by
    dsimp [x, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_first_rod i
  have hy : ‖y-p‖ ≤ s.ρ := by
    dsimp [y, p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_second_rod i
  have hxp := angle_lt_of_close_sine x p s.ρ β s.radius_nonneg hpr hx hβ0 hβhalf hmargin
  have hyp := angle_lt_of_close_sine y p s.ρ β s.radius_nonneg hpr hy hβ0 hβhalf hmargin
  have htri := angle_le_angle_add_angle y p x
  have hang : angle y x < 2*β := by
    rw [angle_comm p x] at htri
    linarith
  have hxn : x ≠ 0 := pointComplex_ne_zero (s.point_nonzero i)
  have hyn : y ≠ 0 := pointComplex_ne_zero (s.point_nonzero (next i))
  rw [Complex.angle_eq_abs_arg hyn hxn] at hang
  change |signedIncrement (s.point i) (s.point (next i))| < 2*β at hang
  have hHiPi : 0 ≤ 2*Real.pi*((c.hi : ℝ)-a) :=
    mul_nonneg (by positivity) (by linarith)
  dsimp [β] at hang
  dsimp [j, a] at hHiPi ⊢
  nlinarith

end
end DiskCovering.N16.Lower.Classification
