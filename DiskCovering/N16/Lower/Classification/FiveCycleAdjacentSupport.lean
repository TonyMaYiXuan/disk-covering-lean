module

public import DiskCovering.N16.Lower.Classification.FiveCycleRepeatedSupport
meta import DiskCovering.N16.Lower.Classification.FiveCycleRepeatedSupport
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! Two disjoint adjacent repeated supports on a five-cycle.  The two
constants use the existing exact sine checker rather than a parameter grid. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length_vsub_swap)

open DiskCovering.N16.Root

open scoped BigOperators RealInnerProductSpace
open DiskCovering DiskCovering.N16.Lower.Classification.Model
open InnerProductGeometry

noncomputable section

private theorem sin_owner_threshold :
    (74/83 : ℝ) < Real.sin (Real.pi*(351/1000)) := by
  have hc : Exact.Interval.RationalTrig.checkSinTurn (351/2000) (223/250) 2 = true := by native_decide
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound (351/2000) (223/250) 2 hc).1
  norm_num at h
  have he : 2*Real.pi*(351/2000 : ℝ) = Real.pi*(351/1000) := by ring
  rw [he] at h
  linarith

private theorem sin_edge_threshold :
    (37/46 : ℝ) < Real.sin (Real.pi*(149/500)) := by
  have hc : Exact.Interval.RationalTrig.checkSinTurn (149/1000) (161/200) 2 = true := by native_decide
  have h := (Exact.Interval.RationalTrig.sinTurnBounds_sound (149/1000) (161/200) 2 hc).1
  norm_num at h
  have he : 2*Real.pi*(149/1000 : ℝ) = Real.pi*(149/500) := by ring
  rw [he] at h
  linarith

/-- A point in the support owner's two-radius ball lies in the tighter
universal 351/1000 half-turn cone. -/
theorem smallCycle_owner_arg_351 (k : ℕ) (s : SmallCycleInput k)
    (j : Fin s.B) (x : Point) (hx : x ≠ (0,0))
    (hclose : ‖pointComplex x - pointComplex (s.owner j)‖ ≤ 2*s.ρ) :
    |Complex.arg (pointComplex x / pointComplex (s.owner j))| <
      Real.pi*(351/1000) := by
  let p := pointComplex (s.owner j)
  have hp := smallCycle_owner_norm k s j
  change 1-s.ρ ≤ ‖p‖ at hp
  have hr := smallCycle_radius_le_sharp k s
  have hr0 := s.radius_nonneg
  have hp0 : 0 < ‖p‖ := by nlinarith
  have hpr : 2*s.ρ < ‖p‖ := by nlinarith
  have hratio : 2*s.ρ ≤ (74/83 : ℝ)*‖p‖ := by nlinarith
  have hsin := sin_owner_threshold
  have hsin0 : 0 ≤ Real.sin (Real.pi*(351/1000)) := by linarith
  have hsq : (74/83 : ℝ)^2 < (Real.sin (Real.pi*(351/1000)))^2 := by nlinarith
  have hprod := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hp0)
  have hmargin : (2*s.ρ)^2 < ‖p‖^2*(Real.sin (Real.pi*(351/1000)))^2 := by
    nlinarith [sq_nonneg ((74/83 : ℝ)*‖p‖ - 2*s.ρ)]
  have hang := angle_lt_of_close_sine (pointComplex x) p (2*s.ρ)
    (Real.pi*(351/1000)) (by linarith [s.radius_nonneg]) hpr hclose
    (by positivity) (by nlinarith [Real.pi_pos]) hmargin
  rw [Complex.angle_eq_abs_arg (pointComplex_ne_zero hx)
    (norm_ne_zero_iff.mp (ne_of_gt hp0))] at hang
  exact hang

/-- Each actual supported edge has the sharper 149/500-turn bound. -/
theorem smallCycle_edge_increment_149_500 (k : ℕ) (s : SmallCycleInput k)
    (i : Fin k) :
    |signedIncrement (s.point i) (s.point (next i))| <
      2*Real.pi*(149/500) := by
  let x := pointComplex (s.point i)
  let y := pointComplex (s.point (next i))
  let p := pointComplex (s.witness i)
  have hx : ‖x-p‖ ≤ s.ρ := by
    dsimp [x,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_first_rod i
  have hy : ‖y-p‖ ≤ s.ρ := by
    dsimp [y,p]
    rw [pointComplex_sub, pointComplex_norm, length_vsub_swap]
    exact s.witness_second_rod i
  have hp : 1-2*s.ρ ≤ ‖p‖ := smallCycle_witness_norm k s i
  have hr := smallCycle_radius_le_sharp k s
  have hp0 : 0 < ‖p‖ := by nlinarith [s.radius_nonneg]
  have hpr : s.ρ < ‖p‖ := by nlinarith [s.radius_nonneg]
  have hratio : s.ρ ≤ (37/46 : ℝ)*‖p‖ := by nlinarith
  have hsin := sin_edge_threshold
  have hsin0 : 0 ≤ Real.sin (Real.pi*(149/500)) := by linarith
  have hsq : (37/46 : ℝ)^2 < (Real.sin (Real.pi*(149/500)))^2 := by nlinarith
  have hprod := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hp0)
  have hmargin : s.ρ^2 < ‖p‖^2*(Real.sin (Real.pi*(149/500)))^2 := by
    nlinarith [sq_nonneg ((37/46 : ℝ)*‖p‖ - s.ρ)]
  have hxp := angle_lt_of_close_sine x p s.ρ (Real.pi*(149/500))
    s.radius_nonneg hpr hx (by positivity) (by nlinarith [Real.pi_pos]) hmargin
  have hyp := angle_lt_of_close_sine y p s.ρ (Real.pi*(149/500))
    s.radius_nonneg hpr hy (by positivity) (by nlinarith [Real.pi_pos]) hmargin
  have htri := angle_le_angle_add_angle y p x
  have hang : angle y x < 2*Real.pi*(149/500) := by
    rw [angle_comm p x] at htri
    linarith
  rw [Complex.angle_eq_abs_arg (pointComplex_ne_zero (s.point_nonzero (next i)))
    (pointComplex_ne_zero (s.point_nonzero i))] at hang
  exact hang

/-- Two consecutive edges with the same owner share one tighter cone. -/
theorem smallCycle_adjacent_shared_351 (k : ℕ) (s : SmallCycleInput k) (i : Fin k)
    (hs : s.support i = s.support (next i)) :
    |signedIncrement (s.point i) (s.point (next i)) +
      signedIncrement (s.point (next i)) (s.point (next (next i)))| <
        2*Real.pi*(351/1000) := by
  let j := s.support i
  let b := pointComplex (s.owner j)
  let x := pointComplex (s.point i)
  let y := pointComplex (s.point (next i))
  let z := pointComplex (s.point (next (next i)))
  have hb0 : 0 < ‖b‖ := by
    have hp := smallCycle_owner_norm k s j
    have hr := smallCycle_radius_le_sharp k s
    dsimp [b]
    linarith
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hb0)
  have hfirst := smallCycle_edge_owner_dist k s i
  have hsecond := smallCycle_edge_owner_dist k s (next i)
  have hx : |Complex.arg (x/b)| < Real.pi*(351/1000) :=
    smallCycle_owner_arg_351 k s j (s.point i) (s.point_nonzero i) hfirst.1
  have hy : |Complex.arg (y/b)| < Real.pi*(351/1000) :=
    smallCycle_owner_arg_351 k s j (s.point (next i)) (s.point_nonzero (next i)) hfirst.2
  have hz : |Complex.arg (z/b)| < Real.pi*(351/1000) := by
    apply smallCycle_owner_arg_351 k s j (s.point (next (next i)))
      (s.point_nonzero (next (next i)))
    simpa [j, ←hs] using hsecond.2
  have hwide : Real.pi*(351/1000) < 2*Real.pi/5 := by nlinarith [Real.pi_pos]
  have hxy := signedIncrement_eq_arg_sub (pointComplex_ne_zero (s.point_nonzero i))
    (pointComplex_ne_zero (s.point_nonzero (next i))) hb (hx.trans hwide) (hy.trans hwide)
  have hyz := signedIncrement_eq_arg_sub (pointComplex_ne_zero (s.point_nonzero (next i)))
    (pointComplex_ne_zero (s.point_nonzero (next (next i)))) hb (hy.trans hwide) (hz.trans hwide)
  change |Complex.arg (y/x) + Complex.arg (z/y)| < 2*Real.pi*(351/1000)
  rw [hxy, hyz]
  have heq : Complex.arg (y/b)-Complex.arg (x/b) +
      (Complex.arg (z/b)-Complex.arg (y/b)) = Complex.arg (z/b)-Complex.arg (x/b) := by ring
  rw [heq]
  have habs := abs_sub (Complex.arg (z/b)) (Complex.arg (x/b))
  linarith

/-- Two disjoint repeated neighboring supports cannot carry a nonzero
five-cycle winding. -/
theorem fiveCycle_of_two_adjacent_shared (s : SmallCycleInput 5) (i : Fin 5)
    (hfirst : s.support i = s.support (next i))
    (hsecond : s.support (next (next i)) = s.support (next (next (next i)))) :
    |∑ j : Fin 5, signedIncrement (s.point j) (s.point (next j))| < 2*Real.pi := by
  let f : Fin 5 → ℝ := fun j => signedIncrement (s.point j) (s.point (next j))
  let i1 := next i
  let i2 := next i1
  let i3 := next i2
  let i4 := next i3
  have hA : |f i + f i1| < 2*Real.pi*(351/1000) :=
    smallCycle_adjacent_shared_351 5 s i hfirst
  have hB : |f i2 + f i3| < 2*Real.pi*(351/1000) :=
    smallCycle_adjacent_shared_351 5 s i2 hsecond
  have hC : |f i4| < 2*Real.pi*(149/500) :=
    smallCycle_edge_increment_149_500 5 s i4
  have hsum : (∑ j : Fin 5, f j) = f i + f i1 + f i2 + f i3 + f i4 := by
    fin_cases i <;> simp [Fin.sum_univ_succ, i1, i2, i3, i4, next] <;> ring
  change |∑ j : Fin 5, f j| < 2*Real.pi
  rw [hsum]
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp hA
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hB
  obtain ⟨hc₁,hc₂⟩ := abs_lt.mp hC
  apply abs_lt.mpr
  constructor <;> linarith

theorem fiveCycle_not_two_adjacent_shared (s : SmallCycleInput 5)
    (hwind : (∑ i : Fin 5, signedIncrement (s.point i) (s.point (next i))) ≠ 0)
    (i : Fin 5) :
    ¬ (s.support i = s.support (next i) ∧
      s.support (next (next i)) = s.support (next (next (next i)))) := by
  rintro ⟨hfirst,hsecond⟩
  apply hwind
  exact angle_zero_of_abs_lt_two_pi (fiveCycle_coe_sum_zero s)
    (fiveCycle_of_two_adjacent_shared s i hfirst hsecond)

end
end DiskCovering.N16.Lower.Classification
