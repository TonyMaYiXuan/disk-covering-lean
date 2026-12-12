module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! A rational normal supports a whole closed unit-circle arc.
The finite checker certifies only rational trigonometric enclosures;
the passage from the endpoints to every real angle is proved below. -/

namespace DiskCovering.Geometry.Circle.RationalArcSupport
open DiskCovering.Geometry.Basic (dot)
open DiskCovering.Geometry.UnitDiskVoronoi

structure Certificate where
  midpoint : ℚ
  halfwidth : ℚ
  normalX : ℚ
  normalY : ℚ
  offset : ℚ
  error : ℚ

def check (c : Certificate) : Bool :=
  decide (0 ≤ c.halfwidth ∧ c.halfwidth ≤ 1/2 ∧ 0 ≤ c.error) &&
  Exact.Interval.RationalTrig.checkCosTurn c.midpoint (c.normalX-c.error) (c.normalX+c.error) &&
  Exact.Interval.RationalTrig.checkSinTurn c.midpoint (c.normalY-c.error) (c.normalY+c.error) &&
  Exact.Interval.RationalTrig.checkCosTurn c.halfwidth (c.offset+2*c.error) 1

noncomputable def normal (c : Certificate) : Point :=
  ((c.normalX : ℝ), (c.normalY : ℝ))

theorem sound (c : Certificate) (hc : check c = true) (theta : ℝ)
    (htheta : |theta - (c.midpoint : ℝ)| ≤ (c.halfwidth : ℝ)) :
    (c.offset : ℝ) ≤ dot (normal c) (boundaryPoint theta) := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hbase, hcos⟩, hsin⟩, hwidth⟩ := hc
  obtain ⟨hhalf0, hhalf1, heps0⟩ := of_decide_eq_true hbase
  have hhalf0R : (0 : ℝ) ≤ c.halfwidth := by exact_mod_cast hhalf0
  have hhalf1R : (c.halfwidth : ℝ) ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hhalf1
    norm_num at h ⊢
    exact h
  have hepsR : (0 : ℝ) ≤ c.error := by exact_mod_cast heps0
  have hx := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos
  have hy := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin
  have hw := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hwidth).1
  push_cast at hx hy hw
  have hex : |Real.cos (2*Real.pi*(c.midpoint : ℝ)) - (c.normalX : ℝ)| ≤
      (c.error : ℝ) := (abs_le).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hey : |Real.sin (2*Real.pi*(c.midpoint : ℝ)) - (c.normalY : ℝ)| ≤
      (c.error : ℝ) := (abs_le).2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hprodX : |(Real.cos (2*Real.pi*(c.midpoint : ℝ))-(c.normalX : ℝ)) *
      Real.cos (2*Real.pi*theta)| ≤ (c.error : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hex (Real.abs_cos_le_one _) (abs_nonneg _) hepsR).trans_eq
      (mul_one _)
  have hprodY : |(Real.sin (2*Real.pi*(c.midpoint : ℝ))-(c.normalY : ℝ)) *
      Real.sin (2*Real.pi*theta)| ≤ (c.error : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hey (Real.abs_sin_le_one _) (abs_nonneg _) hepsR).trans_eq
      (mul_one _)
  have hangle : |2*Real.pi*((c.midpoint : ℝ)-theta)| ≤
      2*Real.pi*(c.halfwidth : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left htheta (by positivity)
  have hcosine : Real.cos (2*Real.pi*(c.halfwidth : ℝ)) ≤
      dot (boundaryPoint c.midpoint) (boundaryPoint theta) := by
    rw [boundaryPoint_dot]
    have hbound : 2*Real.pi*(c.halfwidth : ℝ) ≤ Real.pi := by
      have hs := mul_le_mul_of_nonneg_left hhalf1R (by positivity : 0 ≤ 2*Real.pi)
      nlinarith only [hs]
    simpa only [Real.cos_abs] using
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hbound hangle
  have herror : dot (boundaryPoint c.midpoint) (boundaryPoint theta) -
      dot (normal c) (boundaryPoint theta) ≤ 2*(c.error : ℝ) := by
    have hpX := (abs_le.mp hprodX).2
    have hpY := (abs_le.mp hprodY).2
    dsimp [dot, boundaryPoint, normal]
    nlinarith
  linarith

end DiskCovering.Geometry.Circle.RationalArcSupport
