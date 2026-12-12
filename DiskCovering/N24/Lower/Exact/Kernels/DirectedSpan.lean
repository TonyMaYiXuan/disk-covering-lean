module

public import DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan
open DiskCovering.Geometry.Basic (cross dot)
open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

structure Certificate where
  lo : ℚ
  hi : ℚ
  x : ℚ
  y : ℚ
  b : ℚ
  err : ℚ

def check (c : Certificate) : Bool :=
  (((decide (0≤c.lo ∧ c.lo≤c.hi ∧ c.hi≤1 ∧ c.hi-c.lo ≤ 1 ∧ 0≤c.err) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn ((c.lo+c.hi)/2) (c.x-c.err) (c.x+c.err)) &&
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn ((c.lo+c.hi)/2) (c.y-c.err) (c.y+c.err)) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn ((c.hi-c.lo)/2) (c.b+2*c.err) 2)

private theorem one_error {a d e : ℝ} (h : |a| ≤ e) (hd : |d| ≤ 1) : -(e) ≤ a*d := by
  have hh : |a*d| ≤ e := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans h
  exact (abs_le.mp hh).1

theorem angular_sound (c : Certificate) (h : check c = true)
    {t : ℝ} (ht : t ∈ Set.Icc (c.lo:ℝ) c.hi) :
    (c.b:ℝ) ≤ (c.x:ℝ)*Real.cos (2*Real.pi*t)+(c.y:ℝ)*Real.sin (2*Real.pi*t) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hlh,hh,hw,he⟩,hx⟩,hy⟩,hb⟩ := h
  have cx := DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hx
  have sy := DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hy
  have cw := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hb).1
  push_cast at cx sy cw
  let m := 2*Real.pi*((c.lo+c.hi:ℝ)/2)
  let w := 2*Real.pi*((c.hi-c.lo:ℝ)/2)
  let z := 2*Real.pi*t
  have hdx : |(c.x:ℝ)-Real.cos m| ≤ c.err := by apply abs_le.mpr; dsimp [m]; constructor <;> linarith [cx.1,cx.2]
  have hdy : |(c.y:ℝ)-Real.sin m| ≤ c.err := by apply abs_le.mpr; dsimp [m]; constructor <;> linarith [sy.1,sy.2]
  have hl' : (c.lo:ℝ) ≤ t := ht.1
  have hh' : t ≤ (c.hi:ℝ) := ht.2
  have hdist : |z-m| ≤ w := by
    apply abs_le.mpr
    have a := mul_le_mul_of_nonneg_left hl' Real.pi_pos.le
    have b := mul_le_mul_of_nonneg_left hh' Real.pi_pos.le
    dsimp [w,z,m]
    constructor <;> linarith
  have hw' : w ≤ Real.pi := by
    have a : (c.hi:ℝ)-(c.lo:ℝ) ≤ 1 := by exact_mod_cast hw
    have b := mul_le_mul_of_nonneg_left a Real.pi_pos.le
    dsimp [w]
    linarith
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (z-m)) hw' hdist
  rw [Real.cos_abs,Real.cos_sub] at hcos
  have ex := one_error hdx (Real.abs_cos_le_one z)
  have ey := one_error hdy (Real.abs_sin_le_one z)
  change (c.b:ℝ) ≤ (c.x:ℝ)*Real.cos z+(c.y:ℝ)*Real.sin z
  change (c.b:ℝ)+2*(c.err:ℝ) ≤ Real.cos w at cw
  nlinarith

theorem on_boundary (c : Certificate) (hc : check c = true) {u v : ℝ}
    (h : v-u ∈ Set.Icc (c.lo:ℝ) c.hi) :
    (c.b:ℝ) ≤ (c.x:ℝ)*dot (boundaryPoint u) (boundaryPoint v) +
      (c.y:ℝ)*cross (boundaryPoint u) (boundaryPoint v) := by
  have a := angular_sound c hc h
  rw [mul_sub,Real.cos_sub,Real.sin_sub] at a
  dsimp [boundaryPoint,dot,cross]
  nlinarith

end DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan
