module

public import DiskCovering.N13.Lower.Residual.Forest.Checker
public import DiskCovering.Energy.Graph.Force

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest
open Energy.Graph (divergence force_work_upper)
open Geometry.Basic (dot dot_le_length_mul length vsmul vsub)

open DiskCovering
open scoped BigOperators

/-- An error of ε in each coordinate of the rounded midpoint normal
lowers its support on the entire arc by at most 2ε. Angles are in radians. -/
theorem rounded_arc_support {l u h x y eps : ℝ}
    (hl : l ≤ u) (hh : u ≤ h) (hwidth : (h-l)/2 ≤ Real.pi)
    (hx : |x - Real.cos ((l+h)/2)| ≤ eps)
    (hy : |y - Real.sin ((l+h)/2)| ≤ eps) :
    Real.cos ((h-l)/2) - 2*eps ≤ x*Real.cos u + y*Real.sin u := by
  have hc : Real.cos ((h-l)/2) ≤ Real.cos (((l+h)/2)-u) := by
    rw [← Real.cos_abs (((l+h)/2)-u)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwidth
    apply abs_le.mpr
    constructor <;> linarith
  have ex : |(x - Real.cos ((l+h)/2)) * Real.cos u| ≤ eps := by
    rw [abs_mul]
    calc
      _ ≤ |x - Real.cos ((l+h)/2)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ eps := by simpa using hx
  have ey : |(y - Real.sin ((l+h)/2)) * Real.sin u| ≤ eps := by
    rw [abs_mul]
    calc
      _ ≤ |y - Real.sin ((l+h)/2)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ eps := by simpa using hy
  rw [Real.cos_sub] at hc
  nlinarith only [hc, (abs_le.mp ex).1, (abs_le.mp ey).1]

/-- The integer normal and support encoded in a passing row apply at
every angular parameter between its two endpoints, including the split. -/
theorem checkCap_support {a : CapRow} (ha : checkCap a = true) {u : ℝ}
    (hu₀ : (a.arc.lo : ℝ) ≤ u) (hu₁ : u ≤ (a.arc.hi : ℝ)) :
    (a.offset : ℝ)/10^18 ≤ (a.nx : ℝ)/10^15*Real.cos (2*Real.pi*u/160000) +
      (a.ny : ℝ)/10^15*Real.sin (2*Real.pi*u/160000) := by
  unfold checkCap at ha
  simp only [Bool.and_eq_true] at ha
  have hArc := ha.1.1.1.1
  unfold checkArc at hArc
  have hRange := of_decide_eq_true hArc
  have hnx := Exact.Interval.RationalTrig50.checkCosPi_sound ha.1.1.2
  have hny := Exact.Interval.RationalTrig50.checkSinPi_sound ha.1.2
  have hw := (Exact.Interval.RationalTrig50.checkCosPi_sound ha.2).1
  dsimp [angle,IntBox.scaled,scaleA,scaleB,Exact.Interval.Contains] at hnx hny hw
  push_cast at hnx hny hw
  let l : ℝ := 2*Real.pi*a.arc.lo/160000
  let h : ℝ := 2*Real.pi*a.arc.hi/160000
  have hm : (l+h)/2 = Real.pi*((a.arc.lo+a.arc.hi : ℝ)/160000) := by dsimp [l,h]; ring
  have hd : (h-l)/2 = Real.pi*((a.arc.hi-a.arc.lo : ℝ)/160000) := by dsimp [l,h]; ring
  have hx : |(a.nx : ℝ)/10^15-Real.cos ((l+h)/2)| ≤ 1/10^15 := by
    rw [hm,abs_le]
    constructor <;> linarith [hnx.1,hnx.2]
  have hy : |(a.ny : ℝ)/10^15-Real.sin ((l+h)/2)| ≤ 1/10^15 := by
    rw [hm,abs_le]
    constructor <;> linarith [hny.1,hny.2]
  have hLo : l ≤ 2*Real.pi*u/160000 := by
    dsimp [l]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₀ (by positivity)) (by norm_num)
  have hHi : 2*Real.pi*u/160000 ≤ h := by
    dsimp [h]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ (by positivity)) (by norm_num)
  have hDiff : (a.arc.hi : ℝ)-a.arc.lo < 80000 := by exact_mod_cast hRange.2.2.2
  have hLength : (h-l)/2 ≤ Real.pi := by
    rw [hd]
    calc
      _ ≤ Real.pi*1 := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      _ = _ := mul_one _
  have hr := rounded_arc_support hLo hHi hLength hx hy
  rw [hd] at hr
  linarith

/-- Refer both the anchor force and its work to the fixed anchor (1,0).
The second nonnegative multiplier can be zero, as in all candidate leaves. -/
theorem relative_anchor_work {q a s : Point} {lam eta b supportNorm : ℝ}
    (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (hq : length q = 1)
    (hcap : b ≤ dot a q) (hs : length s ≤ supportNorm) :
    lam * (b - a.1) - eta * (supportNorm - s.1) ≤
      dot (vsub (vsmul lam a) (vsmul eta s)) (vsub q (1,0)) := by
  have hd := dot_le_length_mul s q
  rw [hq, mul_one] at hd
  have hupper := mul_le_mul_of_nonneg_left (hd.trans hs) heta
  have hlower := mul_le_mul_of_nonneg_left hcap hlam
  dsimp [dot, vsub, vsmul] at hupper hlower ⊢
  nlinarith only [hupper, hlower]

/-- A tree leaf eliminates every realization with this divergence and arc
support. The inequality is expressed in physical (unscaled) coordinates. -/
theorem force_work_exclusion {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (source targetNode : E → V) (force : E → Point) (z : V → Point)
    (r : ℝ) (rodBound : E → ℝ) (work : ℝ)
    (hr : 0 ≤ r)
    (hrods : ∀ e, length (vsub (z (source e)) (z (targetNode e))) ≤ r)
    (hnorm : ∀ e, length (force e) ≤ rodBound e)
    (hw : work ≤ ∑ v, dot (divergence source targetNode force v) (z v))
    (hsep : r * ∑ e, rodBound e < work) : False := by
  have hu := force_work_upper source targetNode force z hrods
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hnorm e)
  exact (not_lt_of_ge ((hw.trans hu).trans (mul_le_mul_of_nonneg_left hn hr))) hsep

/-- With positive endpoint dot products, every normalized convex combination
of the endpoints meets their common lower bound. -/
theorem normalized_chord_dot {p q a z : Point} {k u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hweight : 1 ≤ u+v)
    (hx : z.1 = u*p.1 + v*q.1) (hy : z.2 = u*p.2 + v*q.2)
    (hk : 0 ≤ k) (hp : k ≤ dot a p) (hq : k ≤ dot a q) :
    k ≤ dot a z := by
  have hd : dot a z = u*dot a p + v*dot a q := by
    unfold dot
    rw [hx,hy]
    ring
  rw [hd]
  have hleft := mul_le_mul_of_nonneg_left hp hu
  have hright := mul_le_mul_of_nonneg_left hq hv
  have htotal := mul_le_mul_of_nonneg_right hweight hk
  linarith

/-- On a short arc, positivity at both endpoints supplies a common
lower bound on the whole arc. This avoids a stationary-point argument. -/
theorem positive_endpoint_support {a : Point} {l u h k : ℝ}
    (hl : l ≤ u) (hu : u ≤ h) (hshort : h-l < Real.pi)
    (hk : 0 ≤ k)
    (hp : k ≤ dot a (Real.cos l,Real.sin l))
    (hq : k ≤ dot a (Real.cos h,Real.sin h)) :
    k ≤ dot a (Real.cos u,Real.sin u) := by
  by_cases hh : l = h
  · have he : u = l := by linarith
    simpa only [he] using hp
  have hden := Real.sin_pos_of_pos_of_lt_pi (show 0 < h-l by
    have hlt : l < h := lt_of_le_of_ne (hl.trans hu) hh
    linarith) hshort
  have h₁ : 0 ≤ Real.sin (h-u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h₂ : 0 ≤ Real.sin (u-l) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hadd : Real.sin (h-l) = Real.sin (h-u)*Real.cos (u-l) +
      Real.cos (h-u)*Real.sin (u-l) := by
    rw [← Real.sin_add]
    congr 1
    ring
  have hsum : Real.sin (h-l) ≤ Real.sin (h-u)+Real.sin (u-l) := by
    have h₃ := mul_le_mul_of_nonneg_left (Real.cos_le_one (u-l)) h₁
    have h₄ := mul_le_mul_of_nonneg_right (Real.cos_le_one (h-u)) h₂
    linarith
  have hid : Real.sin (h-l)*dot a (Real.cos u,Real.sin u) =
      Real.sin (h-u)*dot a (Real.cos l,Real.sin l) +
      Real.sin (u-l)*dot a (Real.cos h,Real.sin h) := by
    simp only [dot, Real.sin_sub]
    ring
  have hbound : Real.sin (h-l)*k ≤ Real.sin (h-l)*dot a (Real.cos u,Real.sin u) := by
    rw [hid]
    calc
      _ ≤ (Real.sin (h-u)+Real.sin (u-l))*k := mul_le_mul_of_nonneg_right hsum hk
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hp h₁) (mul_le_mul_of_nonneg_left hq h₂)
  by_contra! hfail
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left hfail hden)

end DiskCovering.N13.Lower.Residual.Forest
