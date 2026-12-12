module

public import DiskCovering.N12.Lower.Energy.Farkas
public import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.N12.Lower.Energy.Farkas
meta import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section
/-! Continuous semantics for the graph-distance rows.  Every graph edge is
an actual radius rod.  A path gives the Euclidean chord bound and an actual
short lifted arc then gives precisely the rational row cap. -/

namespace DiskCovering.N12.Lower.Energy.Metric
open Root (squaredThreshold)
open Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)

noncomputable section

def rodDistance (p q : Point) : ℝ := length (vsub p q)

theorem rodDistance_nonneg (p q : Point) : 0 ≤ rodDistance p q :=
  length_nonneg _

theorem rodDistance_sq (p q : Point) : rodDistance p q ^ 2 = sqDist p q :=
  length_sq _

theorem rodDistance_triangle (p q z : Point) :
    rodDistance p q ≤ rodDistance p z + rodDistance z q := by
  have hdot := dot_le_length_mul (vsub p z) (vsub z q)
  have hs : sqDist p q = sqDist p z + sqDist z q +
      2*dot (vsub p z) (vsub z q) := by
    dsimp [sqDist, dot, vsub]
    ring
  have h1 := rodDistance_sq p q
  have h2 := rodDistance_sq p z
  have h3 := rodDistance_sq z q
  have hn1 := rodDistance_nonneg p q
  have hn2 := rodDistance_nonneg p z
  have hn3 := rodDistance_nonneg z q
  change dot (vsub p z) (vsub z q) ≤ rodDistance p z * rodDistance z q at hdot
  nlinarith

theorem path_rodDistance_le (p : ℕ → Point) (r : ℝ) (hr : 0 ≤ r)
    (d : ℕ) (he : ∀ k < d, sqDist (p k) (p (k+1)) ≤ r^2) :
    rodDistance (p 0) (p d) ≤ (d : ℝ)*r := by
  revert he
  induction d with
  | zero => intro he; simp [rodDistance, length, sqNorm, vsub]
  | succ d ih =>
    intro he
    have hi := ih (fun k hk => he k (Nat.lt_succ_of_lt hk))
    have hlast : rodDistance (p d) (p (d+1)) ≤ r :=
      length_le_of_sq_le hr (he d (Nat.lt_succ_self d))
    have ht := rodDistance_triangle (p 0) (p (d+1)) (p d)
    push_cast
    linarith

theorem path_sqDist_le (p : ℕ → Point) (r : ℝ) (hr : 0 ≤ r)
    (d : ℕ) (he : ∀ k < d, sqDist (p k) (p (k+1)) ≤ r^2) :
    sqDist (p 0) (p d) ≤ (d : ℝ)^2*r^2 := by
  have hl := path_rodDistance_le p r hr d he
  have hn := rodDistance_nonneg (p 0) (p d)
  have hb : 0 ≤ (d : ℝ)*r := mul_nonneg (Nat.cast_nonneg d) hr
  have hprod := mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hb hn)
  rw [← rodDistance_sq]
  nlinarith

def sinAlphaLower : ℕ → ℚ
  | 2 => 361107259881/1000000000000
  | 3 => 541659461001/1000000000000
  | 4 => 722211964533/1000000000000
  | 5 => 451381425179/500000000000
  | _ => 0

def sinAlphaUpper : ℕ → ℚ
  | 2 => 90276814971/250000000000
  | 3 => 135414865251/250000000000
  | 4 => 90276495567/125000000000
  | 5 => 902762850361/1000000000000
  | _ => 0

theorem sinAlpha_checked (d : ℕ) (hd : 2 ≤ d ∧ d ≤ 5) :
    Exact.Interval.RationalTrig.checkSinRadian (alpha d / 2) (sinAlphaLower d) (sinAlphaUpper d) =
      true := by
  obtain ⟨hdlo, hdhi⟩ := hd
  interval_cases d <;> native_decide

theorem alpha_positive (d : ℕ) (hd : 2 ≤ d ∧ d ≤ 5) : (0 : ℝ) < alpha d := by
  obtain ⟨hdlo, hdhi⟩ := hd
  interval_cases d <;> norm_num [alpha]

theorem alpha_lt_pi (d : ℕ) (hd : 2 ≤ d ∧ d ≤ 5) : (alpha d : ℝ) < Real.pi := by
  obtain ⟨hdlo, hdhi⟩ := hd
  have h : (alpha d : ℝ) < 3 := by interval_cases d <;> norm_num [alpha]
  exact h.trans Real.pi_gt_three

theorem alpha_metric_margin (d : ℕ) (hd : 2 ≤ d ∧ d ≤ 5) :
    (d : ℝ)^2 * (squaredThreshold : ℝ) <
      4*(Real.sin ((alpha d : ℝ)/2))^2 := by
  obtain ⟨hdlo, hdhi⟩ := hd
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound
    (alpha d/2) (sinAlphaLower d) (sinAlphaUpper d) (sinAlpha_checked d ⟨hdlo, hdhi⟩)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hs
  have hpos : (0 : ℝ) < sinAlphaLower d := by
    interval_cases d <;> norm_num [sinAlphaLower]
  have hmar : (d : ℝ)^2 * (squaredThreshold : ℝ) <
      4*(sinAlphaLower d : ℝ)^2 := by
    interval_cases d <;> norm_num [squaredThreshold, sinAlphaLower]
  nlinarith

/-- A chosen gap sum must be the actual minor arc.  The explicit `eta ≤ pi`
premise is discharged from `4*angleCap < pi` for every emitted metric row. -/
theorem short_arc_lt_alpha {d : ℕ} {r u v eta : ℝ}
    (hd : 2 ≤ d ∧ d ≤ 5) (hr : r^2 < (squaredThreshold : ℝ))
    (heta : 0 ≤ eta ∧ eta ≤ Real.pi)
    (hcos : Real.cos eta = Real.cos (v-u))
    (hchord : sqDist (Geometry.Wheel.PolarChordDistance.polarPoint 1 u)
      (Geometry.Wheel.PolarChordDistance.polarPoint 1 v) ≤ (d : ℝ)^2*r^2) :
    eta < (alpha d : ℝ) := by
  by_contra hn
  have ha := le_of_not_gt hn
  have hs := Geometry.Wheel.PolarChordDistance.sin_half_lower (alpha_positive d hd).le
    (alpha_lt_pi d hd).le ⟨ha, by linarith [alpha_lt_pi d hd]⟩
  have hsin0 : 0 ≤ Real.sin ((alpha d : ℝ)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [alpha_positive d hd]) (by linarith [alpha_lt_pi d hd, Real.pi_pos])
  have hid := Geometry.Wheel.PolarChordDistance.sqDist_polar_halfangle
    (R := 1) (S := 1) rfl rfl hcos
  norm_num at hid
  have hds : (0 : ℝ) < (d : ℝ)^2 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hcap := mul_lt_mul_of_pos_left hr hds
  have hmar := alpha_metric_margin d hd
  nlinarith

theorem short_arc_lt_alpha_of_path {d : ℕ} {r u v eta : ℝ}
    (p : ℕ → Point) (hp : p 0 = Geometry.Wheel.PolarChordDistance.polarPoint 1 u)
    (hq : p d = Geometry.Wheel.PolarChordDistance.polarPoint 1 v)
    (he : ∀ k < d, sqDist (p k) (p (k+1)) ≤ r^2)
    (hd : 2 ≤ d ∧ d ≤ 5) (hr0 : 0 ≤ r)
    (hr : r^2 < (squaredThreshold : ℝ))
    (heta : 0 ≤ eta ∧ eta ≤ Real.pi)
    (hcos : Real.cos eta = Real.cos (v-u)) : eta < (alpha d : ℝ) := by
  apply short_arc_lt_alpha hd hr heta hcos
  simpa [hp, hq] using path_sqDist_le p r hr0 d he

end
end DiskCovering.N12.Lower.Energy.Metric
