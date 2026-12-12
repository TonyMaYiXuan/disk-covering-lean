module

public import DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry

@[expose] public section

/-! Geometric size bounds for a genuine outer chord.  Both the selected
responsibility block and its full complementary block are counted.  These
lemmas precede outer-cap extraction: they do not assume a finite cap word,
a normal-form table, or the desired maximum number of deleted owners. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
open Geometry.Basic (dot dot_le_length_mul length vsub)

open Geometry.UnitDiskVoronoi Residual.Forest DiskCovering.N20.Lower.Classification.AngularGeometry

theorem complement_budget {n : ℕ} (u : Fin n → ℝ)
    (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u) (p : ℤ) (span : ℕ)
    (hs : span < n+1) :
    1-(lift u (p+(span : ℤ))-lift u (p-1)) ≤
      ((n+1-span-1 : ℕ) : ℝ)*arcUpper := by
  have h := (lift_span u hn hu (p+(span : ℤ)) (n+1-span-1)).2
  have he : p+(span : ℤ)+((n+1-span-1 : ℕ) : ℤ) = p-1+(n+1 : ℕ) := by omega
  rw [he,lift_period u hn] at h
  linarith

theorem four_nine_budget : cap 1+9*arcUpper < 1 := by
  norm_num [cap,capQ,capNumerator,denominator,arcUpper,arcUpperQ]

/-- A chord is oriented along the shorter *owner-index* path.  Its four
actual rods force the entire d+1-owner block to be short, and then the
complementary responsibility budget forces d ≤ B−11. -/
theorem outer_chord_span {n : ℕ} (u : Fin n → ℝ)
    (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (p : ℤ) (d : ℕ) (hhalf : 2*d ≤ n+1) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hpath : length (vsub (boundaryPoint (lift u (p-1)))
      (boundaryPoint (lift u (p+(d : ℤ))))) ≤ 4*r) :
    d ≤ (n+1)-11 ∧ lift u (p+(d : ℤ))-lift u (p-1) ≤ cap 1 := by
  have hd7 : d ≤ 7 := by omega
  have hdR : (d : ℝ) ≤ 7 := by exact_mod_cast hd7
  have hbudget : (d+1 : ℕ)*arcUpper+cap 1 < 1 := by
    norm_num [cap,capQ,capNumerator,denominator,arcUpper,arcUpperQ]
    nlinarith
  have hshort := window_short u hn hu p d 1 r (by decide) hr hrU hbudget
    (by simpa using hpath)
  refine ⟨?_,hshort⟩
  by_contra hbad
  have hd : d < n+1 := by omega
  have hc := complement_budget u hn hu p d hd
  have hcount : n+1-d-1 ≤ 9 := by omega
  have hcountR : ((n+1-d-1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast hcount
  have hA : 0 ≤ arcUpper := by norm_num [arcUpper,arcUpperQ]
  have hc' := hc.trans (mul_le_mul_of_nonneg_right hcountR hA)
  linarith [four_nine_budget]

theorem outer_chord_deleted_bound {n : ℕ} (u : Fin n → ℝ)
    (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (p : ℤ) (d : ℕ) (hd : 1 ≤ d) (hhalf : 2*d ≤ n+1) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hpath : length (vsub (boundaryPoint (lift u (p-1)))
      (boundaryPoint (lift u (p+(d : ℤ))))) ≤ 4*r) :
    d-1 ≤ (n+1)-12 := by
  have h := (outer_chord_span u hn hu p d hhalf hr hrU hpath).1
  omega

theorem boundaryPoint_length (a : ℝ) : length (boundaryPoint a) = 1 := by
  simp [length,boundaryPoint_sqNorm]

theorem dot_error_le {direction q c : Point}
    (hd : length direction = 1) {r : ℝ} (hc : length (vsub q c) ≤ r) :
    dot direction q-dot direction c ≤ r := by
  have h := dot_le_length_mul direction (vsub q c)
  rw [hd,one_mul] at h
  have he : dot direction (vsub q c) = dot direction q-dot direction c := by
    simp [dot,vsub]
    ring
  rw [he] at h
  exact h.trans hc

/-- All unit points in the same short cap have positive projection on its
midpoint direction.  A real owner within radius U keeps that projection
strictly positive, so its center lies in one common open half-plane. -/
theorem cap_owner_positive {lo hi t r : ℝ} {center : Point}
    (_hord : lo ≤ hi) (hspan : hi-lo ≤ cap 1) (ht : t ∈ Set.Icc lo hi)
    (hrU : r ≤ radiusUpper)
    (hrod : length (vsub (boundaryPoint t) center) ≤ r) :
    0 < dot (boundaryPoint ((lo+hi)/2)) center := by
  let arg := 2*Real.pi*(((lo+hi)/2)-t)
  have harg : |arg| ≤ Real.pi*cap 1 := by
    have hb : |(lo+hi)/2-t| ≤ cap 1/2 := by
      apply abs_le.mpr
      constructor <;> linarith [ht.1,ht.2]
    calc
      |arg| = (2*Real.pi)*|(lo+hi)/2-t| := by
        dsimp [arg]
        rw [abs_mul,abs_of_pos (by positivity : (0 : ℝ) < 2*Real.pi)]
      _ ≤ (2*Real.pi)*(cap 1/2) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = Real.pi*cap 1 := by ring
  have hcap : 0 < cap 1 ∧ cap 1 < 1/3 := by
    norm_num [cap,capQ,capNumerator,denominator]
  have habs : |arg| < Real.pi/3 := by
    have h := mul_lt_mul_of_pos_left hcap.2 Real.pi_pos
    nlinarith
  have hcos : (1/2 : ℝ) < Real.cos arg := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg arg)
      (show Real.pi/3 ≤ Real.pi by nlinarith [Real.pi_pos]) habs
    rw [Real.cos_pi_div_three] at h
    have hc : Real.cos |arg| = Real.cos arg := by
      rcases le_total 0 arg with ha | ha
      · rw [abs_of_nonneg ha]
      · rw [abs_of_nonpos ha,Real.cos_neg]
    simpa only [hc] using h
  have hdot : dot (boundaryPoint ((lo+hi)/2)) (boundaryPoint t) = Real.cos arg := by
    exact boundaryPoint_dot _ _
  have he := dot_error_le (boundaryPoint_length ((lo+hi)/2)) hrod
  rw [hdot] at he
  have hrhalf : radiusUpper < 1/2 := radiusUpper_lt_half
  linarith

end DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
