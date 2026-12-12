module

public import DiskCovering.N6.Lower.Classification.Star.StarScalar
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
Weighted three-ear angle inequality.  The inputs are six arc deficits in
cyclic order; extracting them from actual Voronoi cells remains a separate
geometric obligation.
-/

namespace DiskCovering.N6.Lower.Classification.Star.StarScalar

private theorem sin_ge_two_thirds (x : ℝ)
    (hx : (37/25 : ℝ) ≤ x) (hy : x ≤ 12/5) :
    (2/3 : ℝ) ≤ Real.sin x := by
  have hsmall : (2/3 : ℝ) < Real.sin (37/50) := by
    have hs := Real.sin_gt_sub_cube (x := (37/50 : ℝ)) (by norm_num)
    norm_num at hs ⊢
    linarith
  have hp : (314/100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  by_cases hmid : x ≤ Real.pi/2
  · have hmon := Real.monotoneOn_sin
      (show (37/50 : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith)
      (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith)
      (by linarith : (37/50 : ℝ) ≤ x)
    linarith
  · have hmon := Real.monotoneOn_sin
      (show (37/50 : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith)
      (show Real.pi-x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith)
      (by linarith : (37/50 : ℝ) ≤ Real.pi-x)
    rw [Real.sin_pi_sub] at hmon
    linarith

/-- Actual alternating midpoint gaps have strictly positive sine, uniformly
throughout the full six-arc domain. -/
theorem midpoint_weights_positive
    (B a0 a1 a2 b0 b1 b2 : ℝ) (hB : B ≤ 3/5)
    (ha0 : 0 ≤ a0 ∧ a0 ≤ B) (ha1 : 0 ≤ a1 ∧ a1 ≤ B)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ B) (hb0 : 0 ≤ b0 ∧ b0 ≤ B)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ B) (hb2 : 0 ≤ b2 ∧ b2 ≤ B)
    (hsum : a0+a1+a2+b0+b1+b2 = Real.pi) :
    (2/3 : ℝ) ≤ Real.sin (a1+2*b1+a2) ∧
    (2/3 : ℝ) ≤ Real.sin (a2+2*b2+a0) ∧
    (2/3 : ℝ) ≤ Real.sin (a0+2*b0+a1) := by
  have hp : (314/100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  repeat' constructor
  all_goals
    apply sin_ge_two_thirds <;> linarith

/-- The weighted mean of the three central half-arcs is at least
`π/3-B`.  The weights are the sine of their cyclic midpoint gaps. -/
theorem weighted_three_ear_angles
    (B u0 u1 u2 v0 v1 v2 : ℝ)
    (hB : B ≤ 3/5)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (hsum : u0+u1+u2+v0+v1+v2 = 6*B-Real.pi) :
    let E := v0+v1+v2
    let w0 := Real.sin (Real.pi-2*B+u0+E-2*v1)
    let w1 := Real.sin (Real.pi-2*B+u1+E-2*v2)
    let w2 := Real.sin (Real.pi-2*B+u2+E-2*v0)
    (Real.pi/3-B)*(w0+w1+w2) ≤
      (B-u0)*w0+(B-u1)*w1+(B-u2)*w2 := by
  dsimp only
  let D : ℝ := 6*B-Real.pi
  let E : ℝ := v0+v1+v2
  let z0 : ℝ := Real.sin (Real.pi-2*B+u0)
  let z1 : ℝ := Real.sin (Real.pi-2*B+u1)
  let z2 : ℝ := Real.sin (Real.pi-2*B+u2)
  let w0 : ℝ := Real.sin (Real.pi-2*B+u0+E-2*v1)
  let w1 : ℝ := Real.sin (Real.pi-2*B+u1+E-2*v2)
  let w2 : ℝ := Real.sin (Real.pi-2*B+u2+E-2*v0)
  have hp : (314/100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hE : 0 ≤ E := by dsimp [E]; linarith
  have hsum' : u0+u1+u2+E = D := by dsimp [D,E]; linarith
  have hD : D ≤ 23/50 := by dsimp [D]; linarith
  have hu0D : u0 ≤ D := by linarith
  have hu1D : u1 ≤ D := by linarith
  have hu2D : u2 ≤ D := by linarith
  have hzanti (u v : ℝ) (hu : 0 ≤ u) (huD : u ≤ D)
      (hv : 0 ≤ v) (hvD : v ≤ D) (huv : u ≤ v) :
      Real.sin (Real.pi-2*B+v) ≤ Real.sin (Real.pi-2*B+u) := by
    have hleft : 2*B-v ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
      dsimp [D] at *
      constructor <;> linarith
    have hright : 2*B-u ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
      dsimp [D] at *
      constructor <;> linarith
    have hm := Real.monotoneOn_sin hleft hright (by linarith : 2*B-v ≤ 2*B-u)
    have heqv : Real.sin (Real.pi-2*B+v) = Real.sin (2*B-v) := by
      rw [show Real.pi-2*B+v = Real.pi-(2*B-v) by ring, Real.sin_pi_sub]
    have hequ : Real.sin (Real.pi-2*B+u) = Real.sin (2*B-u) := by
      rw [show Real.pi-2*B+u = Real.pi-(2*B-u) by ring, Real.sin_pi_sub]
    linarith
  have h01 : (u0-u1)*(z0-z1) ≤ 0 := by
    by_cases h : u0 ≤ u1
    · have hz : z1 ≤ z0 := hzanti u0 u1 hu0 hu0D hu1 hu1D h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hz)
    · have hz : z0 ≤ z1 := hzanti u1 u0 hu1 hu1D hu0 hu0D (le_of_not_ge h)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge h))
        (sub_nonpos.mpr hz)
  have h02 : (u0-u2)*(z0-z2) ≤ 0 := by
    by_cases h : u0 ≤ u2
    · have hz : z2 ≤ z0 := hzanti u0 u2 hu0 hu0D hu2 hu2D h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hz)
    · have hz : z0 ≤ z2 := hzanti u2 u0 hu2 hu2D hu0 hu0D (le_of_not_ge h)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge h))
        (sub_nonpos.mpr hz)
  have h12 : (u1-u2)*(z1-z2) ≤ 0 := by
    by_cases h : u1 ≤ u2
    · have hz : z2 ≤ z1 := hzanti u1 u2 hu1 hu1D hu2 hu2D h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hz)
    · have hz : z1 ≤ z2 := hzanti u2 u1 hu2 hu2D hu1 hu1D (le_of_not_ge h)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge h))
        (sub_nonpos.mpr hz)
  have hdiff (u v : ℝ) (hv : 0 ≤ v) (hvE : v ≤ E) :
      |Real.sin (Real.pi-2*B+u+E-2*v) - Real.sin (Real.pi-2*B+u)| ≤ E := by
    calc
      _ ≤ |(Real.pi-2*B+u+E-2*v) - (Real.pi-2*B+u)| :=
        Real.abs_sin_sub_sin_le _ _
      _ = |E-2*v| := by congr 1; ring
      _ ≤ E := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd0 : |w0-z0| ≤ E := hdiff u0 v1 hv1 (by dsimp [E]; linarith)
  have hd1 : |w1-z1| ≤ E := hdiff u1 v2 hv2 (by dsimp [E]; linarith)
  have hd2 : |w2-z2| ≤ E := hdiff u2 v0 hv0 (by dsimp [E]; linarith)
  have hweight (u v : ℝ) (hu : 0 ≤ u) (huE : u+E ≤ D)
      (hv : 0 ≤ v) (hvE : v ≤ E) :
      (2/3 : ℝ) ≤ Real.sin (Real.pi-2*B+u+E-2*v) := by
    apply sin_ge_two_thirds
    · dsimp [D] at *
      linarith
    · dsimp [D] at *
      linarith
  have hw0 : (2/3 : ℝ) ≤ w0 := hweight u0 v1 hu0 (by linarith) hv1 (by dsimp [E]; linarith)
  have hw1 : (2/3 : ℝ) ≤ w1 := hweight u1 v2 hu1 (by linarith) hv2 (by dsimp [E]; linarith)
  have hw2 : (2/3 : ℝ) ≤ w2 := hweight u2 v0 hu2 (by linarith) hv0 (by dsimp [E]; linarith)
  have hbound := weighted_average_bound u0 u1 u2 E D z0 z1 z2 w0 w1 w2
    hu0 hu1 hu2 hE hsum' hD hw0 hw1 hw2 hd0 hd1 hd2 h01 h02 h12
  dsimp [D] at hbound
  dsimp [E,w0,w1,w2] at hbound
  nlinarith [hbound]

/-- The same inequality stated directly in terms of the six alternating
arc half-widths and the genuine sine weights of their midpoint gaps. -/
theorem weighted_three_ear_arcs
    (B a0 a1 a2 b0 b1 b2 : ℝ) (hB : B ≤ 3/5)
    (ha0 : a0 ≤ B) (ha1 : a1 ≤ B) (ha2 : a2 ≤ B)
    (hb0 : b0 ≤ B) (hb1 : b1 ≤ B) (hb2 : b2 ≤ B)
    (hsum : a0+a1+a2+b0+b1+b2 = Real.pi) :
    let w0 := Real.sin (a1+2*b1+a2)
    let w1 := Real.sin (a2+2*b2+a0)
    let w2 := Real.sin (a0+2*b0+a1)
    (Real.pi/3-B)*(w0+w1+w2) ≤ a0*w0+a1*w1+a2*w2 := by
  have h := weighted_three_ear_angles B (B-a0) (B-a1) (B-a2)
    (B-b0) (B-b1) (B-b2) hB (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at h ⊢
  have h0 : Real.pi-2*B+(B-a0)+((B-b0)+(B-b1)+(B-b2))-2*(B-b1) =
      a1+2*b1+a2 := by linarith
  have h1 : Real.pi-2*B+(B-a1)+((B-b0)+(B-b1)+(B-b2))-2*(B-b2) =
      a2+2*b2+a0 := by linarith
  have h2 : Real.pi-2*B+(B-a2)+((B-b0)+(B-b1)+(B-b2))-2*(B-b0) =
      a0+2*b0+a1 := by linarith
  rw [h0,h1,h2] at h
  simpa using h

end DiskCovering.N6.Lower.Classification.Star.StarScalar
