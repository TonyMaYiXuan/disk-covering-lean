module

public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!

Repair of the pointwise chord-angle step. If a,b <= r and z=sin(alpha/2)^2,
then chord^2=(a-b)^2+4abz is bounded by r^2*max(1,4z), not always by 4r^2z.
Clipping the center angle upward to pi/3 gives a valid bound for every angle.
The final theorem is tied to two actual unit-circle endpoints and the actual
Euclidean distances and dot product at their covering-disk center.

-/

namespace DiskCovering.Geometry.Circle.ClippedChord
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)
noncomputable section

def chordSquare (a b z : ℝ) : ℝ := (a - b) ^ 2 + 4 * a * b * z

theorem chordSquare_small {r a b z : ℝ}
    (hr : 0 ≤ r) (ha0 : 0 ≤ a) (har : a ≤ r)
    (hb0 : 0 ≤ b) (hbr : b ≤ r) (hz : z ≤ 1 / 4) :
    chordSquare a b z ≤ r ^ 2 := by
  have hzprod := mul_le_mul_of_nonneg_left (show 4 * z ≤ 1 by linarith)
    (mul_nonneg ha0 hb0)
  rcases le_total a b with hab | hba
  · have hp := mul_nonpos_of_nonneg_of_nonpos ha0 (sub_nonpos.mpr hab)
    have hb2 : b ^ 2 ≤ r ^ 2 := by nlinarith [hb0, hbr, hr]
    unfold chordSquare
    nlinarith [hzprod, hp, hb2]
  · have hp := mul_nonpos_of_nonneg_of_nonpos hb0 (sub_nonpos.mpr hba)
    have ha2 : a ^ 2 ≤ r ^ 2 := by nlinarith [ha0, har, hr]
    unfold chordSquare
    nlinarith [hzprod, hp, ha2]

theorem chordSquare_large {r a b z : ℝ}
    (hr : 0 ≤ r) (ha0 : 0 ≤ a) (har : a ≤ r)
    (hb0 : 0 ≤ b) (hbr : b ≤ r) (hz : 1 / 4 ≤ z) :
    chordSquare a b z ≤ 4 * r ^ 2 * z := by
  have hz0 : 0 ≤ 4 * z := by linarith
  have hz1 : 0 ≤ 4 * z - 1 := by linarith
  rcases le_total a b with hab | hba
  · have hp : 0 ≤ (b - a) * ((4 * z - 1) * b + a) := by
      exact mul_nonneg (sub_nonneg.mpr hab)
        (add_nonneg (mul_nonneg hz1 hb0) ha0)
    have hb2 : b ^ 2 ≤ r ^ 2 := by nlinarith [hb0, hbr, hr]
    have hm := mul_le_mul_of_nonneg_left hb2 hz0
    unfold chordSquare
    nlinarith [hp, hm]
  · have hp : 0 ≤ (a - b) * ((4 * z - 1) * a + b) := by
      exact mul_nonneg (sub_nonneg.mpr hba)
        (add_nonneg (mul_nonneg hz1 ha0) hb0)
    have ha2 : a ^ 2 ≤ r ^ 2 := by nlinarith [ha0, har, hr]
    have hm := mul_le_mul_of_nonneg_left ha2 hz0
    unfold chordSquare
    nlinarith [hp, hm]

theorem chordSquare_mono {a b z Z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z ≤ Z) :
    chordSquare a b z ≤ chordSquare a b Z := by
  have h := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4 * a * b)
  unfold chordSquare
  linarith

/-- Exact rectangle bound, including the unequal-distance corner. -/
theorem chordSquare_le_max {r a b z : ℝ}
    (hr : 0 ≤ r) (ha0 : 0 ≤ a) (har : a ≤ r)
    (hb0 : 0 ≤ b) (hbr : b ≤ r) :
    chordSquare a b z ≤ r ^ 2 * max 1 (4 * z) := by
  by_cases hz : z ≤ 1 / 4
  · have h := chordSquare_small hr ha0 har hb0 hbr hz
    rw [max_eq_left (by linarith : 4 * z ≤ 1), mul_one]
    exact h
  · have h := chordSquare_large hr ha0 har hb0 hbr (by linarith : 1 / 4 ≤ z)
    rw [max_eq_right (by linarith : 1 ≤ 4 * z)]
    nlinarith [h]

/-- Law of cosines in the project's actual squared-distance representation. -/
theorem sqDist_eq_chordSquare {p q center : Point} {alpha : ℝ}
    (hGram : dot (vsub p center) (vsub q center) =
      length (vsub p center) * length (vsub q center) * Real.cos alpha) :
    sqDist p q = chordSquare (length (vsub p center))
      (length (vsub q center)) ((Real.sin (alpha / 2)) ^ 2) := by
  have hid : sqDist p q = sqNorm (vsub p center) + sqNorm (vsub q center) -
      2 * dot (vsub p center) (vsub q center) := by
    unfold sqDist sqNorm vsub dot
    ring
  have hcos : Real.cos alpha = 1 - 2 * (Real.sin (alpha / 2)) ^ 2 := by
    calc
      Real.cos alpha = Real.cos (2 * (alpha / 2)) := by congr 1; ring
      _ = _ := Real.cos_two_mul_eq_one_sub (alpha / 2)
  rw [hid, ← length_sq (vsub p center), ← length_sq (vsub q center), hGram, hcos]
  unfold chordSquare
  ring

/-- The clipped angle has enough half-angle sine for both rectangle corners. -/
theorem clipped_sine_bounds {alpha : ℝ} (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi) :
    1 / 2 ≤ Real.sin (max alpha (Real.pi / 3) / 2) ∧
    Real.sin (alpha / 2) ≤ Real.sin (max alpha (Real.pi / 3) / 2) ∧
    0 ≤ Real.sin (alpha / 2) := by
  let A := max alpha (Real.pi / 3)
  have hAlo : Real.pi / 3 ≤ A := le_max_right _ _
  have hAalpha : alpha ≤ A := le_max_left _ _
  have hApi : A ≤ Real.pi := max_le hapi (by linarith [Real.pi_pos])
  have hhalf := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
    (by linarith : A / 2 ≤ Real.pi / 2)
    (by linarith : Real.pi / 6 ≤ A / 2)
  have hcompare := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ alpha / 2)
    (by linarith : A / 2 ≤ Real.pi / 2)
    (by linarith : alpha / 2 ≤ A / 2)
  refine ⟨?_, hcompare, ?_⟩
  · simpa only [Real.sin_pi_div_six] using hhalf
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])

/-- Corrected endpoint-lens relation. `hGram` is the defining cosine identity
of the actual center angle; it is tied to the same endpoint vectors. -/
theorem boundary_halfarc_le_clipped {r alpha u : ℝ} {center : Point}
    (hr : 0 ≤ r) (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi)
    (hu0 : 0 ≤ u) (huhalf : u ≤ Real.pi / 2)
    (hp : sqDist (Real.cos u, Real.sin u) center ≤ r ^ 2)
    (hm : sqDist (Real.cos u, -Real.sin u) center ≤ r ^ 2)
    (hGram : dot (vsub (Real.cos u, Real.sin u) center)
        (vsub (Real.cos u, -Real.sin u) center) =
      length (vsub (Real.cos u, Real.sin u) center) *
        length (vsub (Real.cos u, -Real.sin u) center) * Real.cos alpha) :
    u ≤ Real.arcsin (r * Real.sin (max alpha (Real.pi / 3) / 2)) := by
  let p : Point := (Real.cos u, Real.sin u)
  let q : Point := (Real.cos u, -Real.sin u)
  let a := length (vsub p center)
  let b := length (vsub q center)
  let S := Real.sin (max alpha (Real.pi / 3) / 2)
  have ha : 0 ≤ a := length_nonneg _
  have hb : 0 ≤ b := length_nonneg _
  have har : a ≤ r := length_le_of_sq_le hr hp
  have hbr : b ≤ r := length_le_of_sq_le hr hm
  obtain ⟨hSlo, hScompare, hsin0⟩ := clipped_sine_bounds ha0 hapi
  have hS0 : 0 ≤ S := by dsimp [S]; linarith [hSlo]
  have hS2 : 1 / 4 ≤ S ^ 2 := by dsimp [S]; nlinarith [hSlo]
  have hz : (Real.sin (alpha / 2)) ^ 2 ≤ S ^ 2 := by
    dsimp [S]
    nlinarith [hScompare, hsin0, hSlo]
  have hbound := (chordSquare_mono ha hb hz).trans
    (chordSquare_large hr ha har hb hbr hS2)
  have hchordBound : sqDist p q ≤ 4 * r ^ 2 * S ^ 2 := by
    rw [sqDist_eq_chordSquare hGram]
    exact hbound
  have hchord : sqDist p q = 4 * (Real.sin u) ^ 2 := by
    unfold p q sqDist
    ring
  have hsquare : (Real.sin u) ^ 2 ≤ (r * S) ^ 2 := by
    rw [hchord] at hchordBound
    nlinarith [hchordBound]
  have hsinu0 : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hprod0 : 0 ≤ r * S := mul_nonneg hr hS0
  have hsin : Real.sin u ≤ r * S := by nlinarith [hsquare, hsinu0, hprod0]
  have h := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) huhalf] at h
  exact h

end
end DiskCovering.Geometry.Circle.ClippedChord
