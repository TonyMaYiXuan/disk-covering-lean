module

public import DiskCovering.N11.Lower.Classification.RadialCapCore

@[expose] public section

/-!
Small coordinate lemmas for the remaining Voronoi circle/line adapter.

These coordinate lemmas establish the exact affine bisector equation, a
strict secant discriminant for distinct centers inside the unit disk, exactly
two circle intersections, and a rational local circle parameter with a
nonzero tangent coefficient.  The owner switch is proved where the actual
Voronoi cells are constructed.
-/

namespace DiskCovering.N11.Lower.Classification.RadialCapCore

noncomputable section

def subPoint (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

theorem sqNorm_subPoint (p q : Point) : sqNorm (subPoint p q) = sqDist p q := rfl

theorem distance_difference_affine (x a b : Point) :
    sqDist x a - sqDist x b =
      2 * dot (subPoint b a) x + sqNorm a - sqNorm b := by
  dsimp [sqDist, dot, subPoint, sqNorm]
  ring

theorem equidistance_iff_bisector (x a b : Point) :
    sqDist x a = sqDist x b ↔
      2 * dot (subPoint b a) x = sqNorm b - sqNorm a := by
  have h := distance_difference_affine x a b
  constructor <;> intro heq <;> linarith

/-- The bisector of two distinct strictly interior centers is a secant,
never a tangent to the target circle.  No additional GP condition is used.
The inequality is denominator-free. -/
theorem bisector_strict_secant (a b : Point)
    (ha : sqNorm a < 1) (hb : sqNorm b < 1) (hab : a ≠ b) :
    (sqNorm b - sqNorm a) ^ 2 < 4 * sqDist a b := by
  have hd : 0 < sqDist a b := sqDist_pos_of_ne hab
  have hsum : sqNorm (addPoint a b) + sqDist a b =
      2 * sqNorm a + 2 * sqNorm b := by
    dsimp [sqNorm, sqDist, addPoint]
    ring
  have hslt : sqNorm (addPoint a b) < 4 := by linarith
  have hlagrange :
      (sqNorm b - sqNorm a) ^ 2 +
        4 * (a.1 * b.2 - a.2 * b.1) ^ 2 =
      sqDist a b * sqNorm (addPoint a b) := by
    dsimp [sqNorm, sqDist, addPoint]
    ring
  have hpositive : 0 < sqDist a b * (4 - sqNorm (addPoint a b)) :=
    mul_pos hd (by linarith)
  nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]

theorem frame_injective_of_sqNorm_ne_zero {u : Point} (hu : sqNorm u ≠ 0) :
    Function.Injective (frame u) := by
  intro p q hpq
  apply (sqDist_eq_zero_iff p q).mp
  have hzero : sqDist (frame u p) (frame u q) = 0 := by
    rw [hpq]
    simp [sqDist]
  rw [frame_sqDist] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hu

/-- A nonzero-normal line has at most two intersections with the unit
circle.  The proof uses squared coordinates and works for secants or
tangents; it needs no preselected angle or square-root branch. -/
theorem unit_circle_line_third_eq
    (u : Point) (h : ℝ) (A B C : Point)
    (hu : sqNorm u ≠ 0) (hAB : A ≠ B)
    (hA : sqNorm A = 1) (hB : sqNorm B = 1) (hC : sqNorm C = 1)
    (hAL : dot u A = h) (hBL : dot u B = h) (hCL : dot u C = h) :
    C = A ∨ C = B := by
  let a := (frame u A).2
  let b := (frame u B).2
  let c := (frame u C).2
  have hFA : frame u A = (h, a) := Prod.ext hAL rfl
  have hFB : frame u B = (h, b) := Prod.ext hBL rfl
  have hFC : frame u C = (h, c) := Prod.ext hCL rfl
  have hNA : h ^ 2 + a ^ 2 = sqNorm u := by
    have hn := frame_sqNorm u A
    rw [hA, mul_one] at hn
    simpa only [hFA, sqNorm] using hn
  have hNB : h ^ 2 + b ^ 2 = sqNorm u := by
    have hn := frame_sqNorm u B
    rw [hB, mul_one] at hn
    simpa only [hFB, sqNorm] using hn
  have hNC : h ^ 2 + c ^ 2 = sqNorm u := by
    have hn := frame_sqNorm u C
    rw [hC, mul_one] at hn
    simpa only [hFC, sqNorm] using hn
  have hab : a ≠ b := by
    intro hab
    apply hAB
    apply frame_injective_of_sqNorm_ne_zero hu
    rw [hFA, hFB, hab]
  have hb : b = -a := by
    have hs : b ^ 2 = a ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with heq | heq
    · exact False.elim (hab heq.symm)
    · exact heq
  have hc : c = a ∨ c = -a := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linarith
  rcases hc with hc | hc
  · left
    apply frame_injective_of_sqNorm_ne_zero hu
    rw [hFC, hFA, hc]
  · right
    apply frame_injective_of_sqNorm_ne_zero hu
    rw [hFC, hFB, hb, hc]

/-! ## Explicit secant points and a rational local circle parameter. -/

def unframe (u p : Point) : Point :=
  ((u.1 * p.1 - u.2 * p.2) / sqNorm u,
    (u.2 * p.1 + u.1 * p.2) / sqNorm u)

theorem frame_unframe (u p : Point) (hu : sqNorm u ≠ 0) :
    frame u (unframe u p) = p := by
  have hd : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := hu
  apply Prod.ext <;>
    dsimp [frame, unframe, dot, sqNorm] <;>
    field_simp [hd] <;> ring

/-- A strict secant has exactly two distinct unit-circle points.  The
construction and completeness use no angle choices or topology. -/
theorem exists_exactly_two_unit_circle_line_points
    (u : Point) (h : ℝ) (hsec : h ^ 2 < sqNorm u) :
    ∃ A B : Point, A ≠ B ∧ sqNorm A = 1 ∧ sqNorm B = 1 ∧
      dot u A = h ∧ dot u B = h ∧
      ∀ C : Point, sqNorm C = 1 → dot u C = h → C = A ∨ C = B := by
  have hu : 0 < sqNorm u := lt_of_le_of_lt (sq_nonneg h) hsec
  let k := Real.sqrt (sqNorm u - h ^ 2)
  have hk : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hsec)
  have hksq : k ^ 2 = sqNorm u - h ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hsec.le)
  let A := unframe u (h, k)
  let B := unframe u (h, -k)
  have hFA : frame u A = (h, k) := frame_unframe u (h, k) hu.ne'
  have hFB : frame u B = (h, -k) := frame_unframe u (h, -k) hu.ne'
  have hA : sqNorm A = 1 := by
    have hn := frame_sqNorm u A
    rw [hFA] at hn
    change h ^ 2 + k ^ 2 = sqNorm u * sqNorm A at hn
    have heq : sqNorm u * (sqNorm A - 1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hu.ne')
  have hB : sqNorm B = 1 := by
    have hn := frame_sqNorm u B
    rw [hFB] at hn
    change h ^ 2 + (-k) ^ 2 = sqNorm u * sqNorm B at hn
    have heq : sqNorm u * (sqNorm B - 1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hu.ne')
  have hAB : A ≠ B := by
    intro heq
    have hs : k = -k := by
      have hframes := congrArg (fun p => (frame u p).2) heq
      simpa only [hFA, hFB] using hframes
    linarith
  have hAL : dot u A = h := congrArg Prod.fst hFA
  have hBL : dot u B = h := congrArg Prod.fst hFB
  refine ⟨A, B, hAB, hA, hB, hAL, hBL, ?_⟩
  intro C hC hCL
  exact unit_circle_line_third_eq u h A B C hu.ne' hAB hA hB hC hAL hBL hCL

def rot90 (p : Point) : Point := (-p.2, p.1)

def circleParameter (A : Point) (t : ℝ) : Point :=
  scale (1 / (1 + t ^ 2))
    (addPoint (scale (1 - t ^ 2) A) (scale (2 * t) (rot90 A)))

theorem circleParameter_zero (A : Point) : circleParameter A 0 = A := by
  apply Prod.ext <;> simp [circleParameter, scale, addPoint, rot90]

theorem circleParameter_unit (A : Point) (hA : sqNorm A = 1) (t : ℝ) :
    sqNorm (circleParameter A t) = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hnum :
      sqNorm (addPoint (scale (1 - t ^ 2) A) (scale (2 * t) (rot90 A))) =
      (1 + t ^ 2) ^ 2 * sqNorm A := by
    dsimp [sqNorm, addPoint, scale, rot90]
    ring
  rw [circleParameter, sqNorm_scale, hnum, hA, mul_one]
  field_simp [hden]

/-- This identity is the whole local transversality calculation.  At a
line-circle point, the comparison has sign t*g for sufficiently small t,
where g is the nonzero tangent coefficient proved in the next lemma. -/
theorem circleParameter_line_difference (u A : Point) (t : ℝ) :
    (1 + t ^ 2) * (dot u (circleParameter A t) - dot u A) =
      2 * t * (dot u (rot90 A) - t * dot u A) := by
  have hden : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [circleParameter, dot, scale, addPoint, rot90]
  field_simp [hden]
  ring

theorem strict_secant_tangent_coefficient_ne_zero
    (u A : Point) (h : ℝ) (hA : sqNorm A = 1)
    (hAL : dot u A = h) (hsec : h ^ 2 < sqNorm u) :
    dot u (rot90 A) ≠ 0 := by
  have hid : (dot u A) ^ 2 + (dot u (rot90 A)) ^ 2 =
      sqNorm u * sqNorm A := by
    dsimp [dot, rot90, sqNorm]
    ring
  intro hzero
  rw [hAL, hA, hzero] at hid
  nlinarith

end
end DiskCovering.N11.Lower.Classification.RadialCapCore
