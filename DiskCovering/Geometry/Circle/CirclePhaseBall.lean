module

public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! Uniform circle-arc to Euclidean-ball transport.  The proof uses one
rationally checked midpoint per arc and a global chord bound.  It does not
assume that the reference point is on the circle or that distinct phases
are correlated. -/

namespace DiskCovering.Geometry.Circle.CirclePhaseBall
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)

open scoped BigOperators

noncomputable def point (u : ℝ) : Point :=
  (Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u))

theorem chord_sq (u v : ℝ) :
    sqDist (point u) (point v) =
      4 * Real.sin (Real.pi * (u-v)) ^ 2 := by
  let d := Real.pi * (u-v)
  have ht : 2 * Real.pi * u - 2 * Real.pi * v = d+d := by dsimp [d]; ring
  have hc := Real.cos_sub (2 * Real.pi * u) (2 * Real.pi * v)
  have hd := Real.cos_add d d
  rw [ht] at hc
  have hu := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have hv := Real.sin_sq_add_cos_sq (2 * Real.pi * v)
  have hδ := Real.sin_sq_add_cos_sq d
  dsimp [sqDist, point]
  change _ = 4 * Real.sin d ^ 2
  nlinarith

theorem chord_length_le (u v : ℝ) :
    length (vsub (point u) (point v)) ≤ 2 * Real.pi * |u-v| := by
  have hs : |Real.sin (Real.pi * (u-v))| ≤ |Real.pi * (u-v)| :=
    Real.abs_sin_le_abs
  have hsq : Real.sin (Real.pi * (u-v)) ^ 2 ≤
      (Real.pi * (u-v)) ^ 2 := by
    simpa only [← pow_two, sq_abs] using
      mul_self_le_mul_self (abs_nonneg (Real.sin (Real.pi * (u-v)))) hs
  apply length_le_of_sq_le
  · positivity
  · change sqDist (point u) (point v) ≤ _
    rw [chord_sq]
    have he : (2 * Real.pi * |u-v|)^2 =
        4 * (Real.pi * (u-v))^2 := by
      simp only [mul_pow, sq_abs]
      ring
    rw [he]
    linarith

theorem chord_length_le_rational (u v d : ℝ)
    (hd : |u-v| ≤ d) :
    length (vsub (point u) (point v)) ≤ (44/7 : ℝ) * d := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hπ : 2 * Real.pi ≤ (44/7 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  calc
    _ ≤ 2 * Real.pi * |u-v| := chord_length_le u v
    _ ≤ 2 * Real.pi * d :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (44/7 : ℝ) * d := mul_le_mul_of_nonneg_right hπ hd0

/-- All fields are exact rational data.  `sourceError` encloses each
coordinate of the reference point around the supplied actual source root. -/
structure Certificate where
  lo : ℚ
  hi : ℚ
  sourceX : ℚ
  sourceY : ℚ
  sourceError : ℚ
  cosLo : ℚ
  cosHi : ℚ
  sinLo : ℚ
  sinHi : ℚ
  xError : ℚ
  yError : ℚ
  midpointError : ℚ
  deriving Inhabited

def midpoint (c : Certificate) : ℚ := (c.lo+c.hi)/2
def halfwidth (c : Certificate) : ℚ := (c.hi-c.lo)/2
def distanceBound (c : Certificate) : ℚ :=
  (44/7 : ℚ) * halfwidth c + c.midpointError

def scalarCheck (c : Certificate) : Prop :=
  0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 1 ∧
  0 ≤ c.sourceError ∧ 0 ≤ c.xError ∧ 0 ≤ c.yError ∧
  0 ≤ c.midpointError ∧
  -c.xError ≤ c.cosLo-c.sourceX-c.sourceError ∧
  c.cosHi-c.sourceX+c.sourceError ≤ c.xError ∧
  -c.yError ≤ c.sinLo-c.sourceY-c.sourceError ∧
  c.sinHi-c.sourceY+c.sourceError ≤ c.yError ∧
  c.xError^2+c.yError^2 ≤ c.midpointError^2

instance (c : Certificate) : Decidable (scalarCheck c) :=
  by unfold scalarCheck; infer_instance

def check (c : Certificate) : Bool :=
  Exact.Interval.RationalTrig.checkCosTurn (midpoint c) c.cosLo c.cosHi &&
  Exact.Interval.RationalTrig.checkSinTurn (midpoint c) c.sinLo c.sinHi &&
  decide (scalarCheck c)

noncomputable def SourceContains (c : Certificate) (p : Point) : Prop :=
  |p.1-(c.sourceX : ℝ)| ≤ (c.sourceError : ℝ) ∧
  |p.2-(c.sourceY : ℝ)| ≤ (c.sourceError : ℝ)

theorem check_midpoint_sound (c : Certificate) (hc : check c = true)
    (p : Point) (hp : SourceContains c p) :
    length (vsub (point (midpoint c)) p) ≤ (c.midpointError : ℝ) := by
  have h := hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hcos, hsin⟩, hscalar⟩
  have hcR := Exact.Interval.RationalTrig.cosTurnBounds_sound (midpoint c) c.cosLo c.cosHi hcos
  have hsR := Exact.Interval.RationalTrig.sinTurnBounds_sound (midpoint c) c.sinLo c.sinHi hsin
  rcases hscalar with ⟨_, _, _, _, hx0, hy0, hm0, hxl, hxh, hyl, hyh, hsq⟩
  rcases hp with ⟨hpx, hpy⟩
  have hpx' := abs_le.mp hpx
  have hpy' := abs_le.mp hpy
  have hx0R : (0 : ℝ) ≤ c.xError := by exact_mod_cast hx0
  have hy0R : (0 : ℝ) ≤ c.yError := by exact_mod_cast hy0
  have hm0R : (0 : ℝ) ≤ c.midpointError := by exact_mod_cast hm0
  have hxlR : -(c.xError : ℝ) ≤ (c.cosLo : ℝ)-c.sourceX-c.sourceError := by
    exact_mod_cast hxl
  have hxhR : (c.cosHi : ℝ)-c.sourceX+c.sourceError ≤ (c.xError : ℝ) := by
    exact_mod_cast hxh
  have hylR : -(c.yError : ℝ) ≤ (c.sinLo : ℝ)-c.sourceY-c.sourceError := by
    exact_mod_cast hyl
  have hyhR : (c.sinHi : ℝ)-c.sourceY+c.sourceError ≤ (c.yError : ℝ) := by
    exact_mod_cast hyh
  have hsqR : (c.xError : ℝ)^2+(c.yError : ℝ)^2 ≤ (c.midpointError : ℝ)^2 := by
    exact_mod_cast hsq
  have hx : |Real.cos (2 * Real.pi * (midpoint c : ℝ))-p.1| ≤
      (c.xError : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [hcR.1, hcR.2, hpx'.1, hpx'.2]
  have hy : |Real.sin (2 * Real.pi * (midpoint c : ℝ))-p.2| ≤
      (c.yError : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [hsR.1, hsR.2, hpy'.1, hpy'.2]
  apply length_le_of_sq_le hm0R
  dsimp [sqNorm, vsub, point]
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hxsq := mul_nonneg
    (sub_nonneg.mpr hx'.2)
    (show 0 ≤ (c.xError : ℝ) +
      (Real.cos (2 * Real.pi * (midpoint c : ℝ))-p.1) by linarith [hx'.1])
  have hysq := mul_nonneg
    (sub_nonneg.mpr hy'.2)
    (show 0 ≤ (c.yError : ℝ) +
      (Real.sin (2 * Real.pi * (midpoint c : ℝ))-p.2) by linarith [hy'.1])
  nlinarith

/-- A single finite midpoint check controls every real phase in the closed
interval, including its endpoints. -/
theorem check_sound (c : Certificate) (hc : check c = true)
    (u : ℝ) (hu : (c.lo : ℝ) ≤ u ∧ u ≤ (c.hi : ℝ))
    (p : Point) (hp : SourceContains c p) :
    sqDist (point u) p ≤ (distanceBound c : ℝ)^2 := by
  have hmid := check_midpoint_sound c hc p hp
  have hd : |u-(midpoint c : ℝ)| ≤ (halfwidth c : ℝ) := by
    rw [abs_le]
    dsimp [midpoint, halfwidth]
    push_cast
    constructor <;> linarith [hu.1, hu.2]
  have hchord := chord_length_le_rational u (midpoint c) (halfwidth c) hd
  have ht := length_vsub_triangle (point u) (point (midpoint c)) p
  have hdist : length (vsub (point u) p) ≤ (distanceBound c : ℝ) := by
    dsimp [distanceBound]
    push_cast
    linarith
  have hl0 := length_nonneg (vsub (point u) p)
  have hs := length_sq (vsub (point u) p)
  change length (vsub (point u) p)^2 = sqDist (point u) p at hs
  have hbound0 : 0 ≤ (distanceBound c : ℝ) := hl0.trans hdist
  have hprod := mul_nonneg (sub_nonneg.mpr hdist) (add_nonneg hbound0 hl0)
  nlinarith

/-- No relation between the phases is used.  The conclusion holds on the
whole Cartesian product of the certified intervals. -/
theorem sum_sqDist_le {n : ℕ} (c : Fin n → Certificate)
    (hc : ∀ i, check (c i) = true)
    (u : Fin n → ℝ) (p : Fin n → Point)
    (hu : ∀ i, ((c i).lo : ℝ) ≤ u i ∧ u i ≤ ((c i).hi : ℝ))
    (hp : ∀ i, SourceContains (c i) (p i)) :
    (∑ i, sqDist (point (u i)) (p i)) ≤
      ((∑ i, distanceBound (c i)^2 : ℚ) : ℝ) := by
  push_cast
  exact Finset.sum_le_sum (fun i _ => check_sound (c i) (hc i) (u i) (hu i) (p i) (hp i))

end DiskCovering.Geometry.Circle.CirclePhaseBall
