module

public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!

Unoriented angles of the project's actual coordinate vectors. The Gram
identity is proved from the definition, including zero vectors, rather than
supplied as geometric data. Signed cross products select the corresponding
sine. Three- and four-ray cyclic angle sums follow from exact dot/cross
composition and the real trigonometric branches; no angle-sum premise occurs.
-/

namespace DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

def angle (u v : Point) : ℝ := Real.arccos (dot u v / (length u * length v))

theorem angle_mem_Icc (u v : Point) : angle u v ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem angle_symm (u v : Point) : angle u v = angle v u := by
  unfold angle
  rw [dot_comm, mul_comm (length u) (length v)]

theorem gram (u v : Point) : dot u v = length u * length v * Real.cos (angle u v) := by
  let L := length u * length v
  have hL0 : 0 ≤ L := mul_nonneg (length_nonneg _) (length_nonneg _)
  have hid : (cross u v) ^ 2 + (dot u v) ^ 2 = L ^ 2 := by
    dsimp [L]
    rw [mul_pow, length_sq, length_sq]
    exact Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq u v
  have hbound : -L ≤ dot u v ∧ dot u v ≤ L := by
    constructor <;> nlinarith [sq_nonneg (cross u v)]
  by_cases hL : L = 0
  · have hd : dot u v = 0 := by linarith [hbound.1, hbound.2]
    change dot u v = L * Real.cos (angle u v)
    rw [hL, hd, zero_mul]
  · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
    have hquot : -1 ≤ dot u v / L ∧ dot u v / L ≤ 1 := by
      constructor
      · exact (le_div_iff₀ hLpos).2 (by linarith [hbound.1])
      · exact (div_le_iff₀ hLpos).2 (by linarith [hbound.2])
    change dot u v = L * Real.cos (Real.arccos (dot u v / L))
    rw [Real.cos_arccos hquot.1 hquot.2]
    field_simp [hL]

theorem cross_eq_of_nonneg {u v : Point} (hcross : 0 ≤ cross u v) :
    cross u v = length u * length v * Real.sin (angle u v) := by
  let L := length u * length v
  have hL0 : 0 ≤ L := mul_nonneg (length_nonneg _) (length_nonneg _)
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi
    (angle_mem_Icc u v).1 (angle_mem_Icc u v).2
  have hid := Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq u v
  rw [gram u v, ← length_sq u, ← length_sq v] at hid
  have hcircle := congrArg (fun z : ℝ => L ^ 2 * z)
    (Real.sin_sq_add_cos_sq (angle u v))
  have hsq : (cross u v) ^ 2 = (L * Real.sin (angle u v)) ^ 2 := by
    dsimp [L] at hcircle ⊢
    nlinarith
  have hnonneg : 0 ≤ L * Real.sin (angle u v) := mul_nonneg hL0 hs0
  change cross u v = L * Real.sin (angle u v)
  nlinarith

theorem cross_eq_of_nonpos {u v : Point} (hcross : cross u v ≤ 0) :
    cross u v = -(length u * length v * Real.sin (angle u v)) := by
  have hreverse : cross v u = -cross u v := by unfold cross; ring
  have h := cross_eq_of_nonneg (u := v) (v := u) (by linarith : 0 ≤ cross v u)
  rw [hreverse, angle_symm v u] at h
  nlinarith

theorem lengths_pos_of_cross_pos {u v : Point} (hcross : 0 < cross u v) :
    0 < length u ∧ 0 < length v := by
  have hid := cross_eq_of_nonneg hcross.le
  have hu0 := length_nonneg u
  have hv0 := length_nonneg v
  constructor
  · by_contra! hu
    have heq : length u = 0 := le_antisymm hu hu0
    rw [heq, zero_mul, zero_mul] at hid
    linarith
  · by_contra! hv
    have heq : length v = 0 := le_antisymm hv hv0
    rw [heq, mul_zero, zero_mul] at hid
    linarith

theorem angle_pos_lt_pi_of_cross_pos {u v : Point} (hcross : 0 < cross u v) :
    0 < angle u v ∧ angle u v < Real.pi := by
  have ha := angle_mem_Icc u v
  have hc := cross_eq_of_nonneg hcross.le
  constructor
  · by_contra! hzero
    have heq : angle u v = 0 := le_antisymm hzero ha.1
    rw [heq, Real.sin_zero, mul_zero] at hc
    linarith
  · by_contra! hpi
    have heq : angle u v = Real.pi := le_antisymm ha.2 hpi
    rw [heq, Real.sin_pi, mul_zero] at hc
    linarith

theorem angle_pos_lt_pi_of_cross_ne {u v : Point} (hcross : cross u v ≠ 0) :
    0 < angle u v ∧ angle u v < Real.pi := by
  by_cases hp : 0 < cross u v
  · exact angle_pos_lt_pi_of_cross_pos hp
  · have hswap : cross v u = -cross u v := by unfold cross; ring
    have hn : cross u v < 0 := lt_of_le_of_ne (le_of_not_gt hp) hcross
    have hpositive : 0 < cross v u := by rw [hswap]; exact neg_pos.mpr hn
    simpa only [angle_symm v u] using angle_pos_lt_pi_of_cross_pos hpositive

/-- The angle subtended by a shared Voronoi edge is the same from its two
centers, directly from the two genuine endpoint equidistance identities. -/
theorem angle_eq_of_shared_equidistance {c d p q : Point}
    (hp : sqDist p c = sqDist p d) (hq : sqDist q c = sqDist q d) :
    angle (vsub p c) (vsub q c) = angle (vsub p d) (vsub q d) := by
  have hpc : length (vsub p c) = length (vsub p d) := congrArg Real.sqrt hp
  have hqc : length (vsub q c) = length (vsub q d) := congrArg Real.sqrt hq
  have hid (a : Point) : sqDist p a + sqDist q a -
      2 * dot (vsub p a) (vsub q a) = sqDist p q := by
    unfold sqDist dot vsub
    ring
  have hdot : dot (vsub p c) (vsub q c) = dot (vsub p d) (vsub q d) := by
    have hc := hid c
    have hd := hid d
    rw [hp, hq] at hc
    linarith
  unfold angle
  rw [hdot, hpc, hqc]

/-- A nontrivial genuine perpendicular-bisector edge cannot have its two
endpoint rays collinear with either center. This supplies nondegenerate
central angles without assuming an angular domain. -/
theorem cross_ne_of_shared_equidistance {c d p q : Point}
    (hcd : 0 < sqDist c d) (hpq : p ≠ q)
    (hp : sqDist p c = sqDist p d) (hq : sqDist q c = sqDist q d) :
    cross (vsub p c) (vsub q c) ≠ 0 := by
  intro hcross
  have hx : sqDist c d * (q.1 - p.1) = 0 := by
    have hid : sqDist c d * (q.1 - p.1) +
        2 * (d.2 - c.2) * cross (vsub p c) (vsub q c) =
        (sqDist q c - sqDist q d) * (p.1 - c.1) -
        (sqDist p c - sqDist p d) * (q.1 - c.1) := by
      unfold sqDist cross vsub
      ring
    rw [hp, hq, hcross] at hid
    nlinarith [hid]
  have hy : sqDist c d * (q.2 - p.2) = 0 := by
    have hid : sqDist c d * (q.2 - p.2) -
        2 * (d.1 - c.1) * cross (vsub p c) (vsub q c) =
        (sqDist q c - sqDist q d) * (p.2 - c.2) -
        (sqDist p c - sqDist p d) * (q.2 - c.2) := by
      unfold sqDist cross vsub
      ring
    rw [hp, hq, hcross] at hid
    nlinarith [hid]
  have hx0 := (mul_eq_zero.mp hx).resolve_left (ne_of_gt hcd)
  have hy0 := (mul_eq_zero.mp hy).resolve_left (ne_of_gt hcd)
  apply hpq
  apply Prod.ext <;> linarith

private theorem cross_dot_comp (u v w : Point) :
    cross u v * dot v w + dot u v * cross v w = sqNorm v * cross u w := by
  unfold cross dot sqNorm
  ring

private theorem dot_cross_comp (u v w : Point) :
    dot u v * dot v w - cross u v * cross v w = sqNorm v * dot u w := by
  unfold cross dot sqNorm
  ring

theorem sin_sum_scaled {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) :
    length u * length w * Real.sin (angle u v + angle v w) = cross u w := by
  have hv : length v ≠ 0 := ne_of_gt (lengths_pos_of_cross_pos huv).2
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  calc
    _ = cross u v * dot v w + dot u v * cross v w := by
      rw [cross_eq_of_nonneg huv.le, cross_eq_of_nonneg hvw.le,
        gram u v, gram v w, Real.sin_add]
      ring
    _ = sqNorm v * cross u w := cross_dot_comp u v w
    _ = _ := by rw [length_sq]

theorem cos_sum_scaled {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) :
    length u * length w * Real.cos (angle u v + angle v w) = dot u w := by
  have hv : length v ≠ 0 := ne_of_gt (lengths_pos_of_cross_pos huv).2
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  calc
    _ = dot u v * dot v w - cross u v * cross v w := by
      rw [cross_eq_of_nonneg huv.le, cross_eq_of_nonneg hvw.le,
        gram u v, gram v w, Real.cos_add]
      ring
    _ = sqNorm v * dot u w := dot_cross_comp u v w
    _ = _ := by rw [length_sq]

theorem cos_sum_eq {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) :
    Real.cos (angle u v + angle v w) = Real.cos (angle u w) := by
  have hu := (lengths_pos_of_cross_pos huv).1
  have hw := (lengths_pos_of_cross_pos hvw).2
  apply mul_left_cancel₀ (ne_of_gt (mul_pos hu hw))
  exact (cos_sum_scaled huv hvw).trans (gram u w)

private theorem sin_nonpos_of_pi_le_of_le_two_pi {x : ℝ}
    (hx0 : Real.pi ≤ x) (hx2 : x ≤ 2 * Real.pi) : Real.sin x ≤ 0 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ x - Real.pi by linarith) (show x - Real.pi ≤ Real.pi by linarith)
  have hid : Real.sin x = -Real.sin (x - Real.pi) := by
    rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]
    ring
  rw [hid]
  linarith

/-- Subdivision of one positive cone by an actual intermediate ray. -/
theorem angle_add_of_cross_pos {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) (huw : 0 < cross u w) :
    angle u v + angle v w = angle u w := by
  have huvA := angle_pos_lt_pi_of_cross_pos huv
  have hvwA := angle_pos_lt_pi_of_cross_pos hvw
  have hsum0 : 0 ≤ angle u v + angle v w := by linarith
  have hsum2 : angle u v + angle v w < 2 * Real.pi := by linarith
  have hscaled := sin_sum_scaled huv hvw
  have hsumPi : angle u v + angle v w ≤ Real.pi := by
    by_contra! hbad
    have hs := sin_nonpos_of_pi_le_of_le_two_pi hbad.le hsum2.le
    have hprod := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (length_nonneg u) (length_nonneg w)) hs
    rw [hscaled] at hprod
    linarith
  have h := congrArg Real.arccos (cos_sum_eq huv hvw)
  rw [Real.arccos_cos hsum0 hsumPi,
    Real.arccos_cos (angle_mem_Icc u w).1 (angle_mem_Icc u w).2] at h
  exact h

/-- Two positive consecutive sectors with collinear outside rays form
exactly a half-turn. The zero/whole-turn alternatives are excluded by their
strictly positive angles, so no same-ray or integer-period oracle is used. -/
theorem angle_add_eq_pi_of_cross_zero {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) (huw : cross u w = 0) :
    angle u v + angle v w = Real.pi := by
  have ha := angle_pos_lt_pi_of_cross_pos huv
  have hb := angle_pos_lt_pi_of_cross_pos hvw
  have hscaled := sin_sum_scaled huv hvw
  have hlen : length u * length w ≠ 0 := ne_of_gt
    (mul_pos (lengths_pos_of_cross_pos huv).1 (lengths_pos_of_cross_pos hvw).2)
  have hs : Real.sin (angle u v + angle v w) = 0 := by
    rw [huw] at hscaled
    exact (mul_eq_zero.mp hscaled).resolve_left hlen
  have hzsin : Real.sin (angle u v + angle v w - Real.pi) = 0 := by
    rw [Real.sin_sub, hs, Real.cos_pi, Real.sin_pi]
    ring
  have hz := (Real.sin_eq_zero_iff_of_lt_of_lt
    (show -Real.pi < angle u v + angle v w - Real.pi by linarith)
    (show angle u v + angle v w - Real.pi < Real.pi by linarith)).mp hzsin
  linarith

/-- Three actual rays with all three cyclic cross products positive wrap
once around the origin. -/
theorem three_angles_eq_two_pi {u v w : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) (hwu : 0 < cross w u) :
    angle u v + angle v w + angle w u = 2 * Real.pi := by
  have ha := angle_pos_lt_pi_of_cross_pos huv
  have hb := angle_pos_lt_pi_of_cross_pos hvw
  have hc := angle_pos_lt_pi_of_cross_pos hwu
  have hcross : cross u w = -cross w u := by unfold cross; ring
  have hs := sin_sum_scaled huv hvw
  have hsumPi : Real.pi < angle u v + angle v w := by
    by_contra! hbad
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith :
      0 ≤ angle u v + angle v w) hbad
    have hprod := mul_nonneg (mul_nonneg (length_nonneg u) (length_nonneg w)) hsin
    rw [hs, hcross] at hprod
    linarith
  have hsum2 : angle u v + angle v w < 2 * Real.pi := by linarith
  have hreflect : Real.cos (2 * Real.pi - (angle u v + angle v w)) =
      Real.cos (angle w u) := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    simpa only [one_mul, zero_mul, add_zero, angle_symm u w] using cos_sum_eq huv hvw
  have h := congrArg Real.arccos hreflect
  rw [Real.arccos_cos (by linarith) (by linarith),
    Real.arccos_cos hc.1.le hc.2.le] at h
  linarith

/-- Four actual rays with positive cyclic cross products also wrap once.
This is the local angle budget for an interior point of a genuine convex
quadrilateral. It does not assume the budget itself. -/
theorem four_angles_eq_two_pi {u v w z : Point}
    (huv : 0 < cross u v) (hvw : 0 < cross v w)
    (hwz : 0 < cross w z) (hzu : 0 < cross z u) :
    angle u v + angle v w + angle w z + angle z u = 2 * Real.pi := by
  rcases lt_trichotomy (cross u w) 0 with hnegative | hzero | hpositive
  · have hwu : 0 < cross w u := by
      have hcross : cross w u = -cross u w := by unfold cross; ring
      rw [hcross]
      linarith
    have hhalf := angle_add_of_cross_pos hwz hzu hwu
    have hfull := three_angles_eq_two_pi huv hvw hwu
    linarith
  · have hwu : cross w u = 0 := by
      have hcross : cross w u = -cross u w := by unfold cross; ring
      rw [hcross, hzero, neg_zero]
    have hfirst := angle_add_eq_pi_of_cross_zero huv hvw hzero
    have hsecond := angle_add_eq_pi_of_cross_zero hwz hzu hwu
    linarith
  · have hhalf := angle_add_of_cross_pos huv hvw hpositive
    have hfull := three_angles_eq_two_pi hpositive hwz hzu
    linarith

theorem four_angles_eq_two_pi_of_cross_neg {u v w z : Point}
    (huv : cross u v < 0) (hvw : cross v w < 0)
    (hwz : cross w z < 0) (hzu : cross z u < 0) :
    angle u v + angle v w + angle w z + angle z u = 2 * Real.pi := by
  have hreverse (a b : Point) : cross b a = -cross a b := by unfold cross; ring
  have h := four_angles_eq_two_pi (u := z) (v := w) (w := v) (z := u)
    (by rw [hreverse w z]; linarith)
    (by rw [hreverse v w]; linarith)
    (by rw [hreverse u v]; linarith)
    (by rw [hreverse z u]; linarith)
  rw [angle_symm z w, angle_symm w v, angle_symm v u, angle_symm u z] at h
  linarith

end
end DiskCovering.Geometry.Basic.VectorAngle
