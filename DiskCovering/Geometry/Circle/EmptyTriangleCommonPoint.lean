module

public import DiskCovering.Geometry.Circle.CircleTriangleSine
public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

/-!
Three neighbours surrounding a site have a common radius-r disk centre when
each of their three edges has an empty radius-at-most-r circle avoiding the
site.  This is the local geometric input for excluding an irredundant inner
vertex of degree three.  No triangle-separation or Jordan-curve premise is
used here.

The empty-circle step is the exact Gram identity

  4 s (u × v)^2 = |u-v|^2 (|u|^2 |v|^2 - 2 D (u·v) + D^2),

where s is the edge-circle squared radius and D is the nonnegative power of
the surrounded site.  The proof then uses the three actual ray angles and
the ordinary sine law.  Obtuse triangles are treated by an edge midpoint.
-/

namespace DiskCovering.Geometry.Circle.EmptyTriangleCommonPoint
open DiskCovering.Geometry.Basic (blend cross dot length length_nonneg length_sq midpoint_distance_le sqNorm sqNorm_nonneg vsmul vsub)
noncomputable section
open Basic.VectorAngle

/-- The point p is outside the open disk witnessing the actual edge ab. -/
def EmptyEdge (a b p : Point) (r : ℝ) : Prop :=
  ∃ q : Point, sqDist q a = sqDist q b ∧
    sqDist q a ≤ r ^ 2 ∧ sqDist q a ≤ sqDist q p

theorem EmptyEdge.symm {a b p : Point} {r : ℝ} (h : EmptyEdge a b p r) :
    EmptyEdge b a p r := by
  obtain ⟨q, heq, hr, hp⟩ := h
  exact ⟨q, heq.symm, heq ▸ hr, heq ▸ hp⟩

private theorem sqDist_symm' (a b : Point) : sqDist a b = sqDist b a := by
  unfold sqDist
  ring

theorem angle_neg_left (u v : Point) :
    angle (vsmul (-1) u) v = Real.pi - angle u v := by
  have hl : length (vsmul (-1) u) = length u := by
    unfold length
    congr 1
    unfold sqNorm vsmul
    ring
  have hd : dot (vsmul (-1) u) v = -dot u v := by
    unfold dot vsmul
    ring
  unfold angle
  rw [hl, hd, neg_div, Real.arccos_neg]

theorem angle_reverse_left (a b c : Point) :
    angle (vsub a b) (vsub c b) =
      Real.pi - angle (vsub b a) (vsub c b) := by
  have h : vsub a b = vsmul (-1) (vsub b a) := by
    ext <;> simp [vsub, vsmul]
  rw [h, angle_neg_left]

theorem triangle_cross_sum (a b c p : Point) :
    cross (vsub b a) (vsub c a) =
      cross (vsub a p) (vsub b p) + cross (vsub b p) (vsub c p) +
        cross (vsub c p) (vsub a p) := by
  unfold cross vsub
  ring

theorem triangle_cross_rotate (a b c : Point) :
    cross (vsub c b) (vsub a b) = cross (vsub b a) (vsub c a) := by
  unfold cross vsub
  ring

/-- The usual triangle angle sum, proved in the coordinate angle convention. -/
theorem triangle_angles_sum {a b c : Point}
    (h : 0 < cross (vsub b a) (vsub c a)) :
    angle (vsub b a) (vsub c a) + angle (vsub c b) (vsub a b) +
      angle (vsub a c) (vsub b c) = Real.pi := by
  have hab : 0 < cross (vsub b a) (vsub c b) := by
    have heq : cross (vsub b a) (vsub c b) = cross (vsub b a) (vsub c a) := by
      unfold cross vsub; ring
    rwa [heq]
  have hbc : 0 < cross (vsub c b) (vsub a c) := by
    have heq : cross (vsub c b) (vsub a c) = cross (vsub b a) (vsub c a) := by
      unfold cross vsub; ring
    rwa [heq]
  have hca : 0 < cross (vsub a c) (vsub b a) := by
    have heq : cross (vsub a c) (vsub b a) = cross (vsub b a) (vsub c a) := by
      unfold cross vsub; ring
    rwa [heq]
  have ht := three_angles_eq_two_pi hab hbc hca
  have ha : angle (vsub b a) (vsub c a) =
      Real.pi - angle (vsub a c) (vsub b a) := by
    rw [angle_symm]
    exact angle_reverse_left c a b
  have hb : angle (vsub c b) (vsub a b) =
      Real.pi - angle (vsub b a) (vsub c b) := by
    rw [angle_symm]
    exact angle_reverse_left a b c
  have hc : angle (vsub a c) (vsub b c) =
      Real.pi - angle (vsub c b) (vsub a c) := by
    rw [angle_symm]
    exact angle_reverse_left b c a
  linarith

/-- The empty-circle radius controls a chord when p sees the chord obtusely. -/
theorem empty_edge_chord_le {a b p : Point} {r : ℝ}
    (hr : 0 ≤ r) (he : EmptyEdge a b p r)
    (hcross : 0 < cross (vsub a p) (vsub b p))
    (hdot : dot (vsub a p) (vsub b p) ≤ 0) :
    length (vsub a b) ≤ 2 * r * Real.sin (angle (vsub a p) (vsub b p)) := by
  obtain ⟨q, heq, hs, hempty⟩ := he
  let u := vsub a p
  let v := vsub b p
  let w := vsub q p
  let s := sqDist q a
  let D := sqDist q p - s
  have hD : 0 ≤ D := sub_nonneg.mpr hempty
  have hw : sqNorm w = s + D := by
    dsimp [w, s, D, sqNorm, vsub, sqDist]
    ring
  have hu : dot w u = (sqNorm u + D) / 2 := by
    have hid : 2 * dot w u = sqNorm u + sqDist q p - sqDist q a := by
      dsimp [w, u, dot, vsub, sqNorm, sqDist]
      ring
    dsimp [D, s]
    linarith
  have hv : dot w v = (sqNorm v + D) / 2 := by
    have hid : 2 * dot w v = sqNorm v + sqDist q p - sqDist q b := by
      dsimp [w, v, dot, vsub, sqNorm, sqDist]
      ring
    rw [← heq] at hid
    dsimp [D, s]
    linarith
  have hL : sqDist a b = sqNorm u + sqNorm v - 2 * dot u v := by
    dsimp [u, v, sqDist, sqNorm, dot, vsub]
    ring
  have hgram := DiskCovering.Geometry.Circle.CircleTriangleSine.adjugate_gram_identity w u v
  rw [hw, hu, hv] at hgram
  have hP := Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq u v
  have hscaled : 4 * (s + D) * (cross u v)^2 =
      sqNorm v * (sqNorm u + D)^2 + sqNorm u * (sqNorm v + D)^2 -
        2 * dot u v * (sqNorm u + D) * (sqNorm v + D) := by
    nlinarith only [hgram]
  have hid : 4 * s * (cross u v)^2 =
      sqDist a b * (sqNorm u * sqNorm v - 2 * D * dot u v + D^2) := by
    calc
      _ = 4 * (s + D) * (cross u v)^2 - 4 * D * (cross u v)^2 := by ring
      _ = _ := by
        rw [hscaled, hL]
        have hc : (cross u v)^2 = sqNorm u * sqNorm v - (dot u v)^2 := by
          linarith only [hP]
        rw [hc]
        ring
  have hc : 0 ≤ -2 * D * dot u v + D^2 := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos hD hdot
    nlinarith only [hmul, sq_nonneg D]
  have hLc := mul_nonneg (sqNorm_nonneg (vsub a b)) hc
  have hb : sqNorm u * sqNorm v * sqDist a b ≤ 4 * r^2 * (cross u v)^2 := by
    have hsr := mul_le_mul_of_nonneg_right hs (sq_nonneg (cross u v))
    dsimp [s] at hid
    change 0 ≤ sqDist a b * (-2 * D * dot u v + D^2) at hLc
    nlinarith only [hid, hLc, hsr]
  have hlen := lengths_pos_of_cross_pos hcross
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (angle_mem_Icc u v).1 (angle_mem_Icc u v).2
  have hxy : 0 < (length u * length v)^2 := by
    exact sq_pos_of_pos (mul_pos hlen.1 hlen.2)
  have hcross_eq := cross_eq_of_nonneg hcross.le
  change cross u v = length u * length v * Real.sin (angle u v) at hcross_eq
  change sqNorm u * sqNorm v * sqNorm (vsub a b) ≤ 4 * r^2 * (cross u v)^2 at hb
  rw [← length_sq u, ← length_sq v, ← length_sq (vsub a b), hcross_eq] at hb
  have hfactor : (length u * length v)^2 *
      ((length (vsub a b))^2 - (2 * r * Real.sin (angle u v))^2) ≤ 0 := by
    nlinarith only [hb]
  have hsq : (length (vsub a b))^2 ≤ (2 * r * Real.sin (angle u v))^2 := by
    by_contra! hbad
    have hpos := mul_pos hxy (sub_pos.mpr hbad)
    linarith
  have hrhs : 0 ≤ 2 * r * Real.sin (angle u v) := by positivity
  change length (vsub a b) ≤ 2 * r * Real.sin (angle u v)
  nlinarith [length_nonneg (vsub a b)]

/-- An explicit circumcentre: no existence or radius is supplied as an oracle. -/
theorem exists_circumcircle {a b c : Point}
    (h : cross (vsub b a) (vsub c a) ≠ 0) :
    ∃ o : Point, ∃ R : ℝ, 0 ≤ R ∧ sqDist a o = R^2 ∧
      sqDist b o = R^2 ∧ sqDist c o = R^2 := by
  let u := vsub b a
  let v := vsub c a
  let D := cross u v
  let o : Point :=
    (a.1 + (sqNorm u * v.2 - sqNorm v * u.2) / (2 * D),
     a.2 + (u.1 * sqNorm v - v.1 * sqNorm u) / (2 * D))
  have hD : D ≠ 0 := h
  have hab : sqDist a o = sqDist b o := by
    dsimp [o, sqDist, D, u, v, vsub, sqNorm, cross] at *
    field_simp [hD]; ring
  have hac : sqDist a o = sqDist c o := by
    dsimp [o, sqDist, D, u, v, vsub, sqNorm, cross] at *
    field_simp [hD]; ring
  refine ⟨o, Real.sqrt (sqDist a o), Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · exact (Real.sq_sqrt (sqNorm_nonneg (vsub a o))).symm
  · rw [← hab]
    exact (Real.sq_sqrt (sqNorm_nonneg (vsub a o))).symm
  · rw [← hac]
    exact (Real.sq_sqrt (sqNorm_nonneg (vsub a o))).symm

private theorem common_point_of_obtuse {a b c p : Point} {r : ℝ}
    (he : EmptyEdge b c p r) (hdot : dot (vsub b a) (vsub c a) ≤ 0) :
    ∃ q, sqDist q a ≤ r^2 ∧ sqDist q b ≤ r^2 ∧ sqDist q c ≤ r^2 := by
  obtain ⟨q, heq, hb, _⟩ := he
  have hbc := midpoint_distance_le hb (heq ▸ hb)
  have hid : sqDist (blend (1/2) b c) a =
      sqDist (blend (1/2) b c) b + dot (vsub b a) (vsub c a) := by
    unfold sqDist blend dot vsub
    ring
  exact ⟨blend (1/2) b c, by linarith [hbc.1], hbc.1, hbc.2⟩

private theorem circumradius_le {a b c p o : Point} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (ha : sqDist a o = R^2) (hb : sqDist b o = R^2) (hc : sqDist c o = R^2)
    (he : EmptyEdge a b p r)
    (hp : 0 < cross (vsub a p) (vsub b p))
    (hcross : 0 < cross (vsub a c) (vsub b c))
    (hacute : 0 < dot (vsub a c) (vsub b c))
    (hview : Real.pi - angle (vsub a c) (vsub b c) ≤
      angle (vsub a p) (vsub b p)) : R ≤ r := by
  let θ := angle (vsub a p) (vsub b p)
  let γ := angle (vsub a c) (vsub b c)
  have hcLen := lengths_pos_of_cross_pos hcross
  have hpLen := lengths_pos_of_cross_pos hp
  have hγ : γ < Real.pi / 2 := by
    apply Real.arccos_lt_pi_div_two.mpr
    exact div_pos hacute (mul_pos hcLen.1 hcLen.2)
  have hθ : Real.pi / 2 ≤ θ := by change Real.pi - γ ≤ θ at hview; linarith
  have hd : dot (vsub a p) (vsub b p) ≤ 0 := by
    have hquot : dot (vsub a p) (vsub b p) /
        (length (vsub a p) * length (vsub b p)) ≤ 0 := by
      by_contra! hpositive
      exact (not_lt_of_ge hθ) (Real.arccos_lt_pi_div_two.mpr hpositive)
    have hmul := (div_le_iff₀ (mul_pos hpLen.1 hpLen.2)).mp hquot
    simpa only [zero_mul] using hmul
  have hchord := empty_edge_chord_le hr he hp hd
  have hsin : Real.sin θ ≤ Real.sin γ := by
    have hpi := (angle_mem_Icc (vsub a p) (vsub b p)).2
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ Real.pi - θ by dsimp [θ]; linarith [Real.pi_pos])
      hγ.le (show Real.pi - θ ≤ γ by dsimp [θ, γ] at *; linarith)
    simpa only [Real.sin_pi_sub] using h
  have hlaw := DiskCovering.Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR hc ha hb
    hcLen.1 hcLen.2 (angle_mem_Icc _ _) (cross_eq_of_nonneg hcross.le)
  have hγpos := angle_pos_lt_pi_of_cross_pos hcross
  have hspos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγpos.1 hγpos.2
  have hle : 2 * R * Real.sin γ ≤ 2 * r * Real.sin γ := by
    calc
      _ = length (vsub a b) := hlaw.symm
      _ ≤ 2 * r * Real.sin θ := hchord
      _ ≤ _ := mul_le_mul_of_nonneg_left hsin (by positivity)
  exact (mul_le_mul_iff_of_pos_right hspos).mp
    (by nlinarith only [hle] : R * Real.sin γ ≤ r * Real.sin γ)

/-- The three actual cyclic rays and three actual empty edge circles suffice. -/
theorem common_point {a b c p : Point} {r : ℝ} (hr : 0 ≤ r)
    (hab : 0 < cross (vsub a p) (vsub b p))
    (hbc : 0 < cross (vsub b p) (vsub c p))
    (hca : 0 < cross (vsub c p) (vsub a p))
    (eab : EmptyEdge a b p r) (ebc : EmptyEdge b c p r) (eca : EmptyEdge c a p r) :
    ∃ q : Point, sqDist q a ≤ r^2 ∧ sqDist q b ≤ r^2 ∧ sqDist q c ≤ r^2 := by
  by_cases ha : dot (vsub b a) (vsub c a) ≤ 0
  · exact common_point_of_obtuse ebc ha
  by_cases hb : dot (vsub c b) (vsub a b) ≤ 0
  · obtain ⟨q, hq⟩ := common_point_of_obtuse eca hb
    exact ⟨q, hq.2.2, hq.1, hq.2.1⟩
  by_cases hc : dot (vsub a c) (vsub b c) ≤ 0
  · obtain ⟨q, hq⟩ := common_point_of_obtuse eab hc
    exact ⟨q, hq.2.1, hq.2.2, hq.1⟩
  have hABC : 0 < cross (vsub b a) (vsub c a) := by
    rw [triangle_cross_sum a b c p]
    linarith
  have hBCA : 0 < cross (vsub c b) (vsub a b) := by
    rw [triangle_cross_rotate a b c]
    exact hABC
  have hCAB : 0 < cross (vsub a c) (vsub b c) := by
    rw [triangle_cross_rotate b c a]
    exact hBCA
  obtain ⟨o, R, hR, hAo, hBo, hCo⟩ := exists_circumcircle (ne_of_gt hABC)
  have hturn := three_angles_eq_two_pi hab hbc hca
  have htri := triangle_angles_sum hABC
  have hview :
      Real.pi - angle (vsub a c) (vsub b c) ≤ angle (vsub a p) (vsub b p) ∨
      Real.pi - angle (vsub b a) (vsub c a) ≤ angle (vsub b p) (vsub c p) ∨
      Real.pi - angle (vsub c b) (vsub a b) ≤ angle (vsub c p) (vsub a p) := by
    by_contra! h
    linarith [h.1, h.2.1, h.2.2]
  have hRr : R ≤ r := by
    rcases hview with h | h | h
    · exact circumradius_le hr hR hAo hBo hCo eab hab hCAB (lt_of_not_ge hc) h
    · exact circumradius_le hr hR hBo hCo hAo ebc hbc hABC (lt_of_not_ge ha) h
    · exact circumradius_le hr hR hCo hAo hBo eca hca hBCA (lt_of_not_ge hb) h
  refine ⟨o, ?_, ?_, ?_⟩
  · rw [sqDist_symm', hAo]
    nlinarith
  · rw [sqDist_symm', hBo]
    nlinarith
  · rw [sqDist_symm', hCo]
    nlinarith


end
end DiskCovering.Geometry.Circle.EmptyTriangleCommonPoint
