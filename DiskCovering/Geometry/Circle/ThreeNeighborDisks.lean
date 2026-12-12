module

public import DiskCovering.Geometry.Circle.CircleTriangleSine
public import DiskCovering.Geometry.Basic.GeneralPosition
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover

@[expose] public section

/-!
The radius lemma for a genuine three-neighbor interior Voronoi cell.
Three positive cyclic determinants express strict enclosure of v by a,b,c.
Each small triangle has an actual equidistant point whose squared radius is
at most r^2.  The conclusion constructs a common point of the a,b,c disks;
that common point is not an input.

For a nonacute outer triangle the point is the opposite-edge midpoint.  In
the acute case it is the explicit circumcenter.  The latter proof combines
the actual circle sine laws with the proved three-ray angle sum.
-/

namespace DiskCovering.Geometry.Circle.ThreeNeighborDisks
open DiskCovering.Geometry.Basic (PerturbationCurve blend circumcenter cross dot length length_le_of_sq_le length_nonneg length_sq sqNorm vsmul vsub)
open Basic.VectorAngle
noncomputable section

/-- An actual circle witness for the three supplied physical points. -/
def CircleBound (v a b : Point) (r : ℝ) : Prop :=
  ∃ q : Point, sqDist q v = sqDist q a ∧ sqDist q v = sqDist q b ∧
    sqDist q v ≤ r^2

private theorem dist_symm (a b : Point) : sqDist a b = sqDist b a := by
  dsimp [sqDist]
  ring

private theorem length_negative (p : Point) : length (vsmul (-1) p) = length p := by
  unfold length
  congr 1
  dsimp [sqNorm, vsmul]
  ring

private theorem angle_negative_both (p q : Point) :
    angle (vsmul (-1) p) (vsmul (-1) q) = angle p q := by
  have hd : dot (vsmul (-1) p) (vsmul (-1) q) = dot p q := by
    dsimp [dot, vsmul]
    ring
  unfold angle
  rw [hd, length_negative, length_negative]

private theorem sub_reverse (a b : Point) : vsub b a = vsmul (-1) (vsub a b) := by
  apply Prod.ext <;> dsimp [vsub, vsmul] <;> ring

/-- The ordinary triangle angle sum is derived from actual positive cones. -/
theorem triangle_angle_sum {a b c : Point}
    (harea : 0 < cross (vsub b a) (vsub c a)) :
    angle (vsub b a) (vsub c a) +
      angle (vsub c b) (vsub a b) +
      angle (vsub a c) (vsub b c) = Real.pi := by
  have h1 : 0 < cross (vsub c a) (vsub a b) := by
    have he : cross (vsub c a) (vsub a b) = cross (vsub b a) (vsub c a) := by
      dsimp [cross, vsub]
      ring
    rwa [he]
  have h2 : 0 < cross (vsub c a) (vsub c b) := by
    have he : cross (vsub c a) (vsub c b) = cross (vsub b a) (vsub c a) := by
      dsimp [cross, vsub]
      ring
    rwa [he]
  have h3 : 0 < cross (vsub c b) (vsub a b) := by
    have he : cross (vsub c b) (vsub a b) = cross (vsub b a) (vsub c a) := by
      dsimp [cross, vsub]
      ring
    rwa [he]
  have hz : cross (vsub b a) (vsub a b) = 0 := by
    dsimp [cross, vsub]
    ring
  have hhalf := angle_add_eq_pi_of_cross_zero harea h1 hz
  have hsplit := angle_add_of_cross_pos h2 h3 h1
  have hneg : angle (vsub c a) (vsub c b) = angle (vsub a c) (vsub b c) := by
    rw [sub_reverse a c, sub_reverse b c, angle_negative_both]
  rw [hneg] at hsplit
  linarith

/-- A genuine circle gives the chord bound at the actual vertex angle. -/
theorem circleBound_chord {v a b : Point} {r : ℝ}
    (hr : 0 ≤ r) (hcross : 0 < cross (vsub a v) (vsub b v))
    (hc : CircleBound v a b r) :
    length (vsub a b) ≤ 2*r*Real.sin (angle (vsub a v) (vsub b v)) := by
  obtain ⟨q, hqA, hqB, hqR⟩ := hc
  let R : ℝ := length (vsub q v)
  have hR0 : 0 ≤ R := length_nonneg _
  have hR : R ≤ r := length_le_of_sq_le hr hqR
  have hRsq : R^2 = sqDist q v := length_sq (vsub q v)
  have hv : sqDist v q = R^2 := (dist_symm v q).trans hRsq.symm
  have ha : sqDist a q = R^2 :=
    (dist_symm a q).trans (hqA.symm.trans hRsq.symm)
  have hb : sqDist b q = R^2 :=
    (dist_symm b q).trans (hqB.symm.trans hRsq.symm)
  have hlens := lengths_pos_of_cross_pos hcross
  have hangle := angle_mem_Icc (vsub a v) (vsub b v)
  have hlaw := DiskCovering.Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR0 hv ha hb
    hlens.1 hlens.2 hangle (cross_eq_of_nonneg hcross.le)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hangle.1 hangle.2
  have hm := mul_le_mul_of_nonneg_right hR hs
  nlinarith [hlaw]

theorem circleBound_diameter {v a b : Point} {r : ℝ}
    (hc : CircleBound v a b r) : sqDist a b ≤ 4*r^2 := by
  obtain ⟨q, hqA, hqB, hqR⟩ := hc
  apply Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (c := q)
  · rw [dist_symm a q, ← hqA]
    exact hqR
  · rw [dist_symm b q, ← hqB]
    exact hqR

private theorem cos_nonpos_of_nonacute {alpha : ℝ}
    (ha : Real.pi/2 ≤ alpha) (hapi : alpha ≤ Real.pi) : Real.cos alpha ≤ 0 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ alpha-Real.pi/2 by linarith)
    (show alpha-Real.pi/2 ≤ Real.pi by linarith [Real.pi_pos])
  have hid : Real.cos alpha = -Real.sin (alpha-Real.pi/2) := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hid]
  linarith

/-- A nonacute actual vector angle has nonpositive dot product. -/
theorem dot_nonpos_of_nonacute {p q : Point}
    (h : Real.pi/2 ≤ angle p q) : dot p q ≤ 0 := by
  rw [gram]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (length_nonneg _) (length_nonneg _))
    (cos_nonpos_of_nonacute h (angle_mem_Icc p q).2)

/-- The opposite-edge midpoint covers a nonacute triangle. -/
theorem common_point_of_nonacute {a b c : Point} {r : ℝ}
    (hd : sqDist a b ≤ 4*r^2)
    (hc : Real.pi/2 ≤ angle (vsub a c) (vsub b c)) :
    ∃ u : Point, sqDist u a ≤ r^2 ∧ sqDist u b ≤ r^2 ∧ sqDist u c ≤ r^2 := by
  have hcos := cos_nonpos_of_nonacute hc (angle_mem_Icc (vsub a c) (vsub b c)).2
  have hdot : dot (vsub a c) (vsub b c) ≤ 0 := by
    rw [gram]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (length_nonneg _) (length_nonneg _)) hcos
  let u := blend (1/2) a b
  have hA : 4*sqDist u a = sqDist a b := by dsimp [u, blend, sqDist]; ring
  have hB : 4*sqDist u b = sqDist a b := by dsimp [u, blend, sqDist]; ring
  have hC : 4*sqDist u c = sqDist a b+4*dot (vsub a c) (vsub b c) := by
    dsimp [u, blend, sqDist, dot, vsub]
    ring
  exact ⟨u, by nlinarith, by nlinarith, by nlinarith⟩

/-- The strict sine comparison forces a view angle below the supplementary
acute angle.  This is the precise branch fact used in the radius argument. -/
private theorem view_lt_supplement {gamma theta : ℝ}
    (hg : gamma < Real.pi/2) (ht : theta ≤ Real.pi)
    (hs : Real.sin gamma < Real.sin theta) : theta < Real.pi-gamma := by
  by_contra h
  have hle : Real.pi-gamma ≤ theta := le_of_not_gt h
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi-theta by linarith [Real.pi_pos]) hg.le
    (show Real.pi-theta ≤ gamma by linarith)
  rw [Real.sin_pi_sub] at hsin
  exact not_le_of_gt hs hsin

theorem chord_forces_view_lt {L R r gamma theta : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hg : gamma < Real.pi/2)
    (ht0 : 0 < theta) (htpi : theta < Real.pi)
    (hlaw : L = 2*R*Real.sin gamma)
    (hbound : L ≤ 2*r*Real.sin theta) : theta < Real.pi-gamma := by
  have hR0 : 0 < R := lt_of_le_of_lt hr hR
  have hs : 0 < Real.sin theta := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hstrict : 2*r*Real.sin theta < 2*R*Real.sin theta := by
    have hprod := mul_pos (sub_pos.mpr hR) hs
    nlinarith
  have hscaled : (2*R)*Real.sin gamma < (2*R)*Real.sin theta := by
    rw [← hlaw]
    exact hbound.trans_lt hstrict
  have hsin : Real.sin gamma < Real.sin theta := by
    by_contra hn
    have hle : Real.sin theta ≤ Real.sin gamma := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2*R by positivity)
    linarith
  exact view_lt_supplement hg htpi.le hsin

/-- Three actual small circumcircles around a strictly enclosed point force
a common point of the three outer radius-r disks. -/
theorem common_point_of_three_subcircles {v a b c : Point} {r : ℝ}
    (hr : 0 ≤ r)
    (hab : 0 < cross (vsub a v) (vsub b v))
    (hbc : 0 < cross (vsub b v) (vsub c v))
    (hca : 0 < cross (vsub c v) (vsub a v))
    (hAB : CircleBound v a b r) (hBC : CircleBound v b c r)
    (hCA : CircleBound v c a r) :
    ∃ u : Point, sqDist u a ≤ r^2 ∧ sqDist u b ≤ r^2 ∧ sqDist u c ≤ r^2 := by
  have harea : 0 < cross (vsub b a) (vsub c a) := by
    have hid : cross (vsub b a) (vsub c a) =
        cross (vsub a v) (vsub b v)+cross (vsub b v) (vsub c v)+
          cross (vsub c v) (vsub a v) := by
      dsimp [cross, vsub]
      ring
    rw [hid]
    linarith
  have hareaB : 0 < cross (vsub c b) (vsub a b) := by
    have he : cross (vsub c b) (vsub a b) = cross (vsub b a) (vsub c a) := by
      dsimp [cross, vsub]
      ring
    rwa [he]
  have hareaC : 0 < cross (vsub a c) (vsub b c) := by
    have he : cross (vsub a c) (vsub b c) = cross (vsub b a) (vsub c a) := by
      dsimp [cross, vsub]
      ring
    rwa [he]
  by_cases hacuteA : angle (vsub b a) (vsub c a) < Real.pi/2
  · by_cases hacuteB : angle (vsub c b) (vsub a b) < Real.pi/2
    · by_cases hacuteC : angle (vsub a c) (vsub b c) < Real.pi/2
      · let q : Point := circumcenter a b c
        let R : ℝ := length (vsub q a)
        have hR0 : 0 ≤ R := length_nonneg _
        have hRsq : R^2 = sqDist q a := length_sq (vsub q a)
        have heq := Basic.PerturbationCurve.circum_equidistant a b c (ne_of_gt harea)
        have hqa : sqDist a q = R^2 := (dist_symm a q).trans hRsq.symm
        have hqb : sqDist b q = R^2 :=
          (dist_symm b q).trans (heq.1.symm.trans hRsq.symm)
        have hqc : sqDist c q = R^2 :=
          (dist_symm c q).trans (heq.2.symm.trans hRsq.symm)
        have hRle : R ≤ r := by
          by_contra hbad
          have hRgt : r < R := lt_of_not_ge hbad
          have hLA := DiskCovering.Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR0 hqa hqb hqc
            (lengths_pos_of_cross_pos harea).1 (lengths_pos_of_cross_pos harea).2
            (angle_mem_Icc _ _) (cross_eq_of_nonneg harea.le)
          have hLB := DiskCovering.Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR0 hqb hqc hqa
            (lengths_pos_of_cross_pos hareaB).1 (lengths_pos_of_cross_pos hareaB).2
            (angle_mem_Icc _ _) (cross_eq_of_nonneg hareaB.le)
          have hLC := DiskCovering.Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR0 hqc hqa hqb
            (lengths_pos_of_cross_pos hareaC).1 (lengths_pos_of_cross_pos hareaC).2
            (angle_mem_Icc _ _) (cross_eq_of_nonneg hareaC.le)
          have hthetaAB := angle_pos_lt_pi_of_cross_pos hab
          have hthetaBC := angle_pos_lt_pi_of_cross_pos hbc
          have hthetaCA := angle_pos_lt_pi_of_cross_pos hca
          have hviewAB := chord_forces_view_lt hr hRgt hacuteC
            hthetaAB.1 hthetaAB.2 hLC (circleBound_chord hr hab hAB)
          have hviewBC := chord_forces_view_lt hr hRgt hacuteA
            hthetaBC.1 hthetaBC.2 hLA (circleBound_chord hr hbc hBC)
          have hviewCA := chord_forces_view_lt hr hRgt hacuteB
            hthetaCA.1 hthetaCA.2 hLB (circleBound_chord hr hca hCA)
          have haround := three_angles_eq_two_pi hab hbc hca
          have htriangle := triangle_angle_sum harea
          linarith
        have hR2 : R^2 ≤ r^2 := by
          have hprod := mul_nonneg (sub_nonneg.mpr hRle) (add_nonneg hr hR0)
          nlinarith
        refine ⟨q, ?_, ?_, ?_⟩
        · rw [dist_symm q a, hqa]
          exact hR2
        · rw [dist_symm q b, hqb]
          exact hR2
        · rw [dist_symm q c, hqc]
          exact hR2
      · exact common_point_of_nonacute (circleBound_diameter hAB) (le_of_not_gt hacuteC)
    · obtain ⟨u, huC, huA, huB⟩ := common_point_of_nonacute
        (circleBound_diameter hCA) (le_of_not_gt hacuteB)
      exact ⟨u, huA, huB, huC⟩
  · obtain ⟨u, huB, huC, huA⟩ := common_point_of_nonacute
      (circleBound_diameter hBC) (le_of_not_gt hacuteA)
    exact ⟨u, huA, huB, huC⟩

/-- The fourth point lies strictly outside the same actual circle. -/
def EmptyCircleBound (v a b c : Point) (r : ℝ) : Prop :=
  ∃ q : Point, sqDist q v = sqDist q a ∧ sqDist q v = sqDist q b ∧
    sqDist q v ≤ r^2 ∧ sqDist q v < sqDist q c

theorem CircleBound.swap {v a b : Point} {r : ℝ} (h : CircleBound v a b r) :
    CircleBound v b a r := by
  obtain ⟨q, ha, hb, hr⟩ := h
  exact ⟨q, hb, ha, hr⟩

private def crossSum (v a b c : Point) : ℝ :=
  sqDist v a*cross (vsub b v) (vsub c v)+
  sqDist v b*cross (vsub c v) (vsub a v)+
  sqDist v c*cross (vsub a v) (vsub b v)

private theorem crossSum_cyclic (v a b c : Point) :
    crossSum v b c a = crossSum v a b c := by
  unfold crossSum
  ring

/-- The incircle determinant with the two exact circle equalities retained.
This identity extracts cyclic orientation from true empty-circle witnesses. -/
private theorem gap_cross_identity {v a b c q : Point}
    (ha : sqDist q v = sqDist q a) (hb : sqDist q v = sqDist q b) :
    cross (vsub a v) (vsub b v) * (sqDist q c-sqDist q v) = crossSum v a b c := by
  have hza : sqDist q v-sqDist q a = 0 := sub_eq_zero.mpr ha
  have hzb : sqDist q v-sqDist q b = 0 := sub_eq_zero.mpr hb
  calc
    _ = crossSum v a b c+
        cross (vsub b v) (vsub c v)*(sqDist q v-sqDist q a)+
        cross (vsub c v) (vsub a v)*(sqDist q v-sqDist q b) := by
      dsimp [crossSum, cross, sqDist, vsub]
      ring
    _ = _ := by rw [hza, hzb]; ring

private theorem same_sign_of_positive_factors {A B C x y z W : ℝ}
    (hA : A ≠ 0) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hAx : A*x = W) (hBy : B*y = W) (hCz : C*z = W) :
    (0 < A ∧ 0 < B ∧ 0 < C) ∨ (A < 0 ∧ B < 0 ∧ C < 0) := by
  by_cases hp : 0 < A
  · have hW : 0 < W := by rw [← hAx]; exact mul_pos hp hx
    left
    refine ⟨hp, ?_, ?_⟩
    · by_contra! hB
      have hh := mul_nonpos_of_nonpos_of_nonneg hB hy.le
      rw [hBy] at hh
      linarith
    · by_contra! hC
      have hh := mul_nonpos_of_nonpos_of_nonneg hC hz.le
      rw [hCz] at hh
      linarith
  · have hn : A < 0 := lt_of_le_of_ne (le_of_not_gt hp) hA
    have hW : W < 0 := by rw [← hAx]; exact mul_neg_of_neg_of_pos hn hx
    right
    refine ⟨hn, ?_, ?_⟩
    · by_contra! hB
      have hh := mul_nonneg hB hy.le
      rw [hBy] at hh
      linarith
    · by_contra! hC
      have hh := mul_nonneg hC hz.le
      rw [hCz] at hh
      linarith

/-- Three actual strict empty circles supply enclosure automatically.
No convex-hull or cyclic-order premise is needed by this version. -/
theorem common_point_of_empty_subcircles {v a b c : Point} {r : ℝ}
    (hr : 0 ≤ r) (harea : cross (vsub a v) (vsub b v) ≠ 0)
    (hAB : EmptyCircleBound v a b c r)
    (hBC : EmptyCircleBound v b c a r)
    (hCA : EmptyCircleBound v c a b r) :
    ∃ u : Point, sqDist u a ≤ r^2 ∧ sqDist u b ≤ r^2 ∧ sqDist u c ≤ r^2 := by
  obtain ⟨qAB, hABa, hABb, hABr, hABout⟩ := hAB
  obtain ⟨qBC, hBCb, hBCc, hBCr, hBCout⟩ := hBC
  obtain ⟨qCA, hCAc, hCAa, hCAr, hCAout⟩ := hCA
  have hABcircle : CircleBound v a b r := ⟨qAB, hABa, hABb, hABr⟩
  have hBCcircle : CircleBound v b c r := ⟨qBC, hBCb, hBCc, hBCr⟩
  have hCAcircle : CircleBound v c a r := ⟨qCA, hCAc, hCAa, hCAr⟩
  have hidAB := gap_cross_identity (c := c) hABa hABb
  have hidBC := gap_cross_identity (c := a) hBCb hBCc
  have hidCA := gap_cross_identity (c := b) hCAc hCAa
  rw [crossSum_cyclic v a b c] at hidBC
  rw [crossSum_cyclic v b c a, crossSum_cyclic v a b c] at hidCA
  rcases same_sign_of_positive_factors harea
      (sub_pos.mpr hABout) (sub_pos.mpr hBCout) (sub_pos.mpr hCAout)
      hidAB hidBC hidCA with hp | hn
  · exact common_point_of_three_subcircles hr hp.1 hp.2.1 hp.2.2
      hABcircle hBCcircle hCAcircle
  · have hswap (p q : Point) : cross p q = -cross q p := by dsimp [cross]; ring
    have hac : 0 < cross (vsub a v) (vsub c v) := by rw [hswap]; linarith [hn.2.2]
    have hcb : 0 < cross (vsub c v) (vsub b v) := by rw [hswap]; linarith [hn.2.1]
    have hba : 0 < cross (vsub b v) (vsub a v) := by rw [hswap]; linarith [hn.1]
    obtain ⟨u, hua, huc, hub⟩ := common_point_of_three_subcircles hr hac hcb hba
      hCAcircle.swap hBCcircle.swap hABcircle.swap
    exact ⟨u, hua, hub, huc⟩

end
end DiskCovering.Geometry.Circle.ThreeNeighborDisks
