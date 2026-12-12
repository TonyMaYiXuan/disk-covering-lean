module

public import DiskCovering.Geometry.Circle.ThreeNeighborDisks

@[expose] public section

/-!
An enclosed point and three actual empty-circle edges force a common point
of the three endpoint disks.  An edge witness is equidistant only from its
two endpoints; the enclosed point need not lie on that circle.

The essential comparison is proved by polynomial identities on the
perpendicular bisector.  When the view angle at the enclosed point is
nonacute, its three-point circumcircle has no larger radius than any edge
circle that avoids the point.  When the view angle is acute, the required
strict supplementary-angle bound follows directly from the acute outer
angle.  The two branches must remain distinct.
-/

namespace DiskCovering.Geometry.Circle.EmptyEdgeTriangle
open DiskCovering.Geometry.Basic (PerturbationCurve circumcenter cross dot length length_nonneg length_sq sqDist_pos vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le unitBoundaryCells)
open Basic.VectorAngle DiskCovering.Geometry.Circle.ThreeNeighborDisks
noncomputable section

/-- A genuine circle through a,b, of radius at most r, whose open interior
does not contain v.  There is deliberately no equality involving v. -/
def EdgeCircleBound (a b v : Point) (r : ℝ) : Prop :=
  ∃ q : Point, sqDist q a = sqDist q b ∧ sqDist q a ≤ r^2 ∧
    sqDist q a ≤ sqDist q v

private theorem dist_symm (a b : Point) : sqDist a b = sqDist b a := by
  dsimp [sqDist]
  ring

/-- Twice the normal component from the chord midpoint, multiplied by the
chord length.  This polynomial quantity avoids normalized coordinates. -/
def normalOffset (a b q : Point) : ℝ :=
  dot (DiskCovering.Geometry.UnitDiskVoronoi.pairNormal a b) (vsub (vsmul 2 q) (vadd a b))

/-- Pythagoras on the actual perpendicular bisector, without division. -/
theorem bisector_radius_identity {a b q : Point}
    (hab : sqDist q a = sqDist q b) :
    4*sqDist a b*sqDist q a = (sqDist a b)^2+(normalOffset a b q)^2 := by
  have hzero : sqDist q a-sqDist q b = 0 := sub_eq_zero.mpr hab
  have hid : 4*sqDist a b*sqDist q a =
      (sqDist a b)^2+(normalOffset a b q)^2+
        (sqDist q a-sqDist q b)^2+2*sqDist a b*(sqDist q a-sqDist q b) := by
    dsimp [normalOffset, DiskCovering.Geometry.UnitDiskVoronoi.pairNormal, dot, sqDist, vsub, vsmul, vadd]
    ring
  rw [hzero] at hid
  nlinarith only [hid]

/-- The signed power of v relative to the true edge circle. -/
theorem bisector_power_identity {v a b q : Point}
    (hab : sqDist q a = sqDist q b) :
    sqDist a b*(sqDist q v-sqDist q a) =
      sqDist a b*dot (vsub a v) (vsub b v)-
        cross (vsub a v) (vsub b v)*normalOffset a b q := by
  have hzero : sqDist q a-sqDist q b = 0 := sub_eq_zero.mpr hab
  have hid : 2*sqDist a b*(sqDist q v-sqDist q a) =
      2*sqDist a b*dot (vsub a v) (vsub b v)-
        2*cross (vsub a v) (vsub b v)*normalOffset a b q-
        (sqDist q a-sqDist q b)*(sqDist v a-sqDist v b+sqDist a b) := by
    dsimp [normalOffset, DiskCovering.Geometry.UnitDiskVoronoi.pairNormal, dot, cross,
      sqDist, vsub, vsmul, vadd]
    ring
  rw [hzero] at hid
  nlinarith only [hid]

/-- For a nonacute view at v, every circle through a,b avoiding v has
radius at least that of the actual circumcircle of v,a,b. -/
theorem nonacute_circumradius_le_edge_radius {v a b o q : Point}
    (hcross : 0 < cross (vsub a v) (vsub b v))
    (hdot : dot (vsub a v) (vsub b v) ≤ 0)
    (hoa : sqDist o v = sqDist o a) (hob : sqDist o v = sqDist o b)
    (hqa : sqDist q a = sqDist q b) (hqout : sqDist q a ≤ sqDist q v) :
    sqDist o v ≤ sqDist q a := by
  have hab : a ≠ b := by
    intro he
    subst b
    have hz : cross (vsub a v) (vsub a v) = 0 := by dsimp [cross]; ring
    rw [hz] at hcross
    exact (lt_irrefl 0) hcross
  have hD : 0 < sqDist a b := sqDist_pos hab
  have hoab : sqDist o a = sqDist o b := hoa.symm.trans hob
  have ho := bisector_power_identity (v := v) hoab
  have hq := bisector_power_identity (v := v) hqa
  have hgap : sqDist o v-sqDist o a = 0 := sub_eq_zero.mpr hoa
  rw [hgap, mul_zero] at ho
  have hZo : normalOffset a b o ≤ 0 := by
    have hprod : cross (vsub a v) (vsub b v)*normalOffset a b o ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos hD.le hdot
      linarith only [ho, h]
    exact le_of_mul_le_mul_left (by simpa only [mul_zero] using hprod) hcross
  have hZqo : normalOffset a b q ≤ normalOffset a b o := by
    have hnonneg := mul_nonneg hD.le (sub_nonneg.mpr hqout)
    have hscaled : cross (vsub a v) (vsub b v)*normalOffset a b q ≤
        cross (vsub a v) (vsub b v)*normalOffset a b o := by
      linarith only [ho, hq, hnonneg]
    exact le_of_mul_le_mul_left hscaled hcross
  have hZq : normalOffset a b q ≤ 0 := hZqo.trans hZo
  have hsquare : (normalOffset a b o)^2 ≤ (normalOffset a b q)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hZqo)
      (neg_nonneg.mpr (add_nonpos hZq hZo))
    nlinarith only [h]
  have hro := bisector_radius_identity hoab
  have hrq := bisector_radius_identity hqa
  have hscaled : (4*sqDist a b)*sqDist o a ≤ (4*sqDist a b)*sqDist q a := by
    nlinarith only [hsquare, hro, hrq]
  rw [hoa]
  exact le_of_mul_le_mul_left hscaled (by positivity)

/-- The comparison constructs a genuine three-point circle only in the
nonacute-view branch; no such construction is claimed for acute views. -/
theorem subcircle_of_nonacute {v a b : Point} {r : ℝ}
    (hcross : 0 < cross (vsub a v) (vsub b v))
    (hview : Real.pi/2 ≤ angle (vsub a v) (vsub b v))
    (hedge : EdgeCircleBound a b v r) : CircleBound v a b r := by
  obtain ⟨q, hqab, hqr, hqout⟩ := hedge
  let o : Point := circumcenter v a b
  have heq := Basic.PerturbationCurve.circum_equidistant v a b hcross.ne'
  refine ⟨o, heq.1, heq.2, ?_⟩
  exact (nonacute_circumradius_le_edge_radius hcross
    (dot_nonpos_of_nonacute hview) heq.1 heq.2 hqab hqout).trans hqr

theorem edgeCircle_diameter {a b v : Point} {r : ℝ}
    (hedge : EdgeCircleBound a b v r) : sqDist a b ≤ 4*r^2 := by
  obtain ⟨q, hqab, hqr, _⟩ := hedge
  apply Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (c := q)
  · rw [dist_symm a q]
    exact hqr
  · rw [dist_symm b q, ← hqab]
    exact hqr

/-- A real empty-edge witness gives the supplementary-angle bound even
when the view angle is at most a right angle. -/
theorem empty_edge_view_lt {v a b : Point} {r R gamma : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hacute : gamma < Real.pi/2)
    (hcross : 0 < cross (vsub a v) (vsub b v))
    (hlaw : length (vsub a b) = 2*R*Real.sin gamma)
    (hedge : EdgeCircleBound a b v r) :
    angle (vsub a v) (vsub b v) < Real.pi-gamma := by
  by_cases hview : angle (vsub a v) (vsub b v) ≤ Real.pi/2
  · linarith
  · have htheta := angle_pos_lt_pi_of_cross_pos hcross
    have hc := subcircle_of_nonacute hcross (le_of_lt (lt_of_not_ge hview)) hedge
    exact chord_forces_view_lt hr hR hacute htheta.1 htheta.2 hlaw
      (circleBound_chord hr hcross hc)

/-- Three actual empty-circle edges around a strictly enclosed point force
the three endpoint radius-r disks to have a common point.  The witness is
the outer circumcenter in the acute case and an edge midpoint otherwise. -/
theorem common_point_of_empty_edges {v a b c : Point} {r : ℝ}
    (hr : 0 ≤ r)
    (hab : 0 < cross (vsub a v) (vsub b v))
    (hbc : 0 < cross (vsub b v) (vsub c v))
    (hca : 0 < cross (vsub c v) (vsub a v))
    (hAB : EdgeCircleBound a b v r) (hBC : EdgeCircleBound b c v r)
    (hCA : EdgeCircleBound c a v r) :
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
        have heq := Basic.PerturbationCurve.circum_equidistant a b c harea.ne'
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
          have hviewAB := empty_edge_view_lt hr hRgt hacuteC hab hLC hAB
          have hviewBC := empty_edge_view_lt hr hRgt hacuteA hbc hLA hBC
          have hviewCA := empty_edge_view_lt hr hRgt hacuteB hca hLB hCA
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
      · exact common_point_of_nonacute (edgeCircle_diameter hAB) (le_of_not_gt hacuteC)
    · obtain ⟨u, huC, huA, huB⟩ := common_point_of_nonacute
        (edgeCircle_diameter hCA) (le_of_not_gt hacuteB)
      exact ⟨u, huA, huB, huC⟩
  · obtain ⟨u, huB, huC, huA⟩ := common_point_of_nonacute
      (edgeCircle_diameter hBC) (le_of_not_gt hacuteA)
    exact ⟨u, huA, huB, huC⟩

/-- A shared point of the real clipped Voronoi cells supplies the empty
circle at the same centers and at the same covering radius. -/
theorem edgeCircle_of_voronoi_adjacency {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hc : covers n centers r) {a b v : Fin n}
    (hab : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers a b) :
    EdgeCircleBound (centers a) (centers b) (centers v) r := by
  obtain ⟨_, q, hqa, hqb⟩ := hab
  exact ⟨q, le_antisymm (hqa.2 b) (hqb.2 a), cell_distance_le hc hqa, hqa.2 v⟩

/-- The empty-edge theorem specialized to actual Voronoi adjacencies.
Strict enclosure is stated in physical coordinates, not in an abstract
graph drawing; obtaining it from a nonfacial cycle is a separate task. -/
theorem common_point_of_voronoi_triangle {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hr : 0 ≤ r) (hc : covers n centers r) {a b c v : Fin n}
    (hab : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers a b)
    (hbc : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers b c)
    (hca : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers c a)
    (habv : 0 < cross (vsub (centers a) (centers v)) (vsub (centers b) (centers v)))
    (hbcv : 0 < cross (vsub (centers b) (centers v)) (vsub (centers c) (centers v)))
    (hcav : 0 < cross (vsub (centers c) (centers v)) (vsub (centers a) (centers v))) :
    ∃ u : Point, sqDist u (centers a) ≤ r^2 ∧ sqDist u (centers b) ≤ r^2 ∧
      sqDist u (centers c) ≤ r^2 :=
  common_point_of_empty_edges hr habv hbcv hcav
    (edgeCircle_of_voronoi_adjacency hc hab)
    (edgeCircle_of_voronoi_adjacency hc hbc)
    (edgeCircle_of_voronoi_adjacency hc hca)

/-- Once actual empty edges enclose a center belonging to a cell union,
the three endpoint disks cannot cover that union's entire frontier.
Thus a geometric separation proof that supplies exactly that frontier
coverage immediately contradicts the genuine private-point witnesses. -/
theorem enclosed_cellUnion_frontier_obstruction {n : ℕ}
    {centers : Fin n → Point} {r : ℝ}
    (hr : 0 ≤ r) (hprivate : PrivateWitnesses centers r)
    (inside : Finset (Fin n)) {a b c v : Fin n} (hv : v ∈ inside)
    (habv : 0 < cross (vsub (centers a) (centers v)) (vsub (centers b) (centers v)))
    (hbcv : 0 < cross (vsub (centers b) (centers v)) (vsub (centers c) (centers v)))
    (hcav : 0 < cross (vsub (centers c) (centers v)) (vsub (centers a) (centers v)))
    (hAB : EdgeCircleBound (centers a) (centers b) (centers v) r)
    (hBC : EdgeCircleBound (centers b) (centers c) (centers v) r)
    (hCA : EdgeCircleBound (centers c) (centers a) (centers v) r) :
    ¬ (∀ y ∈ frontier (CentralPatch.StarBoundaryCover.cellUnion centers inside),
      ∃ j ∈ ({a, b, c} : Finset (Fin n)), sqDist y (centers j) ≤ r^2) := by
  classical
  have hva : v ≠ a := by
    intro he
    subst v
    simp [vsub, cross] at habv
  have hvb : v ≠ b := by
    intro he
    subst v
    simp [vsub, cross] at habv
  have hvc : v ≠ c := by
    intro he
    subst v
    simp [vsub, cross] at hbcv
  have hvout : v ∉ ({a, b, c} : Finset (Fin n)) := by simp [hva, hvb, hvc]
  obtain ⟨u, hua, hub, huc⟩ := common_point_of_empty_edges hr habv hbcv hcav hAB hBC hCA
  apply CentralPatch.StarBoundaryCover.private_cellUnion_frontier_not_covered hprivate
    inside {a, b, c} v hv hvout u
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact hua
  · exact hub
  · exact huc

/-- The complete metric/private-cell conclusion for a true Voronoi
triangle.  The frontier-cover premise is explicit: this theorem does not
pretend to derive a planar separation theorem from an abstract graph. -/
theorem no_enclosed_region_with_triangle_frontier {n : ℕ}
    {centers : Fin n → Point} {r : ℝ}
    (hr : 0 ≤ r) (hc : covers n centers r) (hprivate : PrivateWitnesses centers r)
    (inside : Finset (Fin n)) {a b c v : Fin n} (hv : v ∈ inside)
    (hab : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers a b)
    (hbc : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers b c)
    (hca : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers c a)
    (habv : 0 < cross (vsub (centers a) (centers v)) (vsub (centers b) (centers v)))
    (hbcv : 0 < cross (vsub (centers b) (centers v)) (vsub (centers c) (centers v)))
    (hcav : 0 < cross (vsub (centers c) (centers v)) (vsub (centers a) (centers v)))
    (hfrontier : ∀ y ∈ frontier (CentralPatch.StarBoundaryCover.cellUnion centers inside),
      ∃ j ∈ ({a, b, c} : Finset (Fin n)), sqDist y (centers j) ≤ r^2) : False := by
  exact enclosed_cellUnion_frontier_obstruction hr hprivate inside hv habv hbcv hcav
    (edgeCircle_of_voronoi_adjacency hc hab)
    (edgeCircle_of_voronoi_adjacency hc hbc)
    (edgeCircle_of_voronoi_adjacency hc hca) hfrontier

/-- A true three-edge cycle cannot separate an interior set of actual
Voronoi sites containing a strictly enclosed center.  The graph cut is
stated for the actual Voronoi adjacency relation, and its frontier
coverage is proved by the common cell-union theorem. -/
theorem no_enclosed_region_with_triangle_cut {n : ℕ}
    {centers : Fin n → Point} {r : ℝ}
    (hr : 0 ≤ r) (hc : covers n centers r) (hprivate : PrivateWitnesses centers r)
    (inside : Finset (Fin n)) {a b c v : Fin n} (hv : v ∈ inside)
    (hab : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers a b)
    (hbc : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers b c)
    (hca : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers c a)
    (habv : 0 < cross (vsub (centers a) (centers v)) (vsub (centers b) (centers v)))
    (hbcv : 0 < cross (vsub (centers b) (centers v)) (vsub (centers c) (centers v)))
    (hcav : 0 < cross (vsub (centers c) (centers v)) (vsub (centers a) (centers v)))
    (hinterior : ∀ i ∈ inside, i ∉ unitBoundaryCells centers)
    (hcut : ∀ i ∈ inside, ∀ j, j ∉ inside →
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent centers i j → j ∈ ({a, b, c} : Finset (Fin n))) :
    False := by
  apply no_enclosed_region_with_triangle_frontier hr hc hprivate inside hv
    hab hbc hca habv hbcv hcav
  exact CentralPatch.StarBoundaryCover.cellUnion_frontier_cover_of_adjacency_cut hc
    inside {a, b, c} hinterior hcut

end
end DiskCovering.Geometry.Circle.EmptyEdgeTriangle
