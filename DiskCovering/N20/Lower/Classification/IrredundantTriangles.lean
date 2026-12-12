module

public import DiskCovering.Geometry.Circle.ThreeNeighborDisks
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover
public import DiskCovering.N20.Lower.Classification.SupportedCycle.FaceRegion

@[expose] public section

/-! A triangle of actual Voronoi edges surrounding another actual center
has a common point in its three radius-r disks.  The edge witnesses are
genuine empty circles: the surrounded point is outside each open circle.
The argument does not assume the three surrounding sites already form a
Voronoi face, and does not require the surrounded point to be adjacent to
all three surrounding sites. -/

namespace DiskCovering.N20.Lower.Classification.IrredundantTriangles
open Geometry.Basic (InTriangle PerturbationCurve PreparedCover blend circumcenter cross dot length length_nonneg length_sq orthogonal_decomposition sqNorm sqNorm_pos vadd vsmul vsub)
open Geometry.Rod (orient orient_cyclic orient_sum triangle_of_halfplanes)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Circle.ThreeNeighborDisks Geometry.Basic.VectorAngle

noncomputable section

private theorem sqDist_comm (a b : Point) : sqDist a b = sqDist b a := by
  unfold sqDist; ring

def EmptyEdge (p a b : Point) (r : ℝ) : Prop :=
  ∃ q : Point, sqDist q a = sqDist q b ∧ sqDist q a ≤ r^2 ∧ sqDist q a ≤ sqDist q p

theorem EmptyEdge.diameter {p a b : Point} {r : ℝ} (h : EmptyEdge p a b r) :
    sqDist a b ≤ 4*r^2 := by
  obtain ⟨q,he,hr,_⟩ := h
  apply Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (c := q)
  · rwa [sqDist_comm a q]
  · rw [sqDist_comm b q,← he]
    exact hr

/-- On the obtuse-view branch, moving the actual empty-circle center to the
circle through p decreases its distance to the chord.  The resulting small
circle is constructed, not requested as a further witness. -/
theorem circleBound_of_emptyEdge_nonacute {p a b : Point} {r : ℝ}
    (hcross : 0 < cross (vsub a p) (vsub b p))
    (hnonacute : dot (vsub a p) (vsub b p) ≤ 0)
    (hcircle : EmptyEdge p a b r) : CircleBound p a b r := by
  obtain ⟨q,hqab,hqr,hqp⟩ := hcircle
  let e := vsub b a
  let w : Point := (-e.2,e.1)
  let m := blend (1/2) a b
  let L := sqNorm e
  let H := cross e (vsub p m)
  let N := dot (vsub a p) (vsub b p)
  have hH : 0 < H := by
    have he : H = cross (vsub a p) (vsub b p) := by
      dsimp [H,e,m,cross,vsub,blend]
      ring
    rwa [he]
  have hL : 0 < L := by
    apply sqNorm_pos e
    intro he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [e,vsub] at h1 h2
    have hb : b=a := Prod.ext (by linarith) (by linarith)
    rw [hb] at hcross
    simp [cross,mul_comm] at hcross
  have hwL : sqNorm w = L := by dsimp [w,L,sqNorm]; ring
  have horth : dot e w = 0 := by dsimp [w,dot]; ring
  have hzero : dot e (vsub q m) = 0 := by
    have hid : sqDist q a-sqDist q b = 2*dot e (vsub q m) := by
      dsimp [e,m,sqDist,dot,vsub,blend]
      ring
    rw [hqab] at hid
    linarith
  let s := dot w (vsub q m)/L
  have hdecomp := orthogonal_decomposition e w (vsub q m) horth hL (hwL.symm ▸ hL)
  have hqm : vsub q m = vsmul s w := by
    simpa [hzero,hwL,s,vsmul,vadd] using hdecomp
  have hq : q = vadd m (vsmul s w) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hqm
      dsimp [vsub,vadd,vsmul] at h ⊢
      linarith
    · have h := congrArg Prod.snd hqm
      dsimp [vsub,vadd,vsmul] at h ⊢
      linarith
  let t := N/(2*H)
  let q' := vadd m (vsmul t w)
  have htN : 2*t*H=N := by dsimp [t]; field_simp [hH.ne']
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnonacute (by positivity)
  have hpower (z : ℝ) :
      sqDist (vadd m (vsmul z w)) p-sqDist (vadd m (vsmul z w)) a = N-2*z*H := by
    dsimp [m,w,e,N,H,sqDist,blend,vadd,vsmul,vsub,dot,cross]
    ring
  have hradius (z : ℝ) : sqDist (vadd m (vsmul z w)) a = L/4+z^2*L := by
    dsimp [m,w,e,L,sqDist,blend,vadd,vsmul,vsub,sqNorm]
    ring
  have hequal (z : ℝ) :
      sqDist (vadd m (vsmul z w)) a=sqDist (vadd m (vsmul z w)) b := by
    dsimp [m,w,e,sqDist,blend,vadd,vsmul,vsub]
    ring
  have hsle : s ≤ t := by
    rw [hq] at hqp
    have hh := hpower s
    nlinarith
  have hsq : t^2 ≤ s^2 := by
    have hp := mul_nonneg_of_nonpos_of_nonpos
      (show s-t ≤ 0 by linarith) (show s+t ≤ 0 by linarith)
    nlinarith
  have hR : sqDist q' a ≤ r^2 := by
    rw [hq,hradius] at hqr
    change sqDist (vadd m (vsmul t w)) a ≤ r^2
    rw [hradius]
    have hm := mul_le_mul_of_nonneg_right hsq hL.le
    linarith
  have hPA : sqDist q' p = sqDist q' a := by
    have hh := hpower t
    dsimp [q']
    linarith
  exact ⟨q',hPA,hPA.trans (hequal t),hPA.symm ▸ hR⟩

theorem empty_edge_view_lt {p a b : Point} {r R gamma : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hg : gamma < Real.pi/2)
    (hcross : 0 < cross (vsub a p) (vsub b p))
    (hlaw : length (vsub a b) = 2*R*Real.sin gamma)
    (he : EmptyEdge p a b r) :
    angle (vsub a p) (vsub b p) < Real.pi-gamma := by
  by_cases ht : angle (vsub a p) (vsub b p) < Real.pi/2
  · linarith
  · have hcircle := circleBound_of_emptyEdge_nonacute hcross
      (dot_nonpos_of_nonacute (le_of_not_gt ht)) he
    have hchord := circleBound_chord hr hcross hcircle
    have htheta := angle_pos_lt_pi_of_cross_pos hcross
    exact chord_forces_view_lt hr hR hg htheta.1 htheta.2 hlaw hchord

/-- Three genuine small empty edge circles and any strictly enclosed site
force a common point of the surrounding three disks. -/
theorem common_point_of_empty_edges {p a b c : Point} {r : ℝ}
    (hr : 0 ≤ r)
    (hab : 0 < cross (vsub a p) (vsub b p))
    (hbc : 0 < cross (vsub b p) (vsub c p))
    (hca : 0 < cross (vsub c p) (vsub a p))
    (hAB : EmptyEdge p a b r) (hBC : EmptyEdge p b c r) (hCA : EmptyEdge p c a r) :
    ∃ u : Point, sqDist u a ≤ r^2 ∧ sqDist u b ≤ r^2 ∧ sqDist u c ≤ r^2 := by
  have harea : 0 < cross (vsub b a) (vsub c a) := by
    have he : cross (vsub b a) (vsub c a) =
        cross (vsub a p) (vsub b p)+cross (vsub b p) (vsub c p)+
          cross (vsub c p) (vsub a p) := by dsimp [cross,vsub]; ring
    rw [he]
    linarith
  have hareaB : 0 < cross (vsub c b) (vsub a b) := by
    have he : cross (vsub c b) (vsub a b)=cross (vsub b a) (vsub c a) := by
      dsimp [cross,vsub]; ring
    rwa [he]
  have hareaC : 0 < cross (vsub a c) (vsub b c) := by
    have he : cross (vsub a c) (vsub b c)=cross (vsub b a) (vsub c a) := by
      dsimp [cross,vsub]; ring
    rwa [he]
  by_cases hA : angle (vsub b a) (vsub c a) < Real.pi/2
  · by_cases hB : angle (vsub c b) (vsub a b) < Real.pi/2
    · by_cases hC : angle (vsub a c) (vsub b c) < Real.pi/2
      · let q := circumcenter a b c
        let R := length (vsub q a)
        have hR0 : 0 ≤ R := length_nonneg _
        have hRsq : R^2 = sqDist q a := length_sq (vsub q a)
        have heq := Geometry.Basic.PerturbationCurve.circum_equidistant a b c harea.ne'
        have hqa : sqDist a q=R^2 := (sqDist_comm a q).trans hRsq.symm
        have hqb : sqDist b q=R^2 := (sqDist_comm b q).trans (heq.1.symm.trans hRsq.symm)
        have hqc : sqDist c q=R^2 := (sqDist_comm c q).trans (heq.2.symm.trans hRsq.symm)
        have hRle : R ≤ r := by
          by_contra hn
          have hRgt : r < R := lt_of_not_ge hn
          have hLA := Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR0 hqa hqb hqc
            (lengths_pos_of_cross_pos harea).1 (lengths_pos_of_cross_pos harea).2
            (angle_mem_Icc _ _) (cross_eq_of_nonneg harea.le)
          have hLB := Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR0 hqb hqc hqa
            (lengths_pos_of_cross_pos hareaB).1 (lengths_pos_of_cross_pos hareaB).2
            (angle_mem_Icc _ _) (cross_eq_of_nonneg hareaB.le)
          have hLC := Geometry.Circle.CircleTriangleSine.chord_eq_two_radius_sine hR0 hqc hqa hqb
            (lengths_pos_of_cross_pos hareaC).1 (lengths_pos_of_cross_pos hareaC).2
            (angle_mem_Icc _ _) (cross_eq_of_nonneg hareaC.le)
          have hvAB := empty_edge_view_lt hr hRgt hC hab hLC hAB
          have hvBC := empty_edge_view_lt hr hRgt hA hbc hLA hBC
          have hvCA := empty_edge_view_lt hr hRgt hB hca hLB hCA
          have haround := three_angles_eq_two_pi hab hbc hca
          have htriangle := triangle_angle_sum harea
          linarith
        have hs : R^2 ≤ r^2 := by nlinarith
        exact ⟨q,by rw [sqDist_comm,hqa]; exact hs,
          by rw [sqDist_comm,hqb]; exact hs,by rw [sqDist_comm,hqc]; exact hs⟩
      · exact common_point_of_nonacute hAB.diameter (le_of_not_gt hC)
    · obtain ⟨u,hc,ha,hb⟩ := common_point_of_nonacute hCA.diameter (le_of_not_gt hB)
      exact ⟨u,ha,hb,hc⟩
  · obtain ⟨u,hb,hc,ha⟩ := common_point_of_nonacute hBC.diameter (le_of_not_gt hA)
    exact ⟨u,ha,hb,hc⟩

theorem actual_empty_edge {budget : ℕ} {r : ℝ} (C : PreparedCover budget r)
    (p a b : Fin C.m) (hab : VoronoiAdjacent C.center a b) :
    EmptyEdge (C.center p) (C.center a) (C.center b) r := by
  obtain ⟨_,q,hqa,hqb⟩ := hab
  exact ⟨q,le_antisymm (hqa.2 b) (hqb.2 a),
    cell_distance_le C.cover hqa,hqa.2 p⟩

theorem actual_triangle_common_point {budget : ℕ} {r : ℝ} (C : PreparedCover budget r)
    (p a b c : Fin C.m)
    (hab : VoronoiAdjacent C.center a b) (hbc : VoronoiAdjacent C.center b c)
    (hca : VoronoiAdjacent C.center c a)
    (hAB : 0 < cross (vsub (C.center a) (C.center p)) (vsub (C.center b) (C.center p)))
    (hBC : 0 < cross (vsub (C.center b) (C.center p)) (vsub (C.center c) (C.center p)))
    (hCA : 0 < cross (vsub (C.center c) (C.center p)) (vsub (C.center a) (C.center p))) :
    ∃ u : Point, sqDist u (C.center a) ≤ r^2 ∧ sqDist u (C.center b) ≤ r^2 ∧
      sqDist u (C.center c) ≤ r^2 :=
  common_point_of_empty_edges C.cover.1 hAB hBC hCA
    (actual_empty_edge C p a b hab) (actual_empty_edge C p b c hbc)
    (actual_empty_edge C p c a hca)

/-- An empty circumdisk cannot contain a different site in the convex
hull of its boundary sites. This is the exact barycentric variance identity;
it also handles sites on a face edge or at a vertex. -/
theorem point_in_empty_triangle_is_vertex {a b c p q : Point}
    (hp : InTriangle a b c p)
    (hab : sqDist q a=sqDist q b) (hac : sqDist q a=sqDist q c)
    (hempty : sqDist q a ≤ sqDist q p) : p=a ∨ p=b ∨ p=c := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  simp [Fin.sum_univ_succ] at hs hx hy
  have hvar : w 0*sqDist p a+w 1*sqDist p b+w 2*sqDist p c+sqDist q p=
      w 0*sqDist q a+w 1*sqDist q b+w 2*sqDist q c := by
    dsimp [sqDist]
    linear_combination
      (p.1^2+p.2^2-q.1^2-q.2^2)*hs-
      2*(p.1-q.1)*hx-2*(p.2-q.2)*hy
  have hmass : w 0*sqDist q a+w 1*sqDist q b+w 2*sqDist q c=sqDist q a := by
    rw [← hab,← hac]
    linear_combination sqDist q a * hs
  rw [hmass] at hvar
  have hnonneg (z : Point) : 0 ≤ sqDist p z := by unfold sqDist; positivity
  have h0 := mul_nonneg (hw 0) (hnonneg a)
  have h1 := mul_nonneg (hw 1) (hnonneg b)
  have h2 := mul_nonneg (hw 2) (hnonneg c)
  have hz (z : Point) (h : sqDist p z=0) : p=z := by
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      unfold sqDist at h
      nlinarith [sq_nonneg (p.2-z.2),sq_nonneg (p.1-z.1)]
    · apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      unfold sqDist at h
      nlinarith [sq_nonneg (p.1-z.1),sq_nonneg (p.2-z.2)]
  by_cases hw0 : 0 < w 0
  · left
    apply hz a
    have hprod : w 0*sqDist p a=0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left hw0.ne'
  · by_cases hw1 : 0 < w 1
    · right; left
      apply hz b
      have hprod : w 1*sqDist p b=0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hw1.ne'
    · right; right
      have hw2 : 0 < w 2 := by linarith [hw 0,hw 1]
      apply hz c
      have hprod : w 2*sqDist p c=0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hw2.ne'

theorem actual_face_contains_site_only_at_vertex {budget : ℕ} {r : ℝ}
    (C : PreparedCover budget r) (f : C.Face) (p : Fin C.m)
    (hp : C.center p ∈ DiskCovering.N20.Lower.Classification.SupportedCycle.faceRegion f) : p ∈ f.val := by
  have hlabels := f.positive_labels
  have h0 := f.witness_mem C.general_position.no_three _ hlabels.2.2.2.1
  have h1 := f.witness_mem C.general_position.no_three _ hlabels.2.2.2.2.1
  have h2 := f.witness_mem C.general_position.no_three _ hlabels.2.2.2.2.2
  obtain he | he | he := point_in_empty_triangle_is_vertex hp
    (le_antisymm (h0.2 _) (h1.2 _))
    (le_antisymm (h0.2 _) (h2.2 _)) (h0.2 p)
  · exact (C.general_position.injective he).symm ▸ hlabels.2.2.2.1
  · exact (C.general_position.injective he).symm ▸ hlabels.2.2.2.2.1
  · exact (C.general_position.injective he).symm ▸ hlabels.2.2.2.2.2

private theorem point_on_triangle_edge {a b c p : Point}
    (harea : 0 < orient a b c) (hp : InTriangle a b c p)
    (hzero : orient a b p=0) :
    ∃ s : ℝ,0 ≤ s ∧ s ≤ 1 ∧ p=blend s a b := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  simp [Fin.sum_univ_succ] at hs hx hy
  have hid : orient a b p=w 2*orient a b c := by
    dsimp [orient,cross,vsub]
    linear_combination -(b.1-a.1)*hy+(b.2-a.2)*hx-
      ((b.2-a.2)*a.1-(b.1-a.1)*a.2)*hs
  have hw2 : w 2=0 := by nlinarith [hw 2]
  refine ⟨w 0,hw 0,by linarith [hw 1],?_⟩
  apply Prod.ext
  · dsimp [blend]
    rw [hw2] at hx hs
    linear_combination -hx + b.1 * hs
  · dsimp [blend]
    rw [hw2] at hy hs
    linear_combination -hy + b.2 * hs

/-- A segment from a strict interior point to a point not strictly inside
meets one of the three closed sides. The first exit is chosen by a minimum
of three affine zero parameters, so no planar separation axiom is used. -/
theorem segment_exit_triangle {a b c p q : Point}
    (hp : 0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p)
    (hq : ¬ (0 < orient a b q ∧ 0 < orient b c q ∧ 0 < orient c a q)) :
    ∃ t s : ℝ,0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      (blend t p q=blend s a b ∨ blend t p q=blend s b c ∨
        blend t p q=blend s c a) := by
  classical
  let A : Fin 3 → ℝ := ![orient a b p,orient b c p,orient c a p]
  let B : Fin 3 → ℝ := ![orient a b q,orient b c q,orient c a q]
  have hA (i : Fin 3) : 0 < A i := by
    fin_cases i
    · simpa [A] using hp.1
    · simpa [A] using hp.2.1
    · simpa [A] using hp.2.2
  have hsome : ∃ i : Fin 3,B i ≤ 0 := by
    by_contra hn
    push Not at hn
    exact hq ⟨by simpa [B] using hn 0,by simpa [B] using hn 1,
      by simpa [B] using hn 2⟩
  let root (i : Fin 3) : ℝ := if B i ≤ 0 then A i/(A i-B i) else 2
  have hroot_pos (i : Fin 3) : 0 < root i := by
    by_cases hi : B i ≤ 0
    · simp only [root,ite_eq_left hi]
      exact div_pos (hA i) (by linarith [hA i])
    · simp [root,hi]
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ root Finset.univ_nonempty
  let t := root k
  have ht0 : 0 < t := hroot_pos k
  have ht1 : t ≤ 1 := by
    obtain ⟨i,hi⟩ := hsome
    have hri : root i ≤ 1 := by
      simp only [root,ite_eq_left hi]
      apply (div_le_iff₀ (show 0 < A i-B i by linarith [hA i])).2
      linarith
    exact (hk i (Finset.mem_univ i)).trans hri
  have hBk : B k ≤ 0 := by
    by_contra hn
    have ht : t=2 := by simp [t,root,hn]
    linarith
  have htk : t*(A k-B k)=A k := by
    dsimp [t,root]
    rw [ite_eq_left hBk]
    exact div_mul_cancel₀ _ (by linarith [hA k])
  have hbound (i : Fin 3) : 0 ≤ (1-t)*A i+t*B i := by
    by_cases hi : B i ≤ 0
    · have hti : t ≤ A i/(A i-B i) := by
        simpa [root,hi] using hk i (Finset.mem_univ i)
      have hm := (le_div_iff₀ (show 0 < A i-B i by linarith [hA i])).1 hti
      nlinarith
    · have hBi : 0 ≤ B i := (lt_of_not_ge hi).le
      exact add_nonneg (mul_nonneg (by linarith) (hA i).le)
        (mul_nonneg ht0.le hBi)
  let z := blend (1-t) p q
  have horient (u v : Point) : orient u v z=(1-t)*orient u v p+t*orient u v q := by
    dsimp [z,blend,orient,cross,vsub]
    ring
  have hza : 0 ≤ orient a b z := by
    rw [horient]
    simpa [A,B] using hbound 0
  have hzb : 0 ≤ orient b c z := by
    rw [horient]
    simpa [A,B] using hbound 1
  have hzc : 0 ≤ orient c a z := by
    rw [horient]
    simpa [A,B] using hbound 2
  have harea : 0 < orient a b c := by
    have hs := orient_sum a b c p
    linarith [hp.1,hp.2.1,hp.2.2]
  have hztri := triangle_of_halfplanes harea hza hzb hzc
  have hzB : InTriangle b c a z :=
    triangle_of_halfplanes (by simpa only [← orient_cyclic a b c] using harea) hzb hzc hza
  have hzC : InTriangle c a b z :=
    triangle_of_halfplanes (by simpa only [orient_cyclic c a b] using harea) hzc hza hzb
  have hlast : (1-t)*A k+t*B k=0 := by nlinarith only [htk]
  fin_cases k
  · have hzero : orient a b z=0 := by rw [horient]; simpa [A,B] using hlast
    obtain ⟨s,hs0,hs1,he⟩ := point_on_triangle_edge harea hztri hzero
    exact ⟨1-t,s,by linarith,by linarith,hs0,hs1,Or.inl he⟩
  · have hzero : orient b c z=0 := by rw [horient]; simpa [A,B] using hlast
    obtain ⟨s,hs0,hs1,he⟩ := point_on_triangle_edge
      (by simpa only [← orient_cyclic a b c] using harea) hzB hzero
    exact ⟨1-t,s,by linarith,by linarith,hs0,hs1,Or.inr (Or.inl he)⟩
  · have hzero : orient c a z=0 := by rw [horient]; simpa [A,B] using hlast
    obtain ⟨s,hs0,hs1,he⟩ := point_on_triangle_edge
      (by simpa only [orient_cyclic c a b] using harea) hzC hzero
    exact ⟨1-t,s,by linarith,by linarith,hs0,hs1,Or.inr (Or.inr he)⟩

def triangleInside {m : ℕ} (centers : Fin m → Point) (a b c : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i =>
    0 < orient (centers a) (centers b) (centers i) ∧
    0 < orient (centers b) (centers c) (centers i) ∧
    0 < orient (centers c) (centers a) (centers i))

theorem mem_triangleInside {m : ℕ} {centers : Fin m → Point} {a b c i : Fin m} :
    i ∈ triangleInside centers a b c ↔
    0 < orient (centers a) (centers b) (centers i) ∧
    0 < orient (centers b) (centers c) (centers i) ∧
    0 < orient (centers c) (centers a) (centers i) := by
  classical
  simp [triangleInside]

theorem triangleInside_not_boundary_vertex {m : ℕ} {centers : Fin m → Point}
    {a b c i : Fin m} (hi : i ∈ triangleInside centers a b c) :
    i ∉ ({a,b,c} : Finset (Fin m)) := by
  classical
  have hh := mem_triangleInside.mp hi
  intro he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp at hh

/-- The actual straight Voronoi graph cannot cross the actual triangle.
This is the required cut for the whole union of inside Voronoi cells. -/
theorem actual_triangle_adjacency_cut {budget : ℕ} {r : ℝ}
    (C : PreparedCover budget r) (a b c : Fin C.m)
    (hab : VoronoiAdjacent C.center a b) (hbc : VoronoiAdjacent C.center b c)
    (hca : VoronoiAdjacent C.center c a) :
    ∀ i ∈ triangleInside C.center a b c,∀ j,j ∉ triangleInside C.center a b c →
      VoronoiAdjacent C.center i j → j ∈ ({a,b,c} : Finset (Fin C.m)) := by
  classical
  intro i hi j hj hij
  have hp := mem_triangleInside.mp hi
  have hq : ¬ (0 < orient (C.center a) (C.center b) (C.center j) ∧
      0 < orient (C.center b) (C.center c) (C.center j) ∧
      0 < orient (C.center c) (C.center a) (C.center j)) :=
    fun h => hj (mem_triangleInside.mpr h)
  obtain ⟨t,s,ht0,ht1,hs0,hs1,hexit⟩ := segment_exit_triangle hp hq
  have hnot := triangleInside_not_boundary_vertex hi
  have hia : i ≠ a := fun h => hnot (by simp [h])
  have hib : i ≠ b := fun h => hnot (by simp [h])
  have hic : i ≠ c := fun h => hnot (by simp [h])
  have hcross {u v : Fin C.m} (huv : VoronoiAdjacent C.center u v)
      (he : blend t (C.center i) (C.center j)=blend s (C.center u) (C.center v)) :
      i=u ∨ i=v ∨ j=u ∨ j=v :=
    voronoiDualGraph_segment_intersection_shares_endpoint C.center
      C.general_position.injective C.general_position.no_three C.general_position.no_four
      hij huv ht0 ht1 hs0 hs1 he
  rcases hexit with he | he | he
  · rcases hcross hab he with h | h | h | h
    · exact (hia h).elim
    · exact (hib h).elim
    · simp [h]
    · simp [h]
  · rcases hcross hbc he with h | h | h | h
    · exact (hib h).elim
    · exact (hic h).elim
    · simp [h]
    · simp [h]
  · rcases hcross hca he with h | h | h | h
    · exact (hic h).elim
    · exact (hia h).elim
    · simp [h]
    · simp [h]

/-- Once the true boundary-owner set is disjoint from the strict interior,
the preceding continuous lemmas give the irredundancy contradiction for
every enclosed actual site, with no selected or abstract cell frontier. -/
theorem triangleInside_empty_of_no_boundary {budget : ℕ} {r : ℝ}
    (C : PreparedCover budget r) (a b c : Fin C.m)
    (hab : VoronoiAdjacent C.center a b) (hbc : VoronoiAdjacent C.center b c)
    (hca : VoronoiAdjacent C.center c a)
    (hinterior : ∀ i ∈ triangleInside C.center a b c,i ∉ unitBoundaryCells C.center) :
    triangleInside C.center a b c=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hh := mem_triangleInside.mp hp
  have hid (x y : Point) : orient x y (C.center p)=
      cross (vsub x (C.center p)) (vsub y (C.center p)) := by
    unfold orient cross vsub
    ring
  obtain ⟨u,hua,hub,huc⟩ := actual_triangle_common_point C p a b c hab hbc hca
    (by simpa only [hid] using hh.1) (by simpa only [hid] using hh.2.1)
    (by simpa only [hid] using hh.2.2)
  apply Geometry.CentralPatch.StarBoundaryCover.private_cellUnion_frontier_not_covered C.private_points
    (triangleInside C.center a b c) {a,b,c} p hp
    (triangleInside_not_boundary_vertex hp) u ?_
    (Geometry.CentralPatch.StarBoundaryCover.cellUnion_frontier_cover_of_adjacency_cut C.cover _ _ hinterior
      (actual_triangle_adjacency_cut C a b c hab hbc hca))
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact hua
  · exact hub
  · exact huc

end
end DiskCovering.N20.Lower.Classification.IrredundantTriangles
