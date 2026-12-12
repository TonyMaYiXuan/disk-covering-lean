module

public import DiskCovering.Geometry.Radial.RadialCentralCycle
public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
cyclic order of the four actual outer-cell rays.

The proof uses actual Voronoi halfplanes, the complete short-cap containment,
and the fixed radial wall. It does not assume a quadrilateral realization or
an angle sum. In counterclockwise order the four points are the previous
central vertex, the first boundary switch, the second boundary switch, and
the next central vertex. Their successive rays from the actual outer center
have positive cross products.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialOuterOrientation
open DiskCovering.Geometry.Basic (blend blend_inUnitDisk blend_linear cross dot sqDist_eq sqDist_pos sqNorm sqNorm_nonneg unitDisk_iff vadd vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryPoint)
open DiskCovering.Geometry.Circle (CircularCap unit_pair_chord_level unit_pair_norm_sum)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le center_strict_nearest positive_small_blend strict_cell_blend unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralCycle

noncomputable section

def gap (c d x : Point) : ℝ := sqDist x c-sqDist x d

theorem bisector_cross_relation {c d A B X Y : Point}
    (hA : sqDist A c=sqDist A d) (hB : sqDist B c=sqDist B d) :
    cross (vsub B A) (vsub X A)*gap c d Y =
      cross (vsub B A) (vsub Y A)*gap c d X := by
  have hid :
      cross (vsub B A) (vsub X A)*(gap c d Y-gap c d A)-
      cross (vsub B A) (vsub Y A)*(gap c d X-gap c d A) =
      -cross (vsub X A) (vsub Y A)*(gap c d B-gap c d A) := by
    unfold gap sqDist cross vsub
    ring
  have hAz : gap c d A=0 := sub_eq_zero.mpr hA
  have hBz : gap c d B=0 := sub_eq_zero.mpr hB
  rw [hAz,hBz] at hid
  nlinarith

private theorem gap_at_center_neg {c d : Point} (hcd : c≠d) : gap c d c<0 := by
  have hdist := sqDist_pos hcd
  have hself : sqDist c c=0 := by simp [sqDist]
  simp only [gap,hself,zero_sub]
  exact neg_neg_of_pos hdist

theorem bisector_center_orientation_of_seed {c d A B X : Point}
    (hcd : c≠d) (hAB : A≠B)
    (hA : sqDist A c=sqDist A d) (hB : sqDist B c=sqDist B d)
    (hX : gap c d X<0) (hseed : 0≤cross (vsub B A) (vsub X A)) :
    0<cross (vsub A c) (vsub B c) := by
  have hc := gap_at_center_neg hcd
  have hne := Basic.VectorAngle.cross_ne_of_shared_equidistance (sqDist_pos hcd) hAB hA hB
  have hcrossId : cross (vsub B A) (vsub c A)=cross (vsub A c) (vsub B c) := by
    unfold cross vsub
    ring
  have hrel := bisector_cross_relation (X:=X) (Y:=c) hA hB
  rw [hcrossId] at hrel
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hseed hc.le
  by_contra hnot
  have hnegative : cross (vsub A c) (vsub B c)<0 :=
    lt_of_le_of_ne (le_of_not_gt hnot) hne
  have hpositive := mul_pos_of_neg_of_neg hnegative hX
  linarith

theorem bisector_orientation_at_strict_point {c d A B X : Point}
    (hcd : c≠d)
    (hA : sqDist A c=sqDist A d) (hB : sqDist B c=sqDist B d)
    (hX : gap c d X<0) (horient : 0<cross (vsub A c) (vsub B c)) :
    0<cross (vsub B A) (vsub X A) := by
  have hc := gap_at_center_neg hcd
  have hcrossId : cross (vsub B A) (vsub c A)=cross (vsub A c) (vsub B c) := by
    unfold cross vsub
    ring
  have hrel := bisector_cross_relation (X:=c) (Y:=X) hA hB
  rw [hcrossId] at hrel
  have hnegative := mul_neg_of_pos_of_neg horient hX
  by_contra hnot
  have hnonneg := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hnot) hc.le
  linarith

/-- A point shared with another cell cannot lie in the open circular cap
owned by this cell. A sufficiently small blend toward the other actual
center stays in the cap and becomes strictly owned by the other cell. -/
theorem shared_point_below_owning_chord
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {i j : Fin n} (hij : i≠j)
    {B C p : Point} (hB : sqNorm B=1) (hC : sqNorm C=1)
    (hBi : VoronoiCell centers i B) (hCi : VoronoiCell centers i C)
    (_hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    dot (vadd B C) p ≤ dot (vadd B C) B := by
  have hunit : ∀ k, inUnitDisk (centers k) := by
    intro k
    apply (unitDisk_iff _).mpr
    nlinarith [h.radial_wall k,sq_nonneg R]
  by_contra hnot
  have hmargin : 0<dot (vadd B C) p-dot (vadd B C) B := by linarith
  obtain ⟨a,ha,ha1,hcapPos⟩ := positive_small_blend
    (u:=dot (vadd B C) (centers j)-dot (vadd B C) B) hmargin
  have hcap : CircularCap B C (blend a (centers j) p) := by
    refine ⟨blend_inUnitDisk ha.le ha1 (hunit j) hpj.1,?_⟩
    rw [blend_linear]
    linarith
  have hi := h.no_return i hB hC hBi hCi hcap
  have hj := strict_cell_blend ha ha1 (center_strict_nearest h.distinct hunit j) hpj
  exact (not_lt_of_ge (hi.2 j)) (hj.2 i hij)

theorem chord_orientation_nonneg {B C X : Point}
    (hB : sqNorm B=1) (hC : sqNorm C=1) (hBC : 0<cross B C)
    (hX : dot (vadd B C) X ≤ dot (vadd B C) B) :
    0≤cross (vsub C B) (vsub X B) := by
  have hlevel : dot (vadd B C) B=1+dot B C := by
    calc
      _ = sqNorm B+dot B C := by unfold dot vadd sqNorm; ring
      _ = _ := by rw [hB]
  have hsum : dot (vadd B C) X=dot B X+dot C X := by unfold dot vadd; ring
  have hid : cross B C*cross (vsub C B) (vsub X B) =
      (1-dot B C)*(dot (vadd B C) B-dot (vadd B C) X) := by
    calc
      _ = (dot B C-sqNorm B)*(dot C X-dot B C)-
          (dot B X-sqNorm B)*(sqNorm C-dot B C) := by
        unfold cross vsub dot sqNorm
        ring
      _ = _ := by rw [hB,hC,hlevel,hsum]; ring
  have hdist : 0≤sqDist B C := sqNorm_nonneg (vsub B C)
  rw [sqDist_eq,hB,hC] at hdist
  have hprod : 0≤cross B C*cross (vsub C B) (vsub X B) := by
    rw [hid]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hX)
  by_contra hnot
  have hnegative := mul_neg_of_pos_of_neg hBC (lt_of_not_ge hnot)
  linarith

theorem center_strictly_below_chord {B C c : Point} {R : ℝ}
    (hB : sqNorm B=1) (hC : sqNorm C=1)
    (hwall : sqNorm c<1-R^2)
    (hBc : sqDist B c≤R^2) (hCc : sqDist C c≤R^2) :
    dot (vadd B C) c < dot (vadd B C) B := by
  have hdiam := Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hBc hCc
  have hsum := unit_pair_norm_sum hB hC
  have hnormal : 0<sqNorm (vadd B C) := by
    change sqDist B C≤4*R^2 at hdiam
    change sqNorm (vadd B C)+sqDist B C=4 at hsum
    nlinarith [sqNorm_nonneg c]
  have hsmall : sqNorm c<sqNorm (vadd B C)/4 := by
    change sqNorm (vadd B C)+sqDist B C=4 at hsum
    nlinarith
  have hprod := mul_lt_mul_of_pos_left hsmall hnormal
  have hcauchy := Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq (vadd B C) c
  rw [unit_pair_chord_level hB hC]
  by_contra hnot
  have hminus : 0≤dot (vadd B C) c-sqNorm (vadd B C)/2 := by linarith
  have hplus : 0≤dot (vadd B C) c+sqNorm (vadd B C)/2 := by linarith
  have hsq := mul_nonneg hminus hplus
  nlinarith [sq_nonneg (cross (vadd B C) c)]

theorem chord_center_orientation_positive {B C c : Point}
    (hB : sqNorm B=1) (hC : sqNorm C=1) (hBC : 0<cross B C)
    (hcenter : dot (vadd B C) c<dot (vadd B C) B) :
    0<cross (vsub B c) (vsub C c) := by
  have hbase := chord_orientation_nonneg hB hC hBC hcenter.le
  have hdiff : cross (vsub C B) (vsub c B)=cross (vsub B c) (vsub C c) := by
    unfold cross vsub
    ring
  rw [hdiff] at hbase
  have hnonzero : cross (vsub B c) (vsub C c)≠0 := by
    intro hz
    have hcircle := Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq B C
    rw [hB,hC] at hcircle
    have hdot : 0<1-dot B C := by
      nlinarith [sq_pos_of_pos hBC,sq_nonneg (dot B C-1)]
    have hid : cross B C*cross (vsub B c) (vsub C c) =
        (1-dot B C)*(dot (vadd B C) B-dot (vadd B C) c) := by
      have hlevel : dot (vadd B C) B=sqNorm B+dot B C := by unfold dot vadd sqNorm; ring
      have hsum : dot (vadd B C) c=dot B c+dot C c := by unfold dot vadd; ring
      calc
        _ = (dot B C-sqNorm B)*(dot C c-dot B C)-
            (dot B c-sqNorm B)*(sqNorm C-dot B C) := by
          unfold cross vsub dot sqNorm
          ring
        _ = _ := by rw [hlevel,hsum,hB,hC]; ring
    rw [hz,mul_zero] at hid
    have hpositive := mul_pos hdot (sub_pos.mpr hcenter)
    linarith
  exact lt_of_le_of_ne hbase (Ne.symm hnonzero)

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_cross_positive
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (i : Fin C.count) : 0<cross (C.switch i) (C.switch (C.next i)) := by
  rw [C.switch_eq_next_start i]
  have hid : ∀ u v : ℝ, cross (boundaryPoint u) (boundaryPoint v) =
      Real.sin (2*Real.pi*(v-u)) := by
    intro u v
    rw [mul_sub,Real.sin_sub]
    unfold cross boundaryPoint
    ring
  rw [RadialBoundaryCycle.BoundaryCycle.switch,hid]
  have hpos := C.arc_span_pos (C.next i)
  have hshort := C.halfArc_lt_pi_div_six h hR (C.next i)
  dsimp [RadialBoundaryCycle.BoundaryCycle.halfArc] at hshort
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by positivity) hpos
  · nlinarith [Real.pi_pos]

theorem gap_neg_of_cell_not_cell
    {n : ℕ} {centers : Fin n → Point} {i j : Fin n} {p : Point}
    (hi : VoronoiCell centers i p) (hj : ¬ VoronoiCell centers j p) :
    gap (centers i) (centers j) p<0 := by
  apply sub_neg.mpr
  apply lt_of_le_of_ne (hi.2 j)
  intro heq
  apply hj
  refine ⟨hi.1,?_⟩
  intro k
  rw [← heq]
  exact hi.2 k

theorem boundary_switch_not_other_cell
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (i : Fin C.count) {j : Fin n} (hj : j≠C.owner i) (hjn : j≠C.owner (C.next i)) :
    ¬ VoronoiCell centers j (C.switch i) := by
  intro hjCell
  have hcount := C.seven_le_count h hR
  have howners := boundary_switch_owners h (C.neighbor_labels_ne (by omega) i)
    (C.switch_unit i) (C.switch_cells i).1 (C.switch_cells i).2
  rcases howners j hjCell with hleft | hright
  · exact hj hleft
  · exact hjn hright

/-- The geometric quadrilateral orientation is derived from three support
bisectors and the actual boundary chord. No cyclic-angle premise appears. -/
theorem four_rays_of_three_bisectors_and_chord
    {A B C D c left right o : Point} {R : ℝ}
    (hB : sqNorm B=1) (hC : sqNorm C=1) (hBC : 0<cross B C)
    (hc : sqNorm c<1-R^2) (hBc : sqDist B c≤R^2) (hCc : sqDist C c≤R^2)
    (hAin : dot (vadd B C) A≤dot (vadd B C) B)
    (hDin : dot (vadd B C) D≤dot (vadd B C) B)
    (hcl : c≠left) (hcr : c≠right) (hco : c≠o)
    (hAB : A≠B) (hCD : C≠D) (hDA : D≠A)
    (hAl : sqDist A c=sqDist A left) (hBl : sqDist B c=sqDist B left)
    (hCr : sqDist C c=sqDist C right) (hDr : sqDist D c=sqDist D right)
    (hDo : sqDist D c=sqDist D o) (hAo : sqDist A c=sqDist A o)
    (hCl : gap c left C<0) (hDl : gap c left D<0)
    (hBr : gap c right B<0) (hBo : gap c o B<0) :
    0<cross (vsub A c) (vsub B c) ∧
    0<cross (vsub B c) (vsub C c) ∧
    0<cross (vsub C c) (vsub D c) ∧
    0<cross (vsub D c) (vsub A c) := by
  have hseedA := chord_orientation_nonneg hB hC hBC hAin
  have hseedD := chord_orientation_nonneg hB hC hBC hDin
  have hcycleA : cross (vsub B A) (vsub C A)=cross (vsub C B) (vsub A B) := by
    unfold cross vsub
    ring
  have hcycleD : cross (vsub D C) (vsub B C)=cross (vsub C B) (vsub D B) := by
    unfold cross vsub
    ring
  have hABpos := bisector_center_orientation_of_seed hcl hAB hAl hBl hCl
    (by rw [hcycleA]; exact hseedA)
  have hCDpos := bisector_center_orientation_of_seed hcr hCD hCr hDr hBr
    (by rw [hcycleD]; exact hseedD)
  have hBCpos := chord_center_orientation_positive hB hC hBC
    (center_strictly_below_chord hB hC hc hBc hCc)
  have hseedDA := bisector_orientation_at_strict_point hcl hAl hBl hDl hABpos
  have hcycleDA : cross (vsub A D) (vsub B D)=cross (vsub B A) (vsub D A) := by
    unfold cross vsub
    ring
  have hDApos := bisector_center_orientation_of_seed hco hDA hDo hAo hBo
    (by rw [hcycleDA]; exact hseedDA.le)
  exact ⟨hABpos,hBCpos,hCDpos,hDApos⟩

/-- The four rays for every actual outer cell have their claimed cyclic
order. All points and labels come from the real boundary cycle and the
extracted real central vertices. -/
theorem actual_outer_four_rays_positive
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (central : Fin n) (hlabels : ∀ j, j∈unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    let c := centers (ringLabel C i)
    let A := centralVertex C central i
    let B := C.switch i
    let D := centralVertex C central (C.next i)
    let E := C.switch (C.next i)
    0<cross (vsub A c) (vsub B c) ∧
    0<cross (vsub B c) (vsub E c) ∧
    0<cross (vsub E c) (vsub D c) ∧
    0<cross (vsub D c) (vsub A c) := by
  dsimp only
  have hcount := C.seven_le_count h hR
  have hn : 2≤C.count := by omega
  have hn3 : 3≤C.count := by omega
  have hiNext : C.owner i≠C.owner (C.next i) := C.neighbor_labels_ne hn i
  have hnextNext : C.owner (C.next i)≠C.owner (C.next (C.next i)) :=
    C.neighbor_labels_ne hn (C.next i)
  have hiNextNext : C.owner i≠C.owner (C.next (C.next i)) := by
    intro heq
    exact C.next_next_ne_self hn3 i (C.owner_injective heq).symm
  have hic := owner_ne_central C central hlabels i
  have hnc := owner_ne_central C central hlabels (C.next i)
  have hnnc := owner_ne_central C central hlabels (C.next (C.next i))
  have hA := centralVertex_cells C h hR central hlabels hnoTriple i
  have hD := centralVertex_cells C h hR central hlabels hnoTriple (C.next i)
  have hB := C.switch_cells i
  have hE := C.switch_cells (C.next i)
  have hAin := shared_point_below_owning_chord h hnc
    (C.switch_unit i) (C.switch_unit (C.next i)) hB.2 hE.1 hA.2.2 hA.1
  have hDin := shared_point_below_owning_chord h hnc
    (C.switch_unit i) (C.switch_unit (C.next i)) hB.2 hE.1 hD.2.1 hD.1
  have hAB : centralVertex C central i≠C.switch i := by
    intro heq
    have hp := (centralVertex_interior_and_owners C h hR central hlabels hnoTriple i).1
    rw [heq,C.switch_unit] at hp
    linarith
  have hED : C.switch (C.next i)≠centralVertex C central (C.next i) := by
    intro heq
    have hp := (centralVertex_interior_and_owners C h hR central hlabels hnoTriple (C.next i)).1
    rw [← heq,C.switch_unit] at hp
    linarith
  have hDA : centralVertex C central (C.next i)≠centralVertex C central i := by
    intro heq
    exact C.next_ne_self hn i (centralVertex_injective C h hR central hlabels hnoTriple heq)
  have hEnotLeft : ¬VoronoiCell centers (C.owner i) (C.switch (C.next i)) :=
    boundary_switch_not_other_cell C h hR (C.next i) hiNext hiNextNext
  have hDnotLeft : ¬VoronoiCell centers (C.owner i) (centralVertex C central (C.next i)) := by
    intro hother
    have howners := (centralVertex_interior_and_owners C h hR central hlabels hnoTriple
      (C.next i)).2
    rcases howners _ hother with hcentral | hnext | hnextnext
    · exact hic hcentral
    · exact hiNext hnext
    · exact hiNextNext hnextnext
  have hBnotRight : ¬VoronoiCell centers (C.owner (C.next (C.next i))) (C.switch i) :=
    boundary_switch_not_other_cell C h hR i (Ne.symm hiNextNext) (Ne.symm hnextNext)
  have hBnotCentral : ¬VoronoiCell centers central (C.switch i) :=
    boundary_switch_not_other_cell C h hR i (Ne.symm hic) (Ne.symm hnc)
  exact four_rays_of_three_bisectors_and_chord
    (c:=centers (ringLabel C i)) (left:=centers (C.owner i))
    (right:=centers (C.owner (C.next (C.next i)))) (o:=centers central)
    (C.switch_unit i) (C.switch_unit (C.next i)) (C.switch_cross_positive h hR i)
    (h.radial_wall _) (cell_distance_le h.covering hB.2) (cell_distance_le h.covering hE.1)
    hAin hDin (h.distinct.ne (Ne.symm hiNext)) (h.distinct.ne hnextNext)
    (h.distinct.ne hnc) hAB hED hDA
    (le_antisymm (hA.2.2.2 _) (hA.2.1.2 _))
    (le_antisymm (hB.2.2 _) (hB.1.2 _))
    (le_antisymm (hE.1.2 _) (hE.2.2 _))
    (le_antisymm (hD.2.1.2 _) (hD.2.2.2 _))
    (le_antisymm (hD.2.1.2 _) (hD.1.2 _))
    (le_antisymm (hA.2.2.2 _) (hA.1.2 _))
    (gap_neg_of_cell_not_cell hE.1 hEnotLeft)
    (gap_neg_of_cell_not_cell hD.2.1 hDnotLeft)
    (gap_neg_of_cell_not_cell hB.2 hBnotRight)
    (gap_neg_of_cell_not_cell hB.2 hBnotCentral)

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialOuterOrientation
