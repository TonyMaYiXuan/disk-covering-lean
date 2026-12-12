module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors

@[expose] public section

/-!
actual central vertices attached to a boundary cycle.

For each genuine boundary switch, the previous shared-edge extraction gives
the unique central triple point. Here it is bound to the explicit circumcenter
of the same three labels, placed in the same cyclic index table, and given
its real Voronoi memberships and all target-radius rods. Different entries
are proved distinct by trivalence. The complete central/outer shared edge is
the segment between the two consecutive entries, rather than merely a
chosen subsegment.

The table uses the counterclockwise orientation of BoundaryCycle. Reversing
indices before the clockwise finite area convention is a separate transport.
No angle sum or WheelGeometry premise is supplied here.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralCycle
open DiskCovering.Geometry.UnitDiskVoronoi (pair_shared_edge_strict_interior_has_exactly_two_owners shared_pair_cell_is_segment triple_voronoi_tie_is_trivalent_interior)
open DiskCovering.Geometry.Basic (blend blend_distance_difference circumcenter sqDist_pos sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_blend unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors

noncomputable section

def centralVertex {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (central : Fin n) (i : Fin C.count) : Point :=
  circumcenter (centers central) (centers (C.owner i)) (centers (C.owner (C.next i)))

def ringLabel {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : Fin n := C.owner (C.next i)

theorem owner_ne_central {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (central : Fin n)
    (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central) (i : Fin C.count) :
    C.owner i ≠ central := (hlabels _).1 (C.owner_boundary i)

theorem centralVertex_cells
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    VoronoiCell centers central (centralVertex C central i) ∧
      VoronoiCell centers (C.owner i) (centralVertex C central i) ∧
      VoronoiCell centers (C.owner (C.next i)) (centralVertex C central i) := by
  have hcount := C.seven_le_count h hR
  have hpair := C.neighbor_labels_ne (by omega) i
  have hic := owner_ne_central C central hlabels i
  have hjc := owner_ne_central C central hlabels (C.next i)
  obtain ⟨q,hq,_⟩ := boundary_switch_has_unique_central_vertex h hR central hnoTriple
    hpair hic hjc (C.switch_unit i) (C.switch_cells i).1 (C.switch_cells i).2
  have heq : q = centralVertex C central i :=
    central_vertex_eq_circumcenter h (Ne.symm hic) hpair (Ne.symm hjc)
      hq.1 hq.2.1 hq.2.2
  simpa only [heq] using hq

theorem centralVertex_interior_and_owners
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    sqNorm (centralVertex C central i) < 1 ∧
      ∀ j, VoronoiCell centers j (centralVertex C central i) →
        j=central ∨ j=C.owner i ∨ j=C.owner (C.next i) := by
  have hcount := C.seven_le_count h hR
  have hc := centralVertex_cells C h hR central hlabels hnoTriple i
  have hv := triple_voronoi_tie_is_trivalent_interior centers h.no_three_collinear
    h.no_four_cocircular h.no_boundary_circumcenter
    (Ne.symm (owner_ne_central C central hlabels i))
    (C.neighbor_labels_ne (by omega) i)
    (Ne.symm (owner_ne_central C central hlabels (C.next i))) hc.1 hc.2.1 hc.2.2
  exact ⟨hv.1,hv.2.2⟩

theorem centralVertex_injective
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) :
    Function.Injective (centralVertex C central) := by
  intro i j heq
  have hcount := C.seven_le_count h hR
  have hiOwners := (centralVertex_interior_and_owners C h hR central hlabels hnoTriple i).2
  have hjCells := centralVertex_cells C h hR central hlabels hnoTriple j
  have hjAtI : VoronoiCell centers (C.owner j) (centralVertex C central i) :=
    by simpa only [heq] using hjCells.2.1
  rcases hiOwners _ hjAtI with hjc | hji | hjn
  · exact False.elim ((owner_ne_central C central hlabels j) hjc)
  · exact (C.owner_injective hji).symm
  · have hj : j=C.next i := C.owner_injective hjn
    subst j
    have hnAtI : VoronoiCell centers (C.owner (C.next (C.next i)))
        (centralVertex C central i) := by simpa only [heq] using hjCells.2.2
    rcases hiOwners _ hnAtI with hnc | hni | hnn
    · exact False.elim ((owner_ne_central C central hlabels _) hnc)
    · exact False.elim ((C.next_next_ne_self (by omega) i) (C.owner_injective hni))
    · exact False.elim ((C.next_ne_self (by omega) (C.next i)) (C.owner_injective hnn))

theorem central_edge_cells
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    (VoronoiCell centers central (centralVertex C central i) ∧
      VoronoiCell centers (ringLabel C i) (centralVertex C central i)) ∧
    (VoronoiCell centers central (centralVertex C central (C.next i)) ∧
      VoronoiCell centers (ringLabel C i) (centralVertex C central (C.next i))) := by
  have hi := centralVertex_cells C h hR central hlabels hnoTriple i
  have hj := centralVertex_cells C h hR central hlabels hnoTriple (C.next i)
  exact ⟨⟨hi.1,hi.2.2⟩,⟨hj.1,hj.2.1⟩⟩

theorem central_edge_strict_rods
    {n : ℕ} {centers : Fin n → Point} {σ R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (hc : covers n centers σ) (hσR : σ<R)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    sqDist (centralVertex C central i) (centers central) < R^2 ∧
    sqDist (centralVertex C central i) (centers (ringLabel C i)) < R^2 ∧
    sqDist (centralVertex C central (C.next i)) (centers central) < R^2 ∧
    sqDist (centralVertex C central (C.next i)) (centers (ringLabel C i)) < R^2 := by
  have he := central_edge_cells C h hR central hlabels hnoTriple i
  exact ⟨cell_distance_lt_of_smaller_cover hc hσR he.1.1,
    cell_distance_lt_of_smaller_cover hc hσR he.1.2,
    cell_distance_lt_of_smaller_cover hc hσR he.2.1,
    cell_distance_lt_of_smaller_cover hc hσR he.2.2⟩

theorem central_edge_equidistant
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    sqDist (centralVertex C central i) (centers central) =
      sqDist (centralVertex C central i) (centers (ringLabel C i)) ∧
    sqDist (centralVertex C central (C.next i)) (centers central) =
      sqDist (centralVertex C central (C.next i)) (centers (ringLabel C i)) := by
  have he := central_edge_cells C h hR central hlabels hnoTriple i
  exact ⟨le_antisymm (he.1.1.2 _) (he.1.2.2 _),
    le_antisymm (he.2.1.2 _) (he.2.2.2 _)⟩

private theorem blend_swap (a : ℝ) (p q : Point) :
    blend a p q = blend (1-a) q p := by
  apply Prod.ext <;> dsimp [blend] <;> ring

/-- Two distinct known triple endpoints exhaust the complete shared edge.
An additional portion would place one known triple in the strict interior,
contradicting the already proved exact-two-owner theorem. -/
theorem two_triples_span_shared_cell
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R)
    {i j k l : Fin n} (hij : i≠j) (hki : k≠i) (hkj : k≠j)
    (hli : l≠i) (hlj : l≠j) {p q : Point} (hpq : p≠q)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p)
    (hpk : VoronoiCell centers k p)
    (hqi : VoronoiCell centers i q) (hqj : VoronoiCell centers j q)
    (hql : VoronoiCell centers l q) :
    ∀ x, (VoronoiCell centers i x ∧ VoronoiCell centers j x) ↔
      ∃ a, 0≤a ∧ a≤1 ∧ x=blend a p q := by
  obtain ⟨pmin,pmax,hmini,hminj,hmaxi,hmaxj,hsegment⟩ :=
    shared_pair_cell_is_segment centers h.distinct hij ⟨p,hpi,hpj⟩
  have hminmax : pmin≠pmax := by
    intro heq
    obtain ⟨a,_,_,ha⟩ := (hsegment p).1 ⟨hpi,hpj⟩
    obtain ⟨b,_,_,hb⟩ := (hsegment q).1 ⟨hqi,hqj⟩
    have hcollapse (t : ℝ) : blend t pmax pmax=pmax := by
      apply Prod.ext <;> dsimp [blend] <;> ring
    rw [heq,hcollapse] at ha hb
    exact hpq (ha.trans hb.symm)
  have endpoint {z : Point} {t : Fin n}
      (hzi : VoronoiCell centers i z) (hzj : VoronoiCell centers j z)
      (hzt : VoronoiCell centers t z) (hti : t≠i) (htj : t≠j) :
      z=pmin ∨ z=pmax := by
    obtain ⟨a,ha0,ha1,hza⟩ := (hsegment z).1 ⟨hzi,hzj⟩
    by_cases hz : a=0
    · right
      simpa [hz,blend] using hza
    by_cases ho : a=1
    · left
      simpa [ho,blend] using hza
    have ha : 0<a := lt_of_le_of_ne ha0 (Ne.symm hz)
    have ha' : a<1 := lt_of_le_of_ne ha1 ho
    have htwo := pair_shared_edge_strict_interior_has_exactly_two_owners centers
      h.no_three_collinear hij hminmax hmini hminj hmaxi hmaxj ha ha'
    have hzt' : VoronoiCell centers t (blend a pmin pmax) := by
      simpa only [hza] using hzt
    rcases htwo.2.2 t hzt' with hei | hej
    · exact False.elim (hti hei)
    · exact False.elim (htj hej)
  have hpEnd := endpoint hpi hpj hpk hki hkj
  have hqEnd := endpoint hqi hqj hql hli hlj
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha0,ha1,hxa⟩ := (hsegment x).1 hx
    rcases hpEnd with hpmin | hpmax
    · rcases hqEnd with hqmin | hqmax
      · exact False.elim (hpq (hpmin.trans hqmin.symm))
      · exact ⟨a,ha0,ha1,by simpa only [hpmin,hqmax] using hxa⟩
    · rcases hqEnd with hqmin | hqmax
      · refine ⟨1-a,by linarith,by linarith,?_⟩
        rw [hpmax,hqmin]
        exact hxa.trans (blend_swap a pmin pmax)
      · exact False.elim (hpq (hpmax.trans hqmax.symm))
  · rintro ⟨a,ha0,ha1,rfl⟩
    exact ⟨cell_blend ha0 ha1 hpi hqi,cell_blend ha0 ha1 hpj hqj⟩

theorem central_edge_complete
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central) (i : Fin C.count) :
    ∀ x, (VoronoiCell centers central x ∧ VoronoiCell centers (ringLabel C i) x) ↔
      ∃ a, 0≤a ∧ a≤1 ∧
        x=blend a (centralVertex C central i) (centralVertex C central (C.next i)) := by
  have hcount := C.seven_le_count h hR
  have hi := centralVertex_cells C h hR central hlabels hnoTriple i
  have hj := centralVertex_cells C h hR central hlabels hnoTriple (C.next i)
  apply two_triples_span_shared_cell h
    (Ne.symm (owner_ne_central C central hlabels (C.next i)))
    (owner_ne_central C central hlabels i)
    (C.neighbor_labels_ne (by omega) i)
    (owner_ne_central C central hlabels (C.next (C.next i)))
    (Ne.symm (C.neighbor_labels_ne (by omega) (C.next i)))
    (fun heq => C.next_ne_self (by omega) i
      ((centralVertex_injective C h hR central hlabels hnoTriple heq).symm))
    hi.1 hi.2.2 hi.2.1 hj.1 hj.2.1 hj.2.2

/-- A positive ray from the actual central site meets at most one support
point of its Voronoi cell. Each support inequality is strict at the site;
the two affine inequalities force the ray scale to equal one. -/
theorem positive_ray_support_points_unique
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {central i j : Fin n}
    (hci : central≠i) (hcj : central≠j) {x y : Point} {t : ℝ} (ht : 0<t)
    (hxc : VoronoiCell centers central x) (hxi : VoronoiCell centers i x)
    (hyc : VoronoiCell centers central y) (hyj : VoronoiCell centers j y)
    (hxy : x=blend t y (centers central)) : x=y := by
  have hself : sqDist (centers central) (centers central)=0 := by simp [sqDist]
  have hgapI : sqDist (centers central) (centers central)-
      sqDist (centers central) (centers i) < 0 := by
    rw [hself,zero_sub]
    exact neg_neg_of_pos (sqDist_pos (h.distinct.ne hci))
  have hgapJ : sqDist (centers central) (centers central)-
      sqDist (centers central) (centers j) < 0 := by
    rw [hself,zero_sub]
    exact neg_neg_of_pos (sqDist_pos (h.distinct.ne hcj))
  have hxiEq := le_antisymm (hxc.2 i) (hxi.2 central)
  have hyjEq := le_antisymm (hyc.2 j) (hyj.2 central)
  have hidI := blend_distance_difference t y (centers central)
    (centers central) (centers i)
  have hidJ := blend_distance_difference t y (centers central)
    (centers central) (centers j)
  rw [← hxy] at hidI hidJ
  rw [hxiEq] at hidI
  rw [hyjEq] at hidJ
  have htLo : 1≤t := by
    by_contra hnot
    have hfirst := mul_nonpos_of_nonneg_of_nonpos ht.le
      (sub_nonpos.mpr (hyc.2 i))
    have hsecond := mul_neg_of_pos_of_neg (show 0<1-t by linarith) hgapI
    linarith
  have htHi : t≤1 := by
    by_contra hnot
    have hsecond := mul_pos_of_neg_of_neg (show 1-t<0 by linarith) hgapJ
    have hlast := hxc.2 j
    nlinarith
  have htOne : t=1 := le_antisymm htHi htLo
  simpa [htOne,blend] using hxy

/-- The preceding uniqueness statement in symmetric positive-vector form. -/
theorem same_positive_ray_support_points_unique
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {central i j : Fin n}
    (hci : central≠i) (hcj : central≠j) {x y : Point} {s t : ℝ}
    (hs : 0<s) (ht : 0<t)
    (hxc : VoronoiCell centers central x) (hxi : VoronoiCell centers i x)
    (hyc : VoronoiCell centers central y) (hyj : VoronoiCell centers j y)
    (hray : vsmul s (vsub x (centers central)) =
      vsmul t (vsub y (centers central))) : x=y := by
  have hratio : 0<t/s := div_pos ht hs
  have hblend : x=blend (t/s) y (centers central) := by
    have hx := congrArg Prod.fst hray
    have hy := congrArg Prod.snd hray
    dsimp [vsmul,vsub] at hx hy
    apply Prod.ext
    · dsimp [blend]
      field_simp [ne_of_gt hs]
      nlinarith
    · dsimp [blend]
      field_simp [ne_of_gt hs]
      nlinarith
  exact positive_ray_support_points_unique h hci hcj hratio hxc hxi hyc hyj hblend

/-- Open cones over distinct actual central edges do not overlap.
This is the geometric input to a finite angular packing inequality; it
requires neither a winding-number theorem nor a supplied total angle. -/
theorem central_open_edge_positive_rays_disjoint
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (central : Fin n) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j≠central)
    (hnoTriple : NoVoronoiTripleAwayFrom centers central)
    (i j : Fin C.count) {a b s t : ℝ}
    (ha : 0<a) (ha1 : a<1) (hb : 0<b) (hb1 : b<1) (hs : 0<s) (ht : 0<t)
    (hray :
      vsmul s (vsub (blend a (centralVertex C central i)
        (centralVertex C central (C.next i))) (centers central)) =
      vsmul t (vsub (blend b (centralVertex C central j)
        (centralVertex C central (C.next j))) (centers central))) : i=j := by
  have hcount := C.seven_le_count h hR
  have hi := central_edge_cells C h hR central hlabels hnoTriple i
  have hj := central_edge_cells C h hR central hlabels hnoTriple j
  have hxc := cell_blend ha.le ha1.le hi.1.1 hi.2.1
  have hxi := cell_blend ha.le ha1.le hi.1.2 hi.2.2
  have hyc := cell_blend hb.le hb1.le hj.1.1 hj.2.1
  have hyj := cell_blend hb.le hb1.le hj.1.2 hj.2.2
  have hci : central≠ringLabel C i :=
    Ne.symm (owner_ne_central C central hlabels (C.next i))
  have hcj : central≠ringLabel C j :=
    Ne.symm (owner_ne_central C central hlabels (C.next j))
  have hxy := same_positive_ray_support_points_unique h hci hcj hs ht hxc hxi hyc hyj hray
  have hne : centralVertex C central i ≠ centralVertex C central (C.next i) := by
    intro heq
    exact C.next_ne_self (by omega) i
      ((centralVertex_injective C h hR central hlabels hnoTriple heq).symm)
  have howners := (pair_shared_edge_strict_interior_has_exactly_two_owners centers
    h.no_three_collinear hci hne hi.1.1 hi.1.2 hi.2.1 hi.2.2 ha ha1).2.2
  have hjAtX : VoronoiCell centers (ringLabel C j)
      (blend a (centralVertex C central i) (centralVertex C central (C.next i))) := by
    simpa only [hxy] using hyj
  rcases howners _ hjAtX with hjc | hji
  · exact False.elim (hcj hjc.symm)
  · exact (C.next_injective (C.owner_injective hji)).symm

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralCycle
