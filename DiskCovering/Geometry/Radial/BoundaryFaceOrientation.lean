module

public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Radial.RadialFaceExtension
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence
public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding

@[expose] public section

/-!
The positively oriented free edges of the complete actual face family
are exactly the original boundary-owner cycle, in its positive order.

At a real boundary switch the derivative of the two squared distances
fixes the sign of the oriented owner edge.  The empty-circle witness of
its actual triangle then fixes its third site on the left.  This supplies
the orientation needed to pass winding through a family of actual faces;
neither a polygon embedding nor an outer-face orientation is an input.
-/

namespace DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.Geometry.Basic (cross dot no_bisector_tangent_to_unit_boundary sqNorm sqNorm_nonneg unitDisk_iff vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization Basic.VectorAngle
open UnitDiskVoronoi.RadialBoundaryCycle UnitDiskVoronoi.RadialCycleNeighbors
open UnitDiskVoronoi.RadialBoundaryVertices UnitDiskVoronoi.RadialFaceExtension
open UnitDiskVoronoi.BoundaryFaceIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open FiniteComplex.FiniteBoundaryIntegral CentralPatch.CentralPatchIncidence
open scoped Topology BigOperators
noncomputable section

theorem switch_cross_negative {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2)
    (i : Fin C.count) :
    cross (vsub (c (C.owner (C.next i))) (c (C.owner i))) (C.switch i)<0 := by
  let a:=C.owner i
  let b:=C.owner (C.next i)
  let u:=C.turns i.succ
  let s:=C.turns i.castSucc
  have hab : a≠b := C.neighbor_labels_ne (by have hh:=C.seven_le_count h hr; omega) i
  have hcells:=C.switch_cells i
  have hdist : sqDist (boundaryPoint u) (c a)=sqDist (boundaryPoint u) (c b) :=
    le_antisymm (hcells.1.2 b) (hcells.2.2 a)
  have htie : boundaryDistanceDifference c a b u=0 := sub_eq_zero.mpr hdist
  have hunit (j : Fin n) : inUnitDisk (c j) := by
    apply (unitDisk_iff _).mpr
    nlinarith [h.radial_wall j,sq_nonneg r]
  have hne : cross (vsub (c b) (c a)) (boundaryPoint u)≠0 := by
    intro hz
    exact no_bisector_tangent_to_unit_boundary (hunit a) (hunit b)
      (h.distinct.ne hab) (boundaryPoint_sqNorm u) hz hdist
  change cross (vsub (c b) (c a)) (boundaryPoint u)<0
  by_contra hnot
  have hpos : 0<cross (vsub (c b) (c a)) (boundaryPoint u) :=
    lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
  have hderiv : deriv (boundaryDistanceDifference c a b) u<0 := by
    rw [(hasDerivAt_boundaryDistanceDifference c a b u).deriv]
    exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hpos
  have hsign:=eventually_nhdsWithin_sign_eq_of_deriv_neg hderiv htie
  have hsu : s<u := by have hh:=C.arc_span_pos i; dsimp [s,u]; linarith
  have hleft : ∀ᶠ t in nhdsWithin u (Set.Iio u),s<t :=
    (show ∀ᶠ t in nhds u, s<t from Ioi_mem_nhds hsu).filter_mono nhdsWithin_le_nhds
  have hlocal : ∀ᶠ t in nhdsWithin u (Set.Iio u),
      SignType.sign (boundaryDistanceDifference c a b t)=SignType.sign (u-t) ∧
        s<t ∧ t<u := by
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds,hleft,self_mem_nhdsWithin]
      with t ht hs hu
    exact ⟨ht,hs,hu⟩
  have : Filter.NeBot (nhdsWithin u (Set.Iio u)) := inferInstance
  obtain ⟨t,ht⟩:=hlocal.exists
  have hfpos : 0<boundaryDistanceDifference c a b t := by
    apply sign_eq_one_iff.mp
    rw [ht.1]
    exact sign_eq_one_iff.mpr (sub_pos.mpr ht.2.2)
  have hown:=C.owns_arc i t ⟨ht.2.1.le,ht.2.2.le⟩
  have hfle : boundaryDistanceDifference c a b t≤0 := sub_nonpos.mpr (hown.2 b)
  linarith

/-- A strict interior point is on the inward side of every unit tangent. -/
private theorem inward_dot_pos {q w : Point} (hq : sqNorm q=1)
    (hw : sqNorm w<1) : 0<dot q (vsub q w) := by
  have hn:=sqNorm_nonneg (vsub q w)
  have he : sqNorm (vsub q w)=sqNorm q+sqNorm w-2*dot q w := by
    dsimp [sqNorm,vsub,dot]; ring
  have hd : dot q (vsub q w)=sqNorm q-dot q w := by
    dsimp [sqNorm,vsub,dot]; ring
  rw [he,hq] at hn
  rw [hd,hq]
  linarith

theorem boundary_face_third_left {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2)
    (i : Fin C.count) (f : VoronoiFace c) {k : Fin n}
    (ha : C.owner i∈f.val) (hb : C.owner (C.next i)∈f.val)
    (hk : k∈f.val) (hka : k≠C.owner i) (hkb : k≠C.owner (C.next i)) :
    0<orient (c (C.owner i)) (c (C.owner (C.next i))) (c k) := by
  let a:=C.owner i
  let b:=C.owner (C.next i)
  let q:=C.switch i
  let w:=f.witness
  let d:=vsub (c b) (c a)
  let v:=vsub q w
  let x:=vsub (c k) (c a)
  have hab : a≠b := C.neighbor_labels_ne (by have hh:=C.seven_le_count h hr; omega) i
  have hqa:= (C.switch_cells i).1
  have hqb:= (C.switch_cells i).2
  have hwa:= f.witness_mem h.no_three_collinear (C.owner i) ha
  have hwb:= f.witness_mem h.no_three_collinear (C.owner (C.next i)) hb
  have hwk:= f.witness_mem h.no_three_collinear k hk
  have hqnorm : sqNorm q=1 := C.switch_unit i
  have hwnorm : sqNorm w<1 :=
    (triple_voronoi_tie_is_trivalent_interior c h.no_three_collinear
      h.no_four_cocircular h.no_boundary_circumcenter hab hkb.symm hka.symm
      hwa hwb hwk).1
  have hqstrict : sqDist q (c a)<sqDist q (c k) := by
    apply lt_of_le_of_ne (hqa.2 k)
    intro heq
    have hqk : VoronoiCell c k q := ⟨hqa.1,fun j=>by rw [←heq]; exact hqa.2 j⟩
    rcases boundary_switch_owners h hab hqnorm hqa hqb k hqk with he | he
    · exact hka he
    · exact hkb he
  have hqab : sqDist q (c a)=sqDist q (c b) := le_antisymm (hqa.2 b) (hqb.2 a)
  have hwab : sqDist w (c a)=sqDist w (c b) := le_antisymm (hwa.2 b) (hwb.2 a)
  have hwak : sqDist w (c a)=sqDist w (c k) := le_antisymm (hwa.2 k) (hwk.2 a)
  have hdv : dot d v=0 := by
    have hid : 2*dot d v=(sqDist q (c a)-sqDist q (c b))-
        (sqDist w (c a)-sqDist w (c b)) := by
      dsimp [d,v,dot,vsub,sqDist,sqNorm]; ring
    rw [hqab,hwab] at hid
    linarith
  have hvx : dot v x<0 := by
    have hid : 2*dot v x=(sqDist q (c a)-sqDist q (c k))-
        (sqDist w (c a)-sqDist w (c k)) := by
      dsimp [x,v,dot,vsub,sqDist,sqNorm]; ring
    rw [hwak] at hid
    linarith
  have hqv : 0<dot q v := inward_dot_pos hqnorm hwnorm
  have hdq : cross d q<0 := switch_cross_negative C h hr i
  have hid : dot q v*cross d x-cross d q*dot v x=dot d v*cross q x := by
    dsimp [dot,cross]; ring
  rw [hdv,zero_mul] at hid
  have hprod:=mul_pos_of_neg_of_neg hdq hvx
  have hdx : 0<cross d x := by nlinarith
  exact hdx

theorem directed_edge_of_third_left {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) {a b k : Fin n}
    (hab : a≠b) (hak : a≠k) (hbk : b≠k)
    (ha : a∈f.val) (hb : b∈f.val) (hk : k∈f.val)
    (hleft : 0<orient (c a) (c b) (c k)) :
    (a,b)∈directedEdges (positiveTriangle f) := by
  have hor:=(directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c)
    (positiveTriangle f) (positiveTriangle_valid h f) a b).mpr
    ⟨hab,by simpa only [positiveTriangle_vertices] using ha,
      by simpa only [positiveTriangle_vertices] using hb⟩
  rcases hor with hdir | hrev
  · exact hdir
  · obtain ⟨d,hd,_,_,_,had,hbd,hpos⟩:=directed_edge_owners h f hrev
    have hvertices:=face_vertices_of_three h f hab hak hbk ha hb hk
    rw [hvertices] at hd
    have hdk : d=k := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with hd | hd | hd
      · exact False.elim (had hd.symm)
      · exact False.elim (hbd hd.symm)
      · exact hd
    subst d
    have hid : orient (c b) (c a) (c k)= -orient (c a) (c b) (c k) := by
      dsimp [orient,vsub,cross]; ring
    rw [hid] at hpos
    linarith

theorem boundary_face_directed {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2)
    (i : Fin C.count) (f : VoronoiFace c)
    (ha : C.owner i∈f.val) (hb : C.owner (C.next i)∈f.val) :
    (C.owner i,C.owner (C.next i))∈directedEdges (positiveTriangle f) := by
  obtain ⟨k,hk,hka,hkb⟩:=face_exists_third_label f (C.owner i) (C.owner (C.next i))
  exact directed_edge_of_third_left h f
    (C.neighbor_labels_ne (by have hh:=C.seven_le_count h hr; omega) i)
    hka.symm hkb.symm ha hb hk (boundary_face_third_left C h hr i f ha hb hk hka hkb)

def outerEdges {n : ℕ} {c : Fin n→Point} (C : BoundaryCycle c) : Finset (Fin n×Fin n) :=
  Finset.univ.image (fun i=>(C.owner i,C.owner (C.next i)))

theorem outer_edge_face {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2)
    (i : Fin C.count) :
    ∃ f : VoronoiFace c,(C.owner i,C.owner (C.next i))∈directedEdges (positiveTriangle f) := by
  have hab:=C.neighbor_labels_ne (by have hh:=C.seven_le_count h hr; omega) i
  obtain ⟨w,k,_,hka,hkb,hwa,hwb,hwk⟩:=boundary_switch_has_inner_triple h hr hab
    (C.switch_unit i) (C.switch_cells i).1 (C.switch_cells i).2
  obtain ⟨f,hf,_⟩:=triple_voronoi_tie_mem_faces c h.no_three_collinear
    hab hkb.symm hka.symm hwa hwb hwk
  exact ⟨f,boundary_face_directed C h hr i f (by rw [hf]; simp) (by rw [hf]; simp)⟩

/-- Complete actual face incidence, with the same orientation as the
unwrapped actual boundary arcs. -/
theorem full_boundary_eq_outer {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2) :
    boundaryEdges (Finset.univ : Finset (VoronoiFace c))
      (fun f=>directedEdges (positiveTriangle f))=outerEdges C := by
  classical
  ext e
  rcases e with ⟨a,b⟩
  constructor
  · intro he
    have hh:=Finset.mem_filter.mp he
    obtain ⟨f,_,hef⟩:=Finset.mem_biUnion.mp hh.1
    obtain ⟨_,_,ha,hb,hab,_,_,_⟩:=directed_edge_owners h f hef
    obtain hbound | ⟨g,hgf,hga,hgb⟩:=face_pair_boundary_or_second h f ha hb hab
    · obtain ⟨q,hq,hqa,hqb⟩:=hbound
      obtain ⟨i,hqi⟩:=C.shared_unit_point_is_switch h hab hq hqa hqb
      rw [hqi] at hqa hqb
      have hn:=C.neighbor_labels_ne (by have hh:=C.seven_le_count h hr; omega) i
      have howners:=boundary_switch_owners h hn (C.switch_unit i)
        (C.switch_cells i).1 (C.switch_cells i).2
      rcases howners a hqa with hai | hai <;> rcases howners b hqb with hbi | hbi
      · exact False.elim (hab (hai.trans hbi.symm))
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [hai,hbi]⟩
      · have hdir:=boundary_face_directed C h hr i f (by simpa [hbi] using hb)
          (by simpa [hai] using ha)
        exact False.elim ((positive_no_reverse h f hef) (by simpa [hai,hbi] using hdir))
      · exact False.elim (hab (hai.trans hbi.symm))
    · have hor:=(directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c)
        (positiveTriangle g) (positiveTriangle_valid h g) a b).mpr
        ⟨hab,by simpa only [positiveTriangle_vertices] using hga,
          by simpa only [positiveTriangle_vertices] using hgb⟩
      rcases hor with hsame | hreverse
      · exact False.elim (hgf (directed_edge_unique h g f (a,b) hsame hef))
      · exact False.elim (hh.2 (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hreverse⟩))
  · intro he
    obtain ⟨i,_,hei⟩:=Finset.mem_image.mp he
    cases hei
    obtain ⟨f,hf⟩:=outer_edge_face C h hr i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hf⟩,?_⟩
    intro hrev
    obtain ⟨g,_,hg⟩:=Finset.mem_biUnion.mp hrev
    obtain ⟨_,_,hgb,hga,_,_,_,_⟩:=directed_edge_owners h g hg
    have hd:=boundary_face_directed C h hr i g hga hgb
    exact positive_no_reverse h g hd hg

theorem outer_turn_one {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r<1/2) :
    (∑ e∈outerEdges C,Basic.SignedAngle.turn (c e.1) (c e.2))=1 := by
  classical
  rw [outerEdges,Finset.sum_image]
  · exact DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C h hr
  · intro i _ j _ hij
    exact C.owner_injective (congrArg Prod.fst hij)


end
end DiskCovering.Geometry.Radial.BoundaryFaceOrientation
