module

public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.Geometry.Rod.PositiveCycle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary

@[expose] public section

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (blend cross length vsub)

open Rod.FiniteDirectedCycles FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace RadialStrictVoronoiCover
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (B Face boundary boundaryOwners center distinct interiorSites m normalizedCover owner_iff owner_injective witness witness_nearest)
open DiskCovering.Geometry.Basic (blend cross length vsub)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def IIIfaces : Finset D.Face := by
  classical
  exact Finset.univ.filter (fun f => ∀ i ∈ f.val, i ∉ D.boundaryOwners)

theorem mem_IIIfaces (f : D.Face) :
    f ∈ (IIIfaces D) ↔ ∀ i ∈ f.val, i ∉ D.boundaryOwners := by
  classical
  simp [IIIfaces]

def IIIboundary : Finset (Fin D.m × Fin D.m) := actualDirectedBoundary (IIIfaces D)

theorem IIIboundary_balanced : Balanced (IIIboundary D) := by
  intro v
  exact actualDirectedBoundary_balanced D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three (IIIfaces D) v

theorem IIIboundary_simple :
    (∀ e ∈ (IIIboundary D), e.1 ≠ e.2) ∧
    (∀ e ∈ (IIIboundary D), e.swap ∉ (IIIboundary D)) :=
  actualDirectedBoundary_simple D.prepared.general_position.no_three (IIIfaces D)

theorem IIIboundary_endpoints (e : Fin D.m × Fin D.m) (he : e ∈ (IIIboundary D)) :
    e.1 ∉ D.boundaryOwners ∧ e.2 ∉ D.boundaryOwners := by
  have hall : e ∈ actualDirectedEdges (IIIfaces D) := (Finset.mem_filter.mp he).1
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp hall
  obtain ⟨_, k, _, _, hi, hj, _, _⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side D.prepared.general_position.no_three f e hef
  exact ⟨((mem_IIIfaces D) f).mp hf e.1 hi, ((mem_IIIfaces D) f).mp hf e.2 hj⟩

/-- Positive orientation and actual nearest-point geometry on both sides of
one surviving edge.  Both faces are members of the complete actual face set.
-/
structure ActualIIISupport (e : Fin D.m × Fin D.m) where
  inside : D.Face
  outside : D.Face
  innerThird : Fin D.m
  owner : Fin D.B
  edge_ne : e.1 ≠ e.2
  inside_eq : inside.val = {e.1, e.2, innerThird}
  outside_eq : outside.val = {e.1, e.2, D.boundary.owner owner}
  insideIII : inside ∈ (IIIfaces D)
  inner_side_positive :
    0 < cross (vsub (D.center e.2) (D.center e.1))
      (vsub (D.center innerThird) (D.center e.1))
  owner_side_negative :
    cross (vsub (D.center e.2) (D.center e.1))
      (vsub (D.center (D.boundary.owner owner)) (D.center e.1)) < 0

/-- Full local III-to-IIO transport from a reduced actual face boundary.
The second actual face is supplied by the interior Voronoi edge theorem;
its third vertex must be a true owner because reverse III edges were removed.
-/
theorem IIIboundary_support (e : Fin D.m × Fin D.m) (he : e ∈ (IIIboundary D)) :
    Nonempty ((ActualIIISupport D) e) := by
  classical
  have hall : e ∈ actualDirectedEdges (IIIfaces D) := (Finset.mem_filter.mp he).1
  have hreverse : e.swap ∉ actualDirectedEdges (IIIfaces D) :=
    (Finset.mem_filter.mp he).2
  obtain ⟨f, hfIII, hef⟩ := Finset.mem_biUnion.mp hall
  obtain ⟨hij, k, hik, hjk, hif, hjf, hkf, hleft⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side D.prepared.general_position.no_three f e hef
  have hiInner := ((mem_IIIfaces D) f).mp hfIII e.1 hif
  have hjInner := ((mem_IIIfaces D) f).mp hfIII e.2 hjf
  obtain ⟨g, hgf, hig, hjg⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
    D.normalizedCover hiInner f hif hjf hij
  have hgNotIII : g ∉ (IIIfaces D) := by
    intro hgIII
    rcases (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_iff_pair g e hij).mpr ⟨hig, hjg⟩ with hge | hgrev
    · exact hgf (positive_actual_edge_unique D.distinct
        D.prepared.general_position.no_three D.prepared.general_position.no_four
        D.prepared.general_position.no_boundary_three g f e hge hef)
    · exact hreverse (Finset.mem_biUnion.mpr ⟨g, hgIII, hgrev⟩)
  obtain ⟨l, hlg, hli, hlj⟩ := face_exists_third_label g e.1 e.2
  have hgval : g.val = {e.1, e.2, l} :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members g hij hli.symm hlj.symm hig hjg hlg
  have hlOwner : l ∈ D.boundaryOwners := by
    by_contra hlInner
    apply hgNotIII
    apply ((mem_IIIfaces D) g).mpr
    intro t ht
    rw [hgval] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hiInner
    · exact hjInner
    · exact hlInner
  obtain ⟨o, ho⟩ := (D.owner_iff l).mp hlOwner
  have hopposite := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.distinct_shared_pair_opposite D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three f g hgf.symm
    hij hik hjk hli.symm hlj.symm hif hjf hkf hig hjg hlg
  have hright : cross (vsub (D.center e.2) (D.center e.1))
      (vsub (D.center l) (D.center e.1)) < 0 := by
    by_contra! hnonneg
    have hprod := mul_nonneg hleft.le hnonneg
    exact not_lt_of_ge hprod hopposite
  refine ⟨{
    inside := f
    outside := g
    innerThird := k
    owner := o
    edge_ne := hij
    inside_eq := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hij hik hjk hif hjf hkf
    outside_eq := ?_
    insideIII := hfIII
    inner_side_positive := hleft
    owner_side_negative := ?_ }⟩
  · simpa only [ho] using hgval
  · simpa only [ho] using hright

theorem IIIboundary_actual_edge (e : Fin D.m × Fin D.m)
    (he : e ∈ (IIIboundary D)) : voronoiDualGraph D.center e.1 e.2 := by
  obtain ⟨S⟩ := (IIIboundary_support D) e he
  have hi : e.1 ∈ S.inside.val := by rw [S.inside_eq]; simp
  have hj : e.2 ∈ S.inside.val := by rw [S.inside_eq]; simp
  exact ⟨S.edge_ne, D.witness S.inside,
    D.witness_nearest S.inside hi, D.witness_nearest S.inside hj⟩

theorem IIIboundary_positive_area (hIII : (IIIfaces D).Nonempty) :
    0 < ∑ e ∈ (IIIboundary D), cross (D.center e.1) (D.center e.2) := by
  change 0 < ∑ e ∈ actualDirectedBoundary (IIIfaces D),
    cross (D.center e.1) (D.center e.2)
  rw [actualDirectedBoundary_sum D.distinct D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    (IIIfaces D) (fun e => cross (D.center e.1) (D.center e.2))
    (by intro e; dsimp [cross]; ring)]
  exact Finset.sum_pos (fun f _ =>
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positive_edges_area D.prepared.general_position.no_three f) hIII

/-- A physically supported simple cycle, with positive signed area.
No assertion about the location of the origin is part of this type. -/
structure ActualSupportedCycle where
  cycle : SimpleCycle (IIIboundary D)
  positive_area : 0 < ∑ i : Fin cycle.length,
    cross (D.center (cycle.vertex i))
      (D.center (cycle.vertex (finRotate cycle.length i)))

theorem supported_cycle_of_III_nonempty (hIII : (IIIfaces D).Nonempty) :
    Nonempty (ActualSupportedCycle D) := by
  obtain ⟨c, hc⟩ := exists_positive_weight_cycle (IIIboundary D)
    (fun i j => cross (D.center i) (D.center j))
    (IIIboundary_balanced D) ((IIIboundary_positive_area D) hIII)
  exact ⟨⟨c, hc⟩⟩

namespace ActualSupportedCycle
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (boundary boundaryOwners center distinct interiorSites owner_injective)
open DiskCovering.Geometry.Basic (blend length)

variable {D : RadialStrictVoronoiCover n R} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualSupportedCycle D))

def support (i : Fin C.cycle.length) :
    (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualIIISupport D) (C.cycle.vertex i, C.cycle.vertex (finRotate C.cycle.length i)) :=
  Classical.choice ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_support D) _ (C.cycle.edge_mem i))

theorem three_le_length : 3 ≤ C.cycle.length := by
  apply C.cycle.length_ge_three
  · intro i hi
    exact (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 (i, i) hi rfl
  · intro i j hij hji
    exact (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 (i, j) hij hji

theorem vertex_is_interior (i : Fin C.cycle.length) :
    C.cycle.vertex i ∉ D.boundaryOwners :=
  ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_endpoints D) _ (C.cycle.edge_mem i)).1

theorem length_le_interior_sites : C.cycle.length ≤ D.interiorSites.card := by
  classical
  have hsub : Finset.univ.image C.cycle.vertex ⊆ D.interiorSites := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C.vertex_is_interior i⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ C.cycle.vertex_injective] at h
  simpa using h

/-- Owner reuse is literal equality in the original boundary-owner list. -/
theorem same_physical_owner_iff (i j : Fin C.cycle.length) :
    D.center (D.boundary.owner (C.support i).owner) =
      D.center (D.boundary.owner (C.support j).owner) ↔
        (C.support i).owner = (C.support j).owner := by
  constructor
  · intro h
    exact D.owner_injective (D.distinct h)
  · intro h
    rw [h]

theorem nonadjacent_edges_do_not_cross {i j : Fin C.cycle.length}
    (hii : i ≠ j) (hinext : i ≠ finRotate C.cycle.length j)
    (hnexti : finRotate C.cycle.length i ≠ j)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    blend a (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≠
    blend b (D.center (C.cycle.vertex j))
      (D.center (C.cycle.vertex (finRotate C.cycle.length j))) := by
  intro hcross
  have hi := (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem i)
  have hj := (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem j)
  rcases voronoiDualGraph_segment_intersection_shares_endpoint D.center D.distinct
      D.prepared.general_position.no_three D.prepared.general_position.no_four
      hi hj ha0 ha1 hb0 hb1 hcross with h | h | h | h
  · exact hii (C.cycle.vertex_injective h)
  · exact hinext (C.cycle.vertex_injective h)
  · exact hnexti (C.cycle.vertex_injective h)
  · exact hii ((finRotate C.cycle.length).injective (C.cycle.vertex_injective h))

end ActualSupportedCycle
end RadialStrictVoronoiCover

end
end DiskCovering.Geometry.UnitDiskVoronoi
