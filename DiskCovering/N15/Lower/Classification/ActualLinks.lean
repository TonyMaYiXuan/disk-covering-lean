module

public import DiskCovering.N15.Lower.Classification.ActualFilling
public import DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkDegree
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists

@[expose] public section

/-!
The actual neighbor paths and cycles of the same prepared cover.  Global
connectedness and edge multiplicities come from the real outer cycle and
actual Voronoi incidence; the finite path/cycle extraction changes only the
indexing of those original neighbors.
-/

namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder
open scoped BigOperators Classical

noncomputable section

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem radius_lt_half (hρ : ρ < radiusMajorant) : ρ < 1 / 2 :=
  hρ.trans (radiusMajorant_lt_one_third.trans (by norm_num))

abbrev Neighbor (v : Fin D.prepared.m) := {u : Fin D.prepared.m // D.Skeleton.Adj v u}

def neighborLink (v : Fin D.prepared.m) : SimpleGraph (D.Neighbor v) :=
  activeLinkGraph (fun f : D.ActualFace => f.linkTriangle) D.Skeleton v

theorem actual_neighbor_exists (hρ : ρ < radiusMajorant) (v : Fin D.prepared.m) :
    ∃ u, D.Skeleton.Adj v u := by
  have hB := D.ten_le_boundaryCount hρ
  have hBm := D.boundaryCount_le_actual_sites
  have hm : 2 ≤ D.prepared.m := by omega
  have : NeZero D.prepared.m := ⟨by omega⟩
  have : Nontrivial (Fin D.prepared.m) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro he
    have hv := congrArg Fin.val he
    change (0 : ℕ) = 1 at hv
    omega⟩
  have hc : D.Skeleton.Preconnected := by
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact voronoiDualGraph_reachable D.prepared.center D.prepared.normalized a b
  exact hc.exists_adj_of_nontrivial v

/-- Every actual site's link is connected on precisely its actual neighbors. -/
theorem neighborLink_connected (hρ : ρ < radiusMajorant) (v : Fin D.prepared.m) :
    (D.neighborLink v).Connected := by
  apply activeLinkGraph_connected
    (fun f : D.ActualFace => f.linkTriangle) D.Skeleton
    (fun f => f.linkTriangle_valid D.prepared.general_position.no_three) v
    (D.actual_neighbor_exists hρ v)
  exact (DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_connected D.cycle) D.prepared.normalizedCover (radius_lt_half hρ) v

/-- Link degree is the actual number of triangles on the original edge. -/
theorem neighborLink_degree (hρ : ρ < radiusMajorant) (v : Fin D.prepared.m)
    (u : D.Neighbor v) :
    (D.neighborLink v).degree u =
      if ({v,u.val} : Finset (Fin D.prepared.m)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) then 1 else 2 := by
  classical
  have hvu : v ≠ u.val := u.property.1
  rw [neighborLink, activeLinkGraph_degree]
  · rw [triangleLink_degree (fun f : D.ActualFace => f.linkTriangle) D.Skeleton
      v u.val hvu
      (fun f => f.linkTriangle_valid D.prepared.general_position.no_three)
      (by
        intro f g he
        apply Subtype.ext
        simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices] using he)]
    have heq : (Finset.univ.filter (fun f : D.ActualFace =>
        v ∈ f.linkTriangle.vertices ∧ u.val ∈ f.linkTriangle.vertices)) =
        Finset.univ.filter (fun f : D.ActualFace => s(v,u.val) ∈ f.linkTriangle.edges) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_edge]
      exact ⟨fun hf => ⟨hvu, hf⟩, fun hf => hf.2⟩
    rw [heq]
    exact (DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_pair_incidence D.cycle) D.prepared.normalizedCover
      (radius_lt_half hρ) v u.val u.property
  · exact fun f => f.linkTriangle_valid D.prepared.general_position.no_three

/-- An edge incident to an actual inner site is never an outer-cycle edge. -/
theorem inner_edge_not_boundary {v u : Fin D.prepared.m} (hv : D.IsInner v) :
    ({v,u} : Finset (Fin D.prepared.m)) ∉ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) := by
  classical
  intro he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
  have hmem : v ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.cycle) i := by rw [hi]; simp
  simp only [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hv0 | hv1
  · apply hv
    exact (D.cycle.owner_range v).mpr ⟨i,hv0.symm⟩
  · apply hv
    exact (D.cycle.owner_range v).mpr ⟨D.cycle.next i,hv1.symm⟩

/-- The complete actual neighbors of an inner site form one cycle.  The
returned list has no repeated starting point and retains exactly the real
link edges, hence exactly the incident real triangles. -/
theorem inner_neighbor_cycle (hρ : ρ < radiusMajorant)
    (v : Fin D.prepared.m) (hv : D.IsInner v) :
    ∃ xs : List (D.Neighbor v), xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧
      ∀ x y, (D.neighborLink v).Adj x y ↔
        s(x,y) ∈ (cyclePairs xs).map (fun ab => s(ab.1,ab.2)) := by
  classical
  apply exists_ordered_cycle_of_degree_two (D.neighborLink v)
    (D.neighborLink_connected hρ v)
  intro x
  rw [D.neighborLink_degree hρ v x]
  simp only [D.inner_edge_not_boundary hv,ite_false]

/-- The predecessor owner in the very same original boundary cycle. -/
def boundaryPrev (b : Fin D.boundaryCount) : Fin D.boundaryCount :=
  (finRotate D.boundaryCount).symm b

theorem next_boundaryPrev (b : Fin D.boundaryCount) :
    D.cycle.next (D.boundaryPrev b) = b := by
  rw [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]
  exact (finRotate D.boundaryCount).apply_symm_apply b

theorem boundaryPrev_ne_next (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    D.boundaryPrev b ≠ D.cycle.next b := by
  intro he
  have hn := D.next_boundaryPrev b
  rw [he] at hn
  exact D.cycle.next_next_ne_self (by have hc : 10 ≤ D.cycle.count := D.ten_le_boundaryCount hρ; omega) b hn

def boundaryPrevNeighbor (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    D.Neighbor (D.cycle.owner b) :=
  ⟨D.cycle.owner (D.boundaryPrev b), by
    have he := (DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundary_step_adjacent D.cycle) D.prepared.normalizedCover
      (radius_lt_half hρ) (D.boundaryPrev b)
    rw [D.next_boundaryPrev b] at he
    exact he.symm⟩

def boundaryNextNeighbor (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    D.Neighbor (D.cycle.owner b) :=
  ⟨D.cycle.owner (D.cycle.next b), (DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundary_step_adjacent D.cycle)
    D.prepared.normalizedCover (radius_lt_half hρ) b⟩

/-- At an original owner the only degree-one link vertices are its two
original boundary neighbors. -/
theorem boundary_neighbor_outer_iff (hρ : ρ < radiusMajorant)
    (b : Fin D.boundaryCount) (u : D.Neighbor (D.cycle.owner b)) :
    ({D.cycle.owner b,u.val} : Finset (Fin D.prepared.m)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) ↔
      u = D.boundaryPrevNeighbor hρ b ∨ u = D.boundaryNextNeighbor hρ b := by
  classical
  have hnext := D.cycle.neighbor_labels_ne
    (by have hc : 10 ≤ D.cycle.count := D.ten_le_boundaryCount hρ; omega) b
  have hprev : D.cycle.owner (D.boundaryPrev b) ≠ D.cycle.owner b := by
    have he := D.cycle.neighbor_labels_ne
      (by have hc : 10 ≤ D.cycle.count := D.ten_le_boundaryCount hρ; omega) (D.boundaryPrev b)
    simpa only [D.next_boundaryPrev b] using he
  have hu : D.cycle.owner b ≠ u.val := u.property.1
  have he : ({D.cycle.owner b,u.val} : Finset (Fin D.prepared.m)) ∈
      (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) ↔
      s(D.cycle.owner b,u.val) = s(D.cycle.owner b,D.cycle.owner (D.cycle.next b)) ∨
      s(D.cycle.owner b,u.val) = s(D.cycle.owner (D.boundaryPrev b),D.cycle.owner b) := by
    constructor
    · intro hb
      exact ((DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_boundary_edges_at_owner D.cycle) b _).mp
        ⟨by simpa only [Sym2.toFinset_mk_eq] using hb,by simp⟩
    · intro hb
      have hm := ((DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_boundary_edges_at_owner D.cycle) b _).mpr hb
      simpa only [Sym2.toFinset_mk_eq] using hm.1
  rw [he]
  constructor
  · rintro (h | h)
    · rcases Sym2.eq_iff.mp h with ⟨_,hv⟩ | ⟨hv,_⟩
      · exact Or.inr (Subtype.ext hv)
      · exact False.elim (hnext hv)
    · rcases Sym2.eq_iff.mp h with ⟨hv,_⟩ | ⟨_,hv⟩
      · exact False.elim (hprev hv.symm)
      · exact Or.inl (Subtype.ext hv)
  · rintro (rfl | rfl)
    · exact Or.inr (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))
    · exact Or.inl rfl

/-- Every actual boundary owner's complete neighbor link is the path from
its predecessor owner to its successor owner. -/
theorem boundary_neighbor_path (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    ∃ xs : List (D.Neighbor (D.cycle.owner b)),
      xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some (D.boundaryPrevNeighbor hρ b) ∧
      xs.getLast? = some (D.boundaryNextNeighbor hρ b) ∧
      (∀ x, x ∈ xs) ∧
      ∀ x y, (D.neighborLink (D.cycle.owner b)).Adj x y ↔
        s(x,y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2)) := by
  classical
  apply exists_ordered_path_of_endpoint_degrees (D.neighborLink (D.cycle.owner b))
    (D.boundaryPrevNeighbor hρ b) (D.boundaryNextNeighbor hρ b)
  · intro he
    apply D.boundaryPrev_ne_next hρ b
    exact D.cycle.owner_injective (congrArg Subtype.val he)
  · exact D.neighborLink_connected hρ _
  · rw [D.neighborLink_degree hρ]
    have hb := (D.boundary_neighbor_outer_iff hρ b _).mpr (Or.inl rfl)
    simp only [hb,ite_true]
  · rw [D.neighborLink_degree hρ]
    have hb := (D.boundary_neighbor_outer_iff hρ b _).mpr (Or.inr rfl)
    simp only [hb,ite_true]
  · intro x hxp hxn
    rw [D.neighborLink_degree hρ]
    have hb : ({D.cycle.owner b,x.val} : Finset (Fin D.prepared.m)) ∉
        (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) := by
      intro he
      rcases (D.boundary_neighbor_outer_iff hρ b x).mp he with hp | hn
      · exact hxp hp
      · exact hxn hn
    simp only [hb,ite_false]

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
