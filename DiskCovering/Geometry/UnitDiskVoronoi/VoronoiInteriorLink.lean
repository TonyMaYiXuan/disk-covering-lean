module

public import DiskCovering.Geometry.CentralPatch.ConvexFrontierConnected
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkFaces
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists

@[expose] public section

/-!
Actual ordered links of interior Voronoi sites.

The skeleton and triangles retain the original site and face labels.
Connectedness comes from the connected frontier of the real compact convex
cell and its finite closed cover by shared-cell edges.  A common point of
two such edges is an actual triple-owner face.  True edge endpoints give
exactly two incident faces and hence degree two.  The common finite graph
theorems then supply a spanning ordered cycle and its exact face list.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.Basic (blend length sqNorm unitDisk_iff)
open Radial.RadialNormalization FiniteComplex.FiniteLinkEuler
open scoped Classical
noncomputable section

def siteGraph {n : ℕ} (centers : Fin n → Point) : SimpleGraph (Fin n) where
  Adj := VoronoiAdjacent centers
  symm := ⟨by
    intro i j h
    obtain ⟨hne, p, hi, hj⟩ := h
    exact ⟨Ne.symm hne, p, hj, hi⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

def faceTriangle {n : ℕ} {centers : Fin n → Point} (f : VoronoiFace centers) :
    Triangle (Fin n) := ⟨f.labels 0, f.labels 1, f.labels 2⟩

@[simp] theorem faceTriangle_vertices {n : ℕ} {centers : Fin n → Point}
    (f : VoronoiFace centers) : (faceTriangle f).vertices = f.val := by
  ext j
  simp only [faceTriangle, FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton]
  exact (f.mem_iff_labels j).symm

theorem faceTriangle_valid {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (f : VoronoiFace centers) :
    (faceTriangle f).Valid (siteGraph centers) :=
  ⟨f.edge_is_voronoi_adjacent h.no_three_collinear 0 1 (by decide),
    f.edge_is_voronoi_adjacent h.no_three_collinear 1 2 (by decide),
    f.edge_is_voronoi_adjacent h.no_three_collinear 2 0 (by decide)⟩

theorem faceTriangle_unique {n : ℕ} {centers : Fin n → Point}
    (f g : VoronoiFace centers) (he : (faceTriangle f).vertices = (faceTriangle g).vertices) :
    f = g := by
  apply Subtype.ext
  simpa only [faceTriangle_vertices] using he

abbrev Neighbor {n : ℕ} (centers : Fin n → Point) (i : Fin n) :=
  {j : Fin n // VoronoiAdjacent centers i j}

def activeLink {n : ℕ} (centers : Fin n → Point) (i : Fin n) :
    SimpleGraph (Neighbor centers i) :=
  activeLinkGraph (faceTriangle (centers := centers)) (siteGraph centers) i

theorem activeLink_adj_iff {n : ℕ} {centers : Fin n → Point} {i : Fin n}
    (a b : Neighbor centers i) :
    (activeLink centers i).Adj a b ↔
      a ≠ b ∧ ∃ f : VoronoiFace centers, i ∈ f.val ∧ a.val ∈ f.val ∧ b.val ∈ f.val := by
  change (a.val ≠ b.val ∧ a.val ≠ i ∧ b.val ≠ i ∧
    ∃ f, i ∈ (faceTriangle f).vertices ∧ a.val ∈ (faceTriangle f).vertices ∧
      b.val ∈ (faceTriangle f).vertices) ↔ _
  simp only [faceTriangle_vertices]
  constructor
  · rintro ⟨hab, _, _, f, hi, ha, hb⟩
    exact ⟨fun he => hab (congrArg Subtype.val he), f, hi, ha, hb⟩
  · rintro ⟨hab, f, hi, ha, hb⟩
    exact ⟨fun he => hab (Subtype.ext he), Ne.symm a.property.1,
      Ne.symm b.property.1, f, hi, ha, hb⟩

theorem cell_convex {n : ℕ} (centers : Fin n → Point) (i : Fin n) :
    Convex ℝ {p : Point | VoronoiCell centers i p} := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  have hb' : b = 1-a := by linarith
  subst b
  have ha1 : a ≤ 1 := by linarith
  have he : a • p+(1-a) • q = blend a p q := by
    apply Prod.ext <;> simp [blend]
  rw [he]
  exact cell_blend ha ha1 hp hq

theorem cell_frontier_connected {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (i : Fin n) :
    IsConnected (frontier {p : Point | VoronoiCell centers i p}) := by
  have hinside : ∀ j, sqNorm (centers j) < 1 := by
    intro j
    nlinarith [h.radial_wall j, sq_nonneg r]
  obtain ⟨u, hu⟩ := interior_center_fullDimensional centers h.distinct hinside i
  exact CentralPatch.ConvexFrontierConnected.frontier_isConnected
    (CentralPatch.StarBoundaryCover.voronoiCell_isCompact centers i) (cell_convex centers i) hu

/-- A point shared with a distinct cell is on the actual topological
frontier.  A small movement toward the other actual center rules out an
interior point of the first cell. -/
theorem shared_point_frontier {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i j : Fin n} (hij : i ≠ j) {p : Point}
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    p ∈ frontier {x : Point | VoronoiCell centers i x} := by
  refine ⟨?_, ?_⟩
  · rw [(voronoiCell_isClosed centers i).closure_eq]
    exact hi
  · intro hint
    let f : ℝ → Point := fun t => blend t (centers j) p
    let U : Set ℝ := f ⁻¹' interior {x : Point | VoronoiCell centers i x}
    have hf : Continuous f := by
      dsimp [f, blend]
      fun_prop
    have hU : IsOpen U := isOpen_interior.preimage hf
    have h0 : (0 : ℝ) ∈ U := by simpa [U, f, blend] using hint
    obtain ⟨t, ht, ht1, htU⟩ :=
      Circle.CircleArcConvexity.exists_right_mem_open hU h0 (by norm_num : (0 : ℝ) < 1)
    have hunit : ∀ k, inUnitDisk (centers k) := by
      intro k
      apply (unitDisk_iff _).mpr
      nlinarith [h.radial_wall k, sq_nonneg r]
    have hstrict := strict_cell_blend ht ht1.le
      (center_strict_nearest h.distinct hunit j) hj
    have htInt : f t ∈ interior {x : Point | VoronoiCell centers i x} := htU
    have htcell : f t ∈ {x : Point | VoronoiCell centers i x} := interior_subset htInt
    exact not_lt_of_ge (htcell.2 j) (hstrict.2 i hij)

theorem activeLink_adj_of_shared_point {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i : Fin n} {a b : Neighbor centers i}
    (hab : a ≠ b) {p : Point} (hi : VoronoiCell centers i p)
    (ha : VoronoiCell centers a.val p) (hb : VoronoiCell centers b.val p) :
    (activeLink centers i).Adj a b := by
  have hab' : a.val ≠ b.val := fun he => hab (Subtype.ext he)
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
    a.property.1 hab' b.property.1 hi ha hb
  apply (activeLink_adj_iff a b).mpr
  exact ⟨hab, f, by rw [hf]; simp, by rw [hf]; simp, by rw [hf]; simp⟩

/-- Connectedness is constructed from the real convex-cell frontier; it
is not an interface assumption about an abstract link graph. -/
theorem activeLink_connected {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i : Fin n}
    (hi : i ∉ unitBoundaryCells centers) : (activeLink centers i).Connected := by
  classical
  have hfront := cell_frontier_connected h i
  obtain ⟨p0, hp0⟩ := hfront.nonempty
  obtain ⟨j, hj, _⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_has_neighbor hi hp0
  let : Nonempty (Neighbor centers i) :=
    ⟨⟨j, DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj⟩⟩
  refine ⟨?_⟩
  intro a b
  by_contra hnot
  let Reach : Neighbor centers i → Prop := fun j => (activeLink centers i).Reachable a j
  let Edge : Neighbor centers i → Set Point :=
    fun j => {p | VoronoiCell centers i p ∧ VoronoiCell centers j.val p}
  let A : Set Point := ⋃ j, if Reach j then Edge j else ∅
  let B : Set Point := ⋃ j, if Reach j then ∅ else Edge j
  have hEdge (j : Neighbor centers i) : IsClosed (Edge j) :=
    (voronoiCell_isClosed centers i).inter (voronoiCell_isClosed centers j.val)
  have hA : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Reach j <;> simp [hj, hEdge]
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Reach j <;> simp [hj, hEdge]
  have hcover : frontier {p : Point | VoronoiCell centers i p} ⊆ A ∪ B := by
    intro p hp
    have hpi : VoronoiCell centers i p := by
      have hh := hp.1
      rwa [(voronoiCell_isClosed centers i).closure_eq] at hh
    obtain ⟨j, hj, hpj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_has_neighbor hi hp
    let j' : Neighbor centers i := ⟨j, DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj⟩
    by_cases hr : Reach j'
    · left
      apply Set.mem_iUnion.mpr
      exact ⟨j', by simp [hr, Edge, j', hpi, hpj]⟩
    · right
      apply Set.mem_iUnion.mpr
      exact ⟨j', by simp [hr, Edge, j', hpi, hpj]⟩
  have hAne : (frontier {p : Point | VoronoiCell centers i p} ∩ A).Nonempty := by
    obtain ⟨p, hpi, hpa⟩ := a.property.2
    refine ⟨p, shared_point_frontier h a.property.1 hpi hpa, ?_⟩
    apply Set.mem_iUnion.mpr
    exact ⟨a, by simp [Reach, Edge, hpi, hpa]⟩
  have hBne : (frontier {p : Point | VoronoiCell centers i p} ∩ B).Nonempty := by
    obtain ⟨p, hpi, hpb⟩ := b.property.2
    refine ⟨p, shared_point_frontier h b.property.1 hpi hpb, ?_⟩
    apply Set.mem_iUnion.mpr
    exact ⟨b, by simp [Reach, Edge, hnot, hpi, hpb]⟩
  obtain ⟨p, _, hpA, hpB⟩ := (isPreconnected_closed_iff.mp hfront.2) A B hA hB hcover hAne hBne
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hpA
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hpB
  by_cases hrx : Reach x
  · by_cases hry : Reach y
    · simp [hry] at hy
    · have hpx : VoronoiCell centers i p ∧ VoronoiCell centers x.val p := by
        simpa [hrx, Edge] using hx
      have hpy : VoronoiCell centers i p ∧ VoronoiCell centers y.val p := by
        simpa [hry, Edge] using hy
      have hxy : x ≠ y := by intro he; exact hry (he ▸ hrx)
      have hedge := activeLink_adj_of_shared_point h hxy hpx.1 hpx.2 hpy.2
      exact hry (hrx.trans hedge.reachable)
  · simp [hrx] at hx

/-- The true interior edge has exactly two original face labels. -/
theorem interior_pair_faces_card {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i j : Fin n}
    (hi : i ∉ unitBoundaryCells centers) (hij : VoronoiAdjacent centers i j) :
    (Finset.univ.filter (fun f : VoronoiFace centers => i ∈ f.val ∧ j ∈ f.val)).card = 2 := by
  classical
  let Q : Finset (VoronoiFace centers) :=
    Finset.univ.filter (fun f => i ∈ f.val ∧ j ∈ f.val)
  have himage : Q.image Subtype.val = voronoiPairFaces centers i j := by
    ext s
    constructor
    · intro hs
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨f.prop, (Finset.mem_filter.mp hf).2⟩
    · intro hs
      have hh := Finset.mem_filter.mp hs
      let f : VoronoiFace centers := ⟨s, hh.1⟩
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩, rfl⟩
  have hinj : Set.InjOn (Subtype.val : VoronoiFace centers → Finset (Fin n)) Q := by
    intro f _ g _ he
    exact Subtype.ext he
  have hcard : (Q.image Subtype.val).card = Q.card := Finset.card_image_of_injOn hinj
  have hupper : Q.card ≤ 2 := by
    rw [← hcard, himage]
    exact voronoiPairFaces_card_le_two centers h.distinct h.no_three_collinear
      h.no_four_cocircular h.no_boundary_circumcenter hij.1
  obtain ⟨f, hfi, hfj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face h hi
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hij)
  obtain ⟨g, hgf, hgi, hgj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face h hi f hfi hfj hij.1
  have hsub : ({f,g} : Finset (VoronoiFace centers)) ⊆ Q := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi, hfj⟩
    · have he : k = g := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi, hgj⟩
  have hlower : 2 ≤ Q.card := by
    have hh := Finset.card_le_card hsub
    simpa [hgf, Ne.symm hgf] using hh
  exact le_antisymm hupper hlower

theorem activeLink_degree_two {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i : Fin n}
    (hi : i ∉ unitBoundaryCells centers) (a : Neighbor centers i) :
    (activeLink centers i).degree a = 2 := by
  classical
  calc
    _ = (triangleLinkGraph (faceTriangle (centers := centers)) i).degree a.val :=
      activeLinkGraph_degree (faceTriangle (centers := centers)) (siteGraph centers)
        (faceTriangle_valid h) i a
    _ = (Finset.univ.filter
        (fun f : VoronoiFace centers => i ∈ f.val ∧ a.val ∈ f.val)).card := by
      simpa only [faceTriangle_vertices] using
        triangleLink_degree (faceTriangle (centers := centers)) (siteGraph centers)
          i a.val a.property.1 (faceTriangle_valid h) faceTriangle_unique
    _ = 2 := interior_pair_faces_card h hi a.property

/-- A literal cyclic list of all and only actual neighbors, and all and
only original incident faces.  The list does not repeat its first vertex;
`cyclePairs` explicitly supplies the last-to-first pair. -/
theorem exists_ordered_internal_link {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i : Fin n} (hi : i ∉ unitBoundaryCells centers) :
    ∃ xs : List (Neighbor centers i), xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧
      (∀ x y, (activeLink centers i).Adj x y ↔
        s(x,y) ∈ (FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : VoronoiFace centers => i ∈ f.val)).image Subtype.val =
        ((FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({i,ab.1.val,ab.2.val} : Finset (Fin n)))).toFinset := by
  classical
  obtain ⟨xs, hnodup, hlength, hcomplete, hedges⟩ :=
    FiniteComplex.FiniteLinkOrder.exists_ordered_cycle_of_degree_two (activeLink centers i)
      (activeLink_connected h hi) (activeLink_degree_two h hi)
  refine ⟨xs, hnodup, hlength, hcomplete, hedges, ?_⟩
  have hf := incident_faces_eq_link_pairs (faceTriangle (centers := centers))
    (siteGraph centers) i (faceTriangle_valid h) (FiniteComplex.FiniteLinkOrder.cyclePairs xs) hedges
  simpa only [faceTriangle_vertices] using! hf

/-- An actual link edge joins its two physical sites by an actual Voronoi
edge; both endpoints are distinct from the omitted central site. -/
theorem activeLink_edge_sites {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i : Fin n} {a b : Neighbor centers i}
    (hab : (activeLink centers i).Adj a b) :
    a.val ≠ i ∧ b.val ≠ i ∧ VoronoiAdjacent centers a.val b.val := by
  obtain ⟨hne, f, _, haf, hbf⟩ := (activeLink_adj_iff a b).mp hab
  have hvals : a.val ≠ b.val := fun he => hne (Subtype.ext he)
  exact ⟨Ne.symm a.property.1, Ne.symm b.property.1,
    ⟨hvals, f.witness, f.witness_mem h.no_three_collinear a.val haf,
      f.witness_mem h.no_three_collinear b.val hbf⟩⟩

/-- Transport the constructed actual link path into any concrete target
vertex type.  In the central-block application the map retains each label
and adds the proof that this neighbor is an interior site. -/
theorem actual_neighbor_link_reachable_map {n : ℕ}
    {centers : Fin n → Point} {r : ℝ} (h : NormalizedCover centers r)
    {i : Fin n} (hi : i ∉ unitBoundaryCells centers)
    {V : Type*} (R : V → V → Prop) (f : Neighbor centers i → V)
    (hstep : ∀ a b, (activeLink centers i).Adj a b → R (f a) (f b))
    (a b : Neighbor centers i) : Relation.ReflTransGen R (f a) (f b) := by
  have hwalk {x y : Neighbor centers i} (p : (activeLink centers i).Walk x y) :
      Relation.ReflTransGen R (f x) (f y) := by
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons hedge p ih => exact (Relation.ReflTransGen.single (hstep _ _ hedge)).trans ih
  obtain ⟨p⟩ := (activeLink_connected h hi).preconnected a b
  exact hwalk p

/-- The concrete bypass keeps every step between genuine neighbors of i,
so every path vertex can be transported to any set containing all those
neighbors.  In particular the path avoids the central site i. -/
theorem actual_neighbor_link_reachable {n : ℕ}
    {centers : Fin n → Point} {r : ℝ} (h : NormalizedCover centers r)
    {i a b : Fin n} (hi : i ∉ unitBoundaryCells centers)
    (ha : VoronoiAdjacent centers i a) (hb : VoronoiAdjacent centers i b) :
    Relation.ReflTransGen
      (fun x y : Fin n => VoronoiAdjacent centers i x ∧
        VoronoiAdjacent centers i y ∧ VoronoiAdjacent centers x y) a b := by
  apply actual_neighbor_link_reachable_map h hi
    (fun x y : Fin n => VoronoiAdjacent centers i x ∧
      VoronoiAdjacent centers i y ∧ VoronoiAdjacent centers x y)
    Subtype.val ?_ ⟨a,ha⟩ ⟨b,hb⟩
  intro x y hxy
  exact ⟨x.property, y.property, (activeLink_edge_sites h hxy).2.2⟩

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
