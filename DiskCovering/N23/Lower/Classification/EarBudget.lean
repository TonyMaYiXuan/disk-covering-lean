module

public import DiskCovering.N23.Lower.Classification.CentralWheel
public import DiskCovering.N23.Lower.Classification.CentralCycle
public import DiskCovering.N23.Lower.Geometry.EarCurvature
public import DiskCovering.N23.Lower.Geometry.EarPrice
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding

@[expose] public section

/-! The star and ears are made from the original faces.  A port is an
endpoint of the edge opposite the unique deep site.  Its actual oriented
spoke selects the outgoing or incoming edge at that same central-rim
vertex.  Normal faces use their one rim edge; the two ports of every other
face use distinct unused rim edges.  The no-separating-triangle theorem
prevents a collision at the two ends of a rim edge.  Thus no order of ears,
subsequence theorem, ear-tree enumeration, or supplied matching is needed.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.EarStar
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover)

abbrev Face := IncidentFace D.center D.centralRoot.val

def edgePhase (f : Face D) : ℝ :=
  Real.arcsin (oppositeLength f / (2 * U)) / Real.pi

theorem edgePhase_mem (f : Face D) : edgePhase D f ∈ Set.Icc (0 : ℝ) (1/2) :=
  phase_mem D.normalizedCover U_pos D.rho_lt.le f

theorem edgePhase_budget : (∑ f : Face D, edgePhase D f) ≤ 2 :=
  phase_budget D.normalizedCover U_pos D.rho_lt.le D.centralRoot.val

theorem endpoint_neighbor (f : Face D) (j : Fin 2) :
    VoronoiAdjacent D.center D.centralRoot.val (other f j) :=
  ⟨(other_ne f j).symm, f.val.witness,
    f.val.witness_mem D.prepared.general_position.no_three _ f.property,
    f.val.witness_mem D.prepared.general_position.no_three _ (other_mem f j)⟩

theorem endpoint_shell (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    other f j ∈ D.centralShell :=
  D.rootNeighbors_centralShell hz
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (endpoint_neighbor D f j))

theorem endpoint_mem_image (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    other f j ∈ Finset.univ.image D.centralBoundary.vertex := by
  rw [D.centralBoundary.vertex_image]
  exact endpoint_shell D hz f j

def endpointIndex (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    Fin D.centralBoundary.size :=
  Classical.choose (Finset.mem_image.mp (endpoint_mem_image D hz f j))

theorem endpointIndex_eq (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    D.centralBoundary.vertex (endpointIndex D hz f j) = other f j :=
  (Classical.choose_spec (Finset.mem_image.mp (endpoint_mem_image D hz f j))).2

def forward (f : Face D) (j : Fin 2) : Prop :=
  (D.centralRoot.val, other f j) ∈ directedEdges (positiveTriangle f.val)

theorem reverse_of_not_forward (f : Face D) (j : Fin 2)
    (h : ¬ forward D f j) :
    (other f j, D.centralRoot.val) ∈ directedEdges (positiveTriangle f.val) := by
  have hh := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
    (positiveTriangle f.val) (positiveTriangle_valid D.normalizedCover f.val)
    D.centralRoot.val (other f j)).mpr
    ⟨(other_ne f j).symm,
      by simpa only [positiveTriangle_vertices] using f.property,
      by simpa only [positiveTriangle_vertices] using other_mem f j⟩
  exact hh.resolve_left h

/-- A port selects one of the two *actual adjacent* rim edges. -/
def portEdge (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    Fin D.centralBoundary.size :=
  if forward D f j then endpointIndex D hz f j
  else (finRotate D.centralBoundary.size).symm (endpointIndex D hz f j)

theorem port_incident (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    other f j = D.centralBoundary.vertex (portEdge D hz f j) ∨
    other f j = D.centralBoundary.vertex
      (finRotate D.centralBoundary.size (portEdge D hz f j)) := by
  unfold portEdge
  split_ifs with h
  · exact Or.inl (endpointIndex_eq D hz f j).symm
  · rw [Equiv.apply_symm_apply]
    exact Or.inr (endpointIndex_eq D hz f j).symm

theorem port_forward_iff (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    forward D f j ↔
      other f j = D.centralBoundary.vertex (portEdge D hz f j) := by
  constructor
  · intro h
    simp only [portEdge, ite_eq_left h]
    exact (endpointIndex_eq D hz f j).symm
  · intro h
    by_contra hn
    have he : other f j = D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (portEdge D hz f j)) := by
      simp only [portEdge, ite_eq_right hn, Equiv.apply_symm_apply]
      exact (endpointIndex_eq D hz f j).symm
    exact DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne D.normalizedCover
      D.centralBoundary _ (h.symm.trans he)

def normalEdge (i : Fin D.centralBoundary.size) : Prop :=
  D.centralRoot.val ∈ (D.centralBoundary.insideFace i).val

def normal (f : Face D) : Prop :=
  ∃ i : Fin D.centralBoundary.size, D.centralBoundary.insideFace i = f.val

theorem normal_vertices {i : Fin D.centralBoundary.size} (hi : normalEdge D i) :
    (D.centralBoundary.insideFace i).val =
      {D.centralRoot.val, D.centralBoundary.vertex i,
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i)} := by
  obtain ⟨_, _, ha, hb, hab, _⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  exact face_vertices_of_three D.normalizedCover _ (D.centralRoot_ne_rim i)
    (D.centralRoot_ne_rim _) hab hi ha hb

theorem normal_spokes {i : Fin D.centralBoundary.size} (hi : normalEdge D i) :
    (D.centralRoot.val, D.centralBoundary.vertex i) ∈
      directedEdges (positiveTriangle (D.centralBoundary.insideFace i)) ∧
    (D.centralBoundary.vertex (finRotate D.centralBoundary.size i), D.centralRoot.val) ∈
      directedEdges (positiveTriangle (D.centralBoundary.insideFace i)) := by
  unfold normalEdge at hi
  have hh := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
    (positiveTriangle_valid D.normalizedCover _)
    (D.centralBoundary.inside_edge i)
    (by simpa only [positiveTriangle_vertices] using hi)
    (D.centralRoot_ne_rim i) (D.centralRoot_ne_rim _)
  exact ⟨hh.2, hh.1⟩

theorem normal_index_unique {i k : Fin D.centralBoundary.size}
    (hi : normalEdge D i) (hk : normalEdge D k)
    (h : D.centralBoundary.insideFace i = D.centralBoundary.insideFace k) : i = k := by
  have he := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outgoing_unique
    (positiveTriangle_valid D.normalizedCover (D.centralBoundary.insideFace k))
    (h ▸ (normal_spokes D hi).1) (normal_spokes D hk).1
  exact D.centralBoundary.vertex.injective he

def normalIndex (f : Face D) (hf : normal D f) : Fin D.centralBoundary.size :=
  Classical.choose hf

theorem normalIndex_face (f : Face D) (hf : normal D f) :
    D.centralBoundary.insideFace (normalIndex D f hf) = f.val :=
  Classical.choose_spec hf

theorem normalIndex_normal (f : Face D) (hf : normal D f) :
    normalEdge D (normalIndex D f hf) := by
  change D.centralRoot.val ∈ (D.centralBoundary.insideFace _).val
  rw [normalIndex_face]
  exact f.property

/-- If both ends of a true rim edge are neighbors of the deep site, that
three-cycle is its original inside face.  This is the global collision
obstruction used below; it is not an assumed planar matching. -/
theorem both_neighbors_normal (i : Fin D.centralBoundary.size)
    (ha : VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex i))
    (hb : VoronoiAdjacent D.center D.centralRoot.val
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :
    normalEdge D i := by
  obtain ⟨f, hf⟩ := D.three_cycle_is_face ha (D.centralRim_adjacent i)
    (voronoiDualGraph_symmetric D.center hb)
  have hQ : f.val ⊆ D.centralBlock := by
    rw [hf]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact origin_mem D.centralRoot
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
  have he := D.centralRim_face_unique i f hQ (by rw [hf]; simp) (by rw [hf]; simp)
  change D.centralRoot.val ∈ (D.centralBoundary.insideFace i).val
  rw [← he, hf]
  simp

theorem port_of_normal_edge (hz : D.centralDeep.card = 1)
    (f : Face D) (j : Fin 2) (hi : normalEdge D (portEdge D hz f j)) :
    D.centralBoundary.insideFace (portEdge D hz f j) = f.val := by
  by_cases hf : forward D f j
  · have hv := (port_forward_iff D hz f j).mp hf
    exact directed_edge_unique D.normalizedCover _ _
      (D.centralRoot.val, other f j)
      (by rw [hv]; exact (normal_spokes D hi).1) hf
  · have hv : other f j = D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (portEdge D hz f j)) := by
      simp only [portEdge, ite_eq_right hf, Equiv.apply_symm_apply]
      exact (endpointIndex_eq D hz f j).symm
    exact directed_edge_unique D.normalizedCover _ _
      (other f j, D.centralRoot.val)
      (by rw [hv]; exact (normal_spokes D hi).2) (reverse_of_not_forward D f j hf)

theorem nonnormal_port_unused (hz : D.centralDeep.card = 1)
    (f : Face D) (hf : ¬ normal D f) (j : Fin 2) :
    ¬ normalEdge D (portEdge D hz f j) :=
  fun hi => hf ⟨_, port_of_normal_edge D hz f j hi⟩

theorem nonnormal_port_injective (hz : D.centralDeep.card = 1)
    {f g : Face D} (hf : ¬ normal D f) (hg : ¬ normal D g) {j k : Fin 2}
    (he : portEdge D hz f j = portEdge D hz g k) : f = g ∧ j = k := by
  have hsame : other f j = other g k := by
    rcases port_incident D hz f j with hfl | hfr <;>
      rcases port_incident D hz g k with hgl | hgr
    · exact hfl.trans ((congrArg D.centralBoundary.vertex he).trans hgl.symm)
    · have hN := both_neighbors_normal D (portEdge D hz f j)
        (by rw [← hfl]; exact endpoint_neighbor D f j)
        (by rw [he, ← hgr]; exact endpoint_neighbor D g k)
      exact (nonnormal_port_unused D hz f hf j hN).elim
    · have hN := both_neighbors_normal D (portEdge D hz f j)
        (by rw [he, ← hgl]; exact endpoint_neighbor D g k)
        (by rw [← hfr]; exact endpoint_neighbor D f j)
      exact (nonnormal_port_unused D hz f hf j hN).elim
    · exact hfr.trans ((congrArg (fun i => D.centralBoundary.vertex
        (finRotate D.centralBoundary.size i)) he).trans hgr.symm)
  have hd : forward D f j ↔ forward D g k := by
    rw [port_forward_iff D hz f j, port_forward_iff D hz g k, hsame, he]
  have hfg : f = g := by
    apply Subtype.ext
    by_cases hj : forward D f j
    · exact directed_edge_unique D.normalizedCover _ _
        (D.centralRoot.val, other f j) hj (by rw [hsame]; exact hd.mp hj)
    · exact directed_edge_unique D.normalizedCover _ _
        (other f j, D.centralRoot.val) (reverse_of_not_forward D f j hj)
        (by rw [hsame]; exact reverse_of_not_forward D g k (fun hh => hj (hd.mpr hh)))
  subst g
  exact ⟨rfl, (other f).injective hsame⟩

abbrev NormalFace := {f : Face D // normal D f}
abbrev PatchFace := {f : Face D // ¬ normal D f}
abbrev Charge := NormalFace D ⊕ (PatchFace D × Fin 2)

def chargeEdge (hz : D.centralDeep.card = 1) : Charge D → Fin D.centralBoundary.size
  | .inl f => normalIndex D f.val f.property
  | .inr p => portEdge D hz p.1.val p.2

theorem chargeEdge_injective (hz : D.centralDeep.card = 1) :
    Function.Injective (chargeEdge D hz) := by
  intro a b hab
  cases a with
  | inl f =>
    cases b with
    | inl g =>
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Subtype.ext
      exact (normalIndex_face D f.val f.property).symm.trans
        ((congrArg D.centralBoundary.insideFace hab).trans (normalIndex_face D g.val g.property))
    | inr p =>
      have hi := normalIndex_normal D f.val f.property
      change normalEdge D (normalIndex D f.val f.property) at hi
      change normalIndex D f.val f.property = portEdge D hz p.1.val p.2 at hab
      rw [hab] at hi
      exact (nonnormal_port_unused D hz p.1.val p.1.property p.2 hi).elim
  | inr p =>
    cases b with
    | inl g =>
      have hi := normalIndex_normal D g.val g.property
      change portEdge D hz p.1.val p.2 = normalIndex D g.val g.property at hab
      rw [← hab] at hi
      exact (nonnormal_port_unused D hz p.1.val p.1.property p.2 hi).elim
    | inr q =>
      obtain ⟨hf, hj⟩ := nonnormal_port_injective D hz p.1.property q.1.property hab
      exact congrArg Sum.inr (Prod.ext (Subtype.ext hf) hj)

theorem charge_count (hz : D.centralDeep.card = 1) :
    Fintype.card (NormalFace D) + 2 * Fintype.card (PatchFace D) ≤ D.centralShell.card := by
  have h := Fintype.card_le_of_injective (chargeEdge D hz) (chargeEdge_injective D hz)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm, D.centralBoundary_size] using h

def starFaces : Finset D.Face := Finset.univ.filter fun f => D.centralRoot.val ∈ f.val
def outsideFaces : Finset D.Face := Finset.univ.filter fun f => D.centralRoot.val ∉ f.val
def starBoundary : Finset (Fin D.m × Fin D.m) :=
  boundaryEdges (starFaces D) (fun f => directedEdges (positiveTriangle f))

theorem nonroot_far (hz : D.centralDeep.card = 1) {a : Fin D.m}
    (ha : a ≠ D.centralRoot.val) : D.rho < length (D.center a) := by
  by_cases ho : a ∈ unitBoundaryCells D.center
  · have hh := boundary_center_far D.covering ho
    linarith [D.rho_quarter]
  · have hI := mem_interiorSites.mpr ho
    have hs : a ∈ shellSites D.center := by
      by_contra hn
      have hd : a ∈ D.centralDeep := by
        rw [D.centralDeep_eq]
        exact Finset.mem_sdiff.mpr ⟨hI, hn⟩
      rw [D.unique_deep hz] at hd
      exact ha (Finset.mem_singleton.mp hd)
    have hh := shell_far D.covering hs
    linarith [D.rho_quarter]

theorem outside_vertex_far (hz : D.centralDeep.card = 1) (f : D.Face)
    (hf : f ∈ outsideFaces D) {a : Fin D.m} (ha : a ∈ f.val) :
    D.rho < length (D.center a) :=
  nonroot_far D hz (fun he => (Finset.mem_filter.mp hf).2 (he ▸ ha))

theorem starBoundary_nonroot {e : Fin D.m × Fin D.m} (he : e ∈ starBoundary D) :
    e.1 ≠ D.centralRoot.val ∧ e.2 ≠ D.centralRoot.val := by
  obtain ⟨heF, heR⟩ := Finset.mem_filter.mp he
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp heF
  obtain ⟨_, _, ha, hb, hab, _⟩ := directed_edge_owners D.normalizedCover f hef
  have hn : D.centralRoot.val ∉ unitBoundaryCells D.center :=
    mem_interiorSites.mp D.centralRoot.property
  have remove (hroot : D.centralRoot.val = e.1 ∨ D.centralRoot.val = e.2) : False := by
    have hi : e.1 ∉ unitBoundaryCells D.center ∨ e.2 ∉ unitBoundaryCells D.center := by
      rcases hroot with h | h
      · exact Or.inl (h ▸ hn)
      · exact Or.inr (h ▸ hn)
    obtain ⟨g, hgf, hga, hgb⟩ :
        ∃ g : D.Face, g ≠ f ∧ e.1 ∈ g.val ∧ e.2 ∈ g.val := by
      rcases hi with hi | hi
      · exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover hi f ha hb hab
      · obtain ⟨g,hgf,hgb,hga⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
          D.normalizedCover hi f hb ha hab.symm
        exact ⟨g,hgf,hga,hgb⟩
    have hgr : D.centralRoot.val ∈ g.val := by
      rcases hroot with h | h
      · rwa [h]
      · rwa [h]
    have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
      (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
      ⟨hab, by simpa only [positiveTriangle_vertices] using hga,
        by simpa only [positiveTriangle_vertices] using hgb⟩
    rcases hor with hg | hg
    · exact hgf (directed_edge_unique D.normalizedCover g f e hg hef)
    · exact heR (Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩, hg⟩)
  exact ⟨fun h => remove (Or.inl h.symm), fun h => remove (Or.inr h.symm)⟩

theorem starBoundary_reverse_outside (hz : D.centralDeep.card = 1)
    {e : Fin D.m × Fin D.m} (he : e ∈ starBoundary D) :
    e.swap ∈ allEdges (outsideFaces D) (fun f => directedEdges (positiveTriangle f)) := by
  obtain ⟨heF, heR⟩ := Finset.mem_filter.mp he
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp heF
  obtain ⟨_, _, ha, hb, hab, _⟩ := directed_edge_owners D.normalizedCover f hef
  have hfroot := (Finset.mem_filter.mp hf).2
  have hna := (starBoundary_nonroot D he).1
  have hneighbor : VoronoiAdjacent D.center D.centralRoot.val e.1 :=
    ⟨hna.symm, f.witness, f.witness_mem D.prepared.general_position.no_three _ hfroot,
      f.witness_mem D.prepared.general_position.no_three _ ha⟩
  have hs := D.rootNeighbors_centralShell hz
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hneighbor)
  have hi : e.1 ∉ unitBoundaryCells D.center := mem_interiorSites.mp
    (D.centralBlock_interior (Finset.mem_inter.mp hs).1)
  obtain ⟨g,hgf,hga,hgb⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
    D.normalizedCover hi f ha hb hab
  have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
    (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
    ⟨hab, by simpa only [positiveTriangle_vertices] using hga,
      by simpa only [positiveTriangle_vertices] using hgb⟩
  have hrev := hor.resolve_left (fun h => hgf (directed_edge_unique D.normalizedCover g f e h hef))
  have hgr : D.centralRoot.val ∉ g.val := by
    intro hg
    exact heR (Finset.mem_biUnion.mpr
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hrev⟩)
  exact Finset.mem_biUnion.mpr
    ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩, hrev⟩

theorem starBoundary_turn_one (hz : D.centralDeep.card = 1) :
    (∑ e ∈ starBoundary D, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 1 := by
  let E : D.Face → Finset (Fin D.m × Fin D.m) := fun f => directedEdges (positiveTriangle f)
  let v : Fin D.m × Fin D.m → ℝ := fun e => DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)
  have hdis : Disjoint (allEdges (starFaces D) E) (allEdges (outsideFaces D) E) := by
    apply Finset.disjoint_left.mpr
    intro e he hg
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
    obtain ⟨g,hg,heg⟩ := Finset.mem_biUnion.mp hg
    have hfg := directed_edge_unique D.normalizedCover f g e hef heg
    subst g
    exact (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hf).2
  have hpartition : starFaces D ∪ outsideFaces D = Finset.univ := by
    ext f
    by_cases h : D.centralRoot.val ∈ f.val <;> simp [starFaces, outsideFaces, h]
  have hp := boundary_partition (starFaces D) (outsideFaces D) E hdis
    (fun e he => starBoundary_reverse_outside D hz he)
  rw [hpartition, DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer D.boundary
    D.normalizedCover D.rho_half] at hp
  have hzout := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.boundary_turn_zero D.normalizedCover
    (outsideFaces D) (fun f hf a ha => outside_vertex_far D hz f hf ha)
  change (∑ e ∈ boundaryEdges (outsideFaces D) E, v e) = 0 at hzout
  have hreverse : (∑ e ∈ (starBoundary D).image Prod.swap, v e) =
      -(∑ e ∈ starBoundary D, v e) := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e he
      have hh := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.edge_turn_antisymm D.normalizedCover (outsideFaces D)
        (fun f hf a ha => outside_vertex_far D hz f hf ha) e.swap
        (starBoundary_reverse_outside D hz he)
      change v e.swap + v e = 0 at hh
      linarith
    · exact fun _ _ _ _ he => Prod.swap_injective he
  have hout := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ e ∈ DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary, v e) = 1 at hout
  change boundaryEdges (outsideFaces D) E = _ ∧ _ at hp
  change (∑ e ∈ Finset.image Prod.swap (boundaryEdges (starFaces D) E), v e) =
    -(∑ e ∈ starBoundary D, v e) at hreverse
  rw [hp.1, Finset.sum_union hp.2, hout, hreverse] at hzout
  change (∑ e ∈ starBoundary D, v e) = 1
  linarith

def opposite (f : Face D) : Fin D.m × Fin D.m :=
  if forward D f 0 then (other f 0, other f 1) else (other f 1, other f 0)

theorem opposite_members (f : Face D) :
    (opposite D f).1 ∈ f.val.val ∧ (opposite D f).2 ∈ f.val.val ∧
    (opposite D f).1 ≠ D.centralRoot.val ∧ (opposite D f).2 ≠ D.centralRoot.val ∧
    (opposite D f).1 ≠ (opposite D f).2 := by
  unfold opposite
  split_ifs <;>
    dsimp only [Prod.fst, Prod.snd] <;>
    exact ⟨other_mem _ _, other_mem _ _, other_ne _ _, other_ne _ _,
      by first | exact other_distinct f | exact (other_distinct f).symm⟩

theorem opposite_direction (f : Face D) :
    opposite D f ∈ directedEdges (positiveTriangle f.val) := by
  unfold opposite
  split_ifs with h
  · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) h
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_ne f 1) (other_distinct f).symm).1
  · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) (reverse_of_not_forward D f 0 h)
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_distinct f).symm (other_ne f 1)).2

theorem opposite_injective : Function.Injective (opposite D) := by
  intro f g he
  apply Subtype.ext
  exact directed_edge_unique D.normalizedCover f.val g.val _
    (opposite_direction D f) (by rw [he]; exact opposite_direction D g)

theorem opposite_eq_of_mem (f : Face D) {e : Fin D.m × Fin D.m}
    (he : e ∈ directedEdges (positiveTriangle f.val))
    (ha : e.1 ≠ D.centralRoot.val) (hb : e.2 ≠ D.centralRoot.val) : e = opposite D f := by
  obtain ⟨_, _, hea, heb, hab, _⟩ := directed_edge_owners D.normalizedCover f.val he
  have hvertices := face_vertices_of_three D.normalizedCover f.val
    (opposite_members D f).2.2.1.symm (opposite_members D f).2.2.2.1.symm
    (opposite_members D f).2.2.2.2 f.property
    (opposite_members D f).1 (opposite_members D f).2.1
  rw [hvertices] at hea heb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hea heb
  rcases hea.resolve_left ha with h₀ | h₁ <;> rcases heb.resolve_left hb with h₂ | h₃
  · exact (hab (h₀.trans h₂.symm)).elim
  · exact Prod.ext h₀ h₃
  · have hr : e = (opposite D f).swap := Prod.ext h₁ h₂
    rw [hr] at he
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val
      (opposite_direction D f) he).elim
  · exact (hab (h₁.trans h₃.symm)).elim

theorem opposite_boundary (f : Face D) : opposite D f ∈ starBoundary D := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr
    ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩,
      opposite_direction D f⟩, ?_⟩
  intro hh
  obtain ⟨g,hg,hge⟩ := Finset.mem_biUnion.mp hh
  let g' : Face D := ⟨g,(Finset.mem_filter.mp hg).2⟩
  have he := opposite_eq_of_mem D g' hge
    (opposite_members D f).2.2.2.1 (opposite_members D f).2.2.1
  have hfv := face_vertices_of_three D.normalizedCover f.val
    (opposite_members D f).2.2.1.symm (opposite_members D f).2.2.2.1.symm
    (opposite_members D f).2.2.2.2 f.property
    (opposite_members D f).1 (opposite_members D f).2.1
  obtain ⟨_, _, hga, hgb, _, _⟩ := directed_edge_owners D.normalizedCover g hge
  have hgv := face_vertices_of_three D.normalizedCover g
    (opposite_members D f).2.2.1.symm (opposite_members D f).2.2.2.1.symm
    (opposite_members D f).2.2.2.2 g'.property hgb hga
  have hfg : f.val = g := Subtype.ext (hfv.trans hgv.symm)
  rw [← hfg] at hge
  exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val
    (opposite_direction D f) hge

theorem starBoundary_image : starBoundary D = Finset.univ.image (opposite D) := by
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    let f' : Face D := ⟨f,(Finset.mem_filter.mp hf).2⟩
    exact Finset.mem_image.mpr ⟨f', Finset.mem_univ _,
      (opposite_eq_of_mem D f' hef (starBoundary_nonroot D he).1
        (starBoundary_nonroot D he).2).symm⟩
  · intro he
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
    exact opposite_boundary D f

def edgeView (f : Face D) : ℝ := viewShare (D.center (other f 0)) (D.center (other f 1))

theorem edgeView_opposite (f : Face D) :
    edgeView D f = viewShare (D.center (opposite D f).1) (D.center (opposite D f).2) := by
  unfold opposite edgeView
  split_ifs <;> simp only [viewShare, DiskCovering.Geometry.Basic.VectorAngle.angle_symm]

/-- The actual star demand follows by cancellation in the complementary
face family.  In particular the origin may be a center or lie on a spoke;
no arbitrary general-position perturbation of the origin is assumed. -/
theorem edgeView_demand (hz : D.centralDeep.card = 1) :
    1 ≤ ∑ f : Face D, edgeView D f := by
  have h := starBoundary_turn_one D hz
  rw [starBoundary_image, Finset.sum_image] at h
  · rw [← h]
    apply Finset.sum_le_sum
    intro f _
    rw [edgeView_opposite]
    exact (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  · exact fun _ _ _ _ he => opposite_injective D he

def phaseOf (p q : Point) : ℝ := Real.arcsin (edgeLength p q/(2*U))/Real.pi

theorem lengthCapacity_eq_phase (kind : PricedKind) (T : ℝ) {p q : Point}
    (hl : edgeLength p q ≤ 2*U) :
    lengthCapacity kind T (normalizedLength U p q) =
      angularCapacity kind T (phaseOf p q) := by
  have hℓ : normalizedLength U p q ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨div_nonneg (length_nonneg _) U_pos.le, (div_le_iff₀ U_pos).mpr (by linarith)⟩
  rw [lengthCapacity_eq_chord kind T hℓ]
  congr 1
  unfold phaseOf normalizedLength
  rw [div_div, mul_comm U 2]

theorem edgePhase_opposite (f : Face D) :
    edgePhase D f = phaseOf (D.center (opposite D f).1) (D.center (opposite D f).2) := by
  unfold edgePhase phaseOf opposite oppositeLength edgeLength
  split_ifs <;> simp only [length_vsub_swap]

theorem viewShare_le_E {p q w : Point} {T : ℝ} (hT : 3 < T)
    (hp : sqDist w p ≤ U^2) (hq : sqDist w q ≤ U^2)
    (hw : U*(T-1) ≤ length w) :
    viewShare p q ≤ angularCapacity .E T (phaseOf p q) := by
  let ℓ := normalizedLength U p q
  have hl := edgeLength_le_of_common_disk U_pos.le hp hq
  have hroot : lengthRoot ℓ ≤ 1 := lengthRoot_le_one ℓ
  have hden : 1 < T-1-lengthRoot ℓ := by linarith
  have hnear := midpoint_lens U_pos hp hq
  have hmid := length_lower_of_near hw hnear
  have hmid' : U*(T-1-lengthRoot ℓ) ≤ length (edgeMidpoint p q) := by
    change U*(T-1)-U*lengthRoot ℓ ≤ _ at hmid
    linarith
  have hfar : edgeLength p q/2 < U*(T-1-lengthRoot ℓ) := by
    have hh := mul_lt_mul_of_pos_left hden U_pos
    linarith
  have hang := angle_le_of_midpoint_lower hfar hmid'
  have hratio : (edgeLength p q/2)/(U*(T-1-lengthRoot ℓ)) =
      (ℓ/2)/(T-1-lengthRoot ℓ) := by
    dsimp only [ℓ, normalizedLength]
    field_simp [U_pos.ne', show T-1-lengthRoot (normalizedLength U p q) ≠ 0 by linarith]
  rw [hratio] at hang
  have hcap : viewShare p q ≤ lengthCapacity .E T ℓ := by
    calc
      _ ≤ (2*Real.arctan ((ℓ/2)/(T-1-lengthRoot ℓ)))/(2*Real.pi) :=
        div_le_div_of_nonneg_right hang (by positivity)
      _ = _ := by unfold lengthCapacity; field_simp [Real.pi_ne_zero]
  rw [lengthCapacity_eq_phase .E T hl] at hcap
  exact hcap

theorem viewShare_le_J {p q : Point} {T₀ T₁ : ℝ}
    (hT₀ : 3 < T₀) (hT₁ : 3 < T₁) (hl : edgeLength p q ≤ 2*U)
    (hp : U*(T₀-2) ≤ length p) (hq : U*(T₁-2) ≤ length q) :
    viewShare p q ≤ (angularCapacity .J T₀ (phaseOf p q) +
      angularCapacity .J T₁ (phaseOf p q))/2 := by
  have hb₀ : 0 < U*(T₀-2) := mul_pos U_pos (by linarith)
  have hb₁ : 0 < U*(T₁-2) := mul_pos U_pos (by linarith)
  have h₀ := mul_lt_mul_of_pos_left (show 1 < T₀-2 by linarith) U_pos
  have h₁ := mul_lt_mul_of_pos_left (show 1 < T₁-2 by linarith) U_pos
  have hang := angle_le_of_asymmetric_lower hb₀ hb₁ hp hq
    (by linarith : edgeLength p q/2 ≤ U*(T₀-2))
    (by linarith : edgeLength p q/2 ≤ U*(T₁-2))
  have ratio (T : ℝ) (hT : 3 < T) :
      (edgeLength p q/2)/(U*(T-2)) = (normalizedLength U p q/2)/(T-2) := by
    unfold normalizedLength
    field_simp [U_pos.ne', show T-2 ≠ 0 by linarith]
  rw [ratio T₀ hT₀, ratio T₁ hT₁] at hang
  have hcap : viewShare p q ≤ (lengthCapacity .J T₀ (normalizedLength U p q) +
      lengthCapacity .J T₁ (normalizedLength U p q))/2 := by
    unfold viewShare lengthCapacity
    apply (div_le_iff₀ (show 0 < 2*Real.pi by positivity)).mpr
    field_simp [Real.pi_ne_zero] at hang ⊢
    nlinarith only [hang]
  rwa [lengthCapacity_eq_phase .J T₀ hl, lengthCapacity_eq_phase .J T₁ hl] at hcap

theorem rim_E (i : Fin D.centralBoundary.size) :
    viewShare (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) ≤
    chordCapacity .E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))
      (phaseOf (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))) := by
  let C := D.centralAngularCycle
  have hrod := C.outside_witness_rods i
  have hfar := C.outside_witness_length_lower i
  have h := viewShare_le_E (D.owner_radius_gt_three (C.support i).owner)
    (by simpa only [sqDist_swap] using hrod.1)
    (by simpa only [sqDist_swap] using hrod.2.1) hfar
  rw [show (C.support i).owner = D.supportOwner i from D.centralAngularCycle_support i] at h
  dsimp only [C, DiskCovering.N23.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.edgeStart, DiskCovering.N23.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.edgeEnd,
    centralAngularCycle, centralSimpleCycle] at h
  unfold chordCapacity
  exact h

theorem normal_opposite (f : Face D) (hf : normal D f) :
    opposite D f = (D.centralBoundary.vertex (normalIndex D f hf),
      D.centralBoundary.vertex (finRotate D.centralBoundary.size (normalIndex D f hf))) := by
  symm
  apply opposite_eq_of_mem D f
  · rw [← normalIndex_face D f hf]
    exact D.centralBoundary.inside_edge _
  · exact (D.centralRoot_ne_rim _).symm
  · exact (D.centralRoot_ne_rim _).symm

theorem normal_capacity (f : NormalFace D) :
    edgeView D f.val ≤ chordCapacity .E U
      ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D f.val f.property))) (edgePhase D f.val) := by
  rw [edgeView_opposite, edgePhase_opposite, normal_opposite D f.val f.property]
  exact rim_E D _

theorem port_radius (hz : D.centralDeep.card = 1) (f : Face D) (j : Fin 2) :
    U*(radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D hz f j)))-2) ≤
      length (D.center (other f j)) := by
  let i := portEdge D hz f j
  let g := D.centralBoundary.outsideFace i
  have hp : other f j ∈ g.val := by
    rw [D.support_face_vertices]
    rcases port_incident D hz f j with h | h <;> rw [h] <;> dsimp only [i] <;> simp
  have ho : D.boundary.owner (D.supportOwner i) ∈ g.val := by
    rw [D.support_face_vertices]
    simp
  have hdist := D.face_edge_length g ho hp
  have hnear : length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
      (D.center (other f j))) ≤ 2*U := by linarith [D.rho_lt]
  have hh := length_lower_of_near (D.owner_radius_lower (D.supportOwner i)) hnear
  dsimp only [i] at hh
  linarith

theorem patch_capacity (hz : D.centralDeep.card = 1) (f : PatchFace D) :
    edgeView D f.val ≤
      (chordCapacity .J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D hz f.val 0))) (edgePhase D f.val) +
       chordCapacity .J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D hz f.val 1))) (edgePhase D f.val))/2 := by
  have hl : edgeLength (D.center (other f.val 0)) (D.center (other f.val 1)) ≤ 2*U := by
    have hh := D.face_edge_length f.val.val (other_mem f.val 0) (other_mem f.val 1)
    change length (vsub _ _) ≤ _
    linarith [D.rho_lt]
  exact viewShare_le_J (D.owner_radius_gt_three _) (D.owner_radius_gt_three _) hl
    (port_radius D hz f.val 0) (port_radius D hz f.val 1)

def faceSplit : NormalFace D ⊕ PatchFace D ≃ Face D where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun f := if h : normal D f then .inl ⟨f,h⟩ else .inr ⟨f,h⟩
  left_inv f := by
    cases f with
    | inl f => dsimp only [Sum.elim]; rw [dite_eq_left f.property]
    | inr f => dsimp only [Sum.elim]; rw [dite_eq_right f.property]
  right_inv f := by
    dsimp only
    split_ifs <;> rfl

theorem sum_faces (w : Face D → ℝ) :
    (∑ f : Face D, w f) =
      (∑ f : NormalFace D, w f.val) + ∑ f : PatchFace D, w f.val := by
  have h := Equiv.sum_comp (faceSplit D) w
  simpa only [faceSplit, Equiv.coe_fn_mk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
    h.symm

def chargeOwner (hz : D.centralDeep.card = 1) (c : Charge D) : Fin D.B :=
  D.supportOwner (chargeEdge D hz c)

def chargeCost (hz : D.centralDeep.card = 1) (c : Charge D) : ℝ :=
  (DiskCovering.N23.Lower.Geometry.EarPriceInput.cost : ℝ)+(DiskCovering.N23.Lower.Geometry.EarPriceInput.price : ℝ)*
    ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D hz c))

theorem normal_priced (hz : D.centralDeep.card = 1) (f : NormalFace D) :
    edgeView D f.val ≤ chargeCost D hz (.inl f)+
      (DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ)*edgePhase D f.val :=
  (normal_capacity D f).trans
    (DiskCovering.N23.Lower.Geometry.EarPrice.normal_bound (D.physical_arc _) (edgePhase_mem D f.val))

theorem patch_priced (hz : D.centralDeep.card = 1) (f : PatchFace D) :
    edgeView D f.val ≤ (∑ j : Fin 2, chargeCost D hz (.inr (f,j)))+
      (DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ)*edgePhase D f.val := by
  have h₀ := DiskCovering.N23.Lower.Geometry.EarPrice.patch_bound
    (D.physical_arc (D.supportOwner (portEdge D hz f.val 0))) (edgePhase_mem D f.val)
  have h₁ := DiskCovering.N23.Lower.Geometry.EarPrice.patch_bound
    (D.physical_arc (D.supportOwner (portEdge D hz f.val 1))) (edgePhase_mem D f.val)
  have hc := patch_capacity D hz f
  simp only [Fin.sum_univ_two, chargeCost, chargeOwner, chargeEdge]
  linarith only [hc,h₀,h₁]

/-- The geometric demand and both real resources are combined before any
owner count is simplified.  In particular each omitted owner contributes
only its nonnegative *actual* gap deficit in the next theorem. -/
theorem priced_demand (hz : D.centralDeep.card = 1) :
    1 ≤ (∑ c : Charge D, chargeCost D hz c)+2*(DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ) := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D))) =>
    normal_priced D hz f)
  have hp := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D))) =>
    patch_priced D hz f)
  have hd := edgeView_demand D hz
  rw [sum_faces] at hd
  have hr := edgePhase_budget D
  rw [sum_faces] at hr
  have hη : 0 ≤ (DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ) := by norm_num [DiskCovering.N23.Lower.Geometry.EarPriceInput.eta]
  have hm := mul_le_mul_of_nonneg_left hr hη
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hn hp
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  nlinarith only [hn,hp,hd,hm]

theorem charged_deficit (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) :
    (∑ c : Charge D, ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D hz c))) ≤
      (D.B : ℝ)*(gapCap : ℝ)-1 := by
  have hc : Function.Injective (chargeOwner D hz) := hinj.comp (chargeEdge_injective D hz)
  have hs : (∑ c : Charge D, ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D hz c))) =
      ∑ o ∈ Finset.univ.image (chargeOwner D hz), ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => hc h
  rw [hs]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (chargeOwner D hz)))
    (fun o _ _ => sub_nonneg.mpr (D.arc_lt_gapCap o).le)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)] using hh

theorem actual_ear_budget (hz : D.centralDeep.card = 1)
    (hinj : Function.Injective D.supportOwner) :
    1 ≤ (Fintype.card (Charge D) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarPriceInput.cost : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarPriceInput.price : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ) := by
  have hh := priced_demand D hz
  have hp : 0 ≤ (DiskCovering.N23.Lower.Geometry.EarPriceInput.price : ℝ) := by norm_num [DiskCovering.N23.Lower.Geometry.EarPriceInput.price]
  have hm := mul_le_mul_of_nonneg_left (charged_deficit D hz hinj) hp
  simp only [chargeCost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hh
  linarith only [hh,hm]

theorem b13_support_injective (hB : D.B = 13) (hs : D.centralShell.card = 8) :
    Function.Injective D.supportOwner := by
  let C := D.centralAngularCycle
  have hl : C.cycle.length = 8 := D.centralAngularCycle_length.trans hs
  have hone := C.b13_eight_distinct hB hl
  have hK : C.cycle.length = C.K := by
    rw [← C.multiplicity_sum]
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hinj := C.owners_injective_of_equal_count hK
  intro i j hij
  apply hinj
  simpa only [C, D.centralAngularCycle_support] using hij

/-- This excludes both the 22-site subcase and the 23-site one-attachment
subcase. No equality `D.m = 23` or separate 22-disk result is required. -/
theorem b13_single_deep_eight_false (hB : D.B = 13)
    (hs : D.centralShell.card = 8) (hz : D.centralDeep.card = 1) : False := by
  have h := actual_ear_budget D hz (b13_support_injective D hB hs)
  have hcount := charge_count D hz
  have hcount' : Fintype.card (Charge D) ≤ 8 := by
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm, hs] using hcount
  have hm : (Fintype.card (Charge D) : ℝ) ≤ 8 := by exact_mod_cast hcount'
  have hc : 0 ≤ (DiskCovering.N23.Lower.Geometry.EarPriceInput.cost : ℝ) := by norm_num [DiskCovering.N23.Lower.Geometry.EarPriceInput.cost]
  have hle := mul_le_mul_of_nonneg_right hm hc
  rw [hB] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hle,DiskCovering.N23.Lower.Geometry.EarPrice.eight_budget_strict]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.EarStar
