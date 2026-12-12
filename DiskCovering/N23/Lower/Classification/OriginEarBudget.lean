module

public import DiskCovering.N23.Lower.Classification.EarBudget
public import DiskCovering.N23.Lower.Classification.OriginStar

@[expose] public section

/-! The eight-port argument at the deep label chosen from an actual
positive barycentric origin carrier. The only local combinatorial input
is that this label has no deep neighbor. All port choices, unused-edge
injections, witnesses and capacities are constructed from original faces.
The final theorem derives an actual deep edge, without fixing the number
of deep sites and without assuming that the original centralRoot's
Delaunay star contains zero. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def ShellNeighbors (S : OriginStar D) : Prop :=
  ∀ a : Fin D.m, VoronoiAdjacent D.center S.site a → a ∈ D.centralShell

abbrev Face (S : OriginStar D) := IncidentFace D.center S.site

def edgePhase (S : OriginStar D) (f : Face D S) : ℝ :=
  Real.arcsin (oppositeLength f / (2 * U)) / Real.pi

theorem edgePhase_mem (S : OriginStar D) (f : Face D S) : edgePhase D S f ∈ Set.Icc (0 : ℝ) (1/2) :=
  phase_mem D.normalizedCover U_pos D.rho_lt.le f

theorem edgePhase_budget (S : OriginStar D) : (∑ f : Face D S, edgePhase D S f) ≤ 2 :=
  phase_budget D.normalizedCover U_pos D.rho_lt.le S.site

theorem endpoint_neighbor (S : OriginStar D) (f : Face D S) (j : Fin 2) :
    VoronoiAdjacent D.center S.site (other f j) :=
  ⟨(other_ne f j).symm, f.val.witness,
    f.val.witness_mem D.prepared.general_position.no_three _ f.property,
    f.val.witness_mem D.prepared.general_position.no_three _ (other_mem f j)⟩

theorem endpoint_shell (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    other f j ∈ D.centralShell :=
  hz _ (endpoint_neighbor D S f j)

theorem endpoint_mem_image (S : OriginStar D) (hz : ShellNeighbors D S)
    (f : Face D S) (j : Fin 2) :
    other f j ∈ Finset.univ.image D.centralBoundary.vertex := by
  rw [D.centralBoundary.vertex_image]
  exact endpoint_shell D S hz f j

def endpointIndex (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    Fin D.centralBoundary.size :=
  Classical.choose (Finset.mem_image.mp (endpoint_mem_image D S hz f j))

theorem endpointIndex_eq (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    D.centralBoundary.vertex (endpointIndex D S hz f j) = other f j :=
  (Classical.choose_spec (Finset.mem_image.mp (endpoint_mem_image D S hz f j))).2

def forward (S : OriginStar D) (f : Face D S) (j : Fin 2) : Prop :=
  (S.site, other f j) ∈ directedEdges (positiveTriangle f.val)

theorem reverse_of_not_forward (S : OriginStar D) (f : Face D S) (j : Fin 2)
    (h : ¬ forward D S f j) :
    (other f j, S.site) ∈ directedEdges (positiveTriangle f.val) := by
  have hh := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
    (positiveTriangle f.val) (positiveTriangle_valid D.normalizedCover f.val)
    S.site (other f j)).mpr
    ⟨(other_ne f j).symm,
      by simpa only [positiveTriangle_vertices] using f.property,
      by simpa only [positiveTriangle_vertices] using other_mem f j⟩
  exact hh.resolve_left h

/-- A port selects one of the two *actual adjacent* rim edges. -/
def portEdge (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    Fin D.centralBoundary.size :=
  if forward D S f j then endpointIndex D S hz f j
  else (finRotate D.centralBoundary.size).symm (endpointIndex D S hz f j)

theorem port_incident (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    other f j = D.centralBoundary.vertex (portEdge D S hz f j) ∨
    other f j = D.centralBoundary.vertex
      (finRotate D.centralBoundary.size (portEdge D S hz f j)) := by
  unfold portEdge
  split_ifs with h
  · exact Or.inl (endpointIndex_eq D S hz f j).symm
  · rw [Equiv.apply_symm_apply]
    exact Or.inr (endpointIndex_eq D S hz f j).symm

theorem port_forward_iff (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    forward D S f j ↔
      other f j = D.centralBoundary.vertex (portEdge D S hz f j) := by
  constructor
  · intro h
    simp only [portEdge, ite_eq_left h]
    exact (endpointIndex_eq D S hz f j).symm
  · intro h
    by_contra hn
    have he : other f j = D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (portEdge D S hz f j)) := by
      simp only [portEdge, ite_eq_right hn, Equiv.apply_symm_apply]
      exact (endpointIndex_eq D S hz f j).symm
    exact DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne D.normalizedCover
      D.centralBoundary _ (h.symm.trans he)

def normalEdge (S : OriginStar D) (i : Fin D.centralBoundary.size) : Prop :=
  S.site ∈ (D.centralBoundary.insideFace i).val

def normal (S : OriginStar D) (f : Face D S) : Prop :=
  ∃ i : Fin D.centralBoundary.size, D.centralBoundary.insideFace i = f.val

theorem normal_vertices (S : OriginStar D) {i : Fin D.centralBoundary.size} (hi : normalEdge D S i) :
    (D.centralBoundary.insideFace i).val =
      {S.site, D.centralBoundary.vertex i,
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i)} := by
  obtain ⟨_, _, ha, hb, hab, _⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  exact face_vertices_of_three D.normalizedCover _ (S.ne_rim i)
    (S.ne_rim _) hab hi ha hb

theorem normal_spokes (S : OriginStar D) {i : Fin D.centralBoundary.size} (hi : normalEdge D S i) :
    (S.site, D.centralBoundary.vertex i) ∈
      directedEdges (positiveTriangle (D.centralBoundary.insideFace i)) ∧
    (D.centralBoundary.vertex (finRotate D.centralBoundary.size i), S.site) ∈
      directedEdges (positiveTriangle (D.centralBoundary.insideFace i)) := by
  have hh := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
    (positiveTriangle_valid D.normalizedCover _)
    (D.centralBoundary.inside_edge i)
    (by unfold normalEdge at hi; simpa only [positiveTriangle_vertices] using hi)
    (S.ne_rim i) (S.ne_rim _)
  exact ⟨hh.2, hh.1⟩

theorem normal_index_unique (S : OriginStar D) {i k : Fin D.centralBoundary.size}
    (hi : normalEdge D S i) (hk : normalEdge D S k)
    (h : D.centralBoundary.insideFace i = D.centralBoundary.insideFace k) : i = k := by
  have he := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outgoing_unique
    (positiveTriangle_valid D.normalizedCover (D.centralBoundary.insideFace k))
    (h ▸ (normal_spokes D S hi).1) (normal_spokes D S hk).1
  exact D.centralBoundary.vertex.injective he

def normalIndex (S : OriginStar D) (f : Face D S) (hf : normal D S f) : Fin D.centralBoundary.size :=
  Classical.choose hf

theorem normalIndex_face (S : OriginStar D) (f : Face D S) (hf : normal D S f) :
    D.centralBoundary.insideFace (normalIndex D S f hf) = f.val :=
  Classical.choose_spec hf

theorem normalIndex_normal (S : OriginStar D) (f : Face D S) (hf : normal D S f) :
    normalEdge D S (normalIndex D S f hf) := by
  change S.site ∈ (D.centralBoundary.insideFace _).val
  rw [normalIndex_face]
  exact f.property

/-- If both ends of a true rim edge are neighbors of the deep site, that
three-cycle is its original inside face.  This is the global collision
obstruction used below; it is not an assumed planar matching. -/
theorem both_neighbors_normal (S : OriginStar D) (i : Fin D.centralBoundary.size)
    (ha : VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i))
    (hb : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :
    normalEdge D S i := by
  obtain ⟨f, hf⟩ := D.three_cycle_is_face ha (D.centralRim_adjacent i)
    (voronoiDualGraph_symmetric D.center hb)
  have hQ : f.val ⊆ D.centralBlock := by
    rw [hf]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact S.central_mem
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
  have he := D.centralRim_face_unique i f hQ (by rw [hf]; simp) (by rw [hf]; simp)
  change S.site ∈ (D.centralBoundary.insideFace i).val
  rw [← he, hf]
  simp

theorem port_of_normal_edge (S : OriginStar D) (hz : ShellNeighbors D S)
    (f : Face D S) (j : Fin 2) (hi : normalEdge D S (portEdge D S hz f j)) :
    D.centralBoundary.insideFace (portEdge D S hz f j) = f.val := by
  by_cases hf : forward D S f j
  · have hv := (port_forward_iff D S hz f j).mp hf
    exact directed_edge_unique D.normalizedCover _ _
      (S.site, other f j)
      (by rw [hv]; exact (normal_spokes D S hi).1) hf
  · have hv : other f j = D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (portEdge D S hz f j)) := by
      simp only [portEdge, ite_eq_right hf, Equiv.apply_symm_apply]
      exact (endpointIndex_eq D S hz f j).symm
    exact directed_edge_unique D.normalizedCover _ _
      (other f j, S.site)
      (by rw [hv]; exact (normal_spokes D S hi).2) (reverse_of_not_forward D S f j hf)

theorem nonnormal_port_unused (S : OriginStar D) (hz : ShellNeighbors D S)
    (f : Face D S) (hf : ¬ normal D S f) (j : Fin 2) :
    ¬ normalEdge D S (portEdge D S hz f j) :=
  fun hi => hf ⟨_, port_of_normal_edge D S hz f j hi⟩

theorem nonnormal_port_injective (S : OriginStar D) (hz : ShellNeighbors D S)
    {f g : Face D S} (hf : ¬ normal D S f) (hg : ¬ normal D S g) {j k : Fin 2}
    (he : portEdge D S hz f j = portEdge D S hz g k) : f = g ∧ j = k := by
  have hsame : other f j = other g k := by
    rcases port_incident D S hz f j with hfl | hfr <;>
      rcases port_incident D S hz g k with hgl | hgr
    · exact hfl.trans ((congrArg D.centralBoundary.vertex he).trans hgl.symm)
    · have hN := both_neighbors_normal D S (portEdge D S hz f j)
        (by rw [← hfl]; exact endpoint_neighbor D S f j)
        (by rw [he, ← hgr]; exact endpoint_neighbor D S g k)
      exact (nonnormal_port_unused D S hz f hf j hN).elim
    · have hN := both_neighbors_normal D S (portEdge D S hz f j)
        (by rw [he, ← hgl]; exact endpoint_neighbor D S g k)
        (by rw [← hfr]; exact endpoint_neighbor D S f j)
      exact (nonnormal_port_unused D S hz f hf j hN).elim
    · exact hfr.trans ((congrArg (fun i => D.centralBoundary.vertex
        (finRotate D.centralBoundary.size i)) he).trans hgr.symm)
  have hd : forward D S f j ↔ forward D S g k := by
    rw [port_forward_iff D S hz f j, port_forward_iff D S hz g k, hsame, he]
  have hfg : f = g := by
    apply Subtype.ext
    by_cases hj : forward D S f j
    · exact directed_edge_unique D.normalizedCover _ _
        (S.site, other f j) hj (by rw [hsame]; exact hd.mp hj)
    · exact directed_edge_unique D.normalizedCover _ _
        (other f j, S.site) (reverse_of_not_forward D S f j hj)
        (by rw [hsame]; exact reverse_of_not_forward D S g k (fun hh => hj (hd.mpr hh)))
  subst g
  exact ⟨rfl, (other f).injective hsame⟩

abbrev NormalFace (S : OriginStar D) := {f : Face D S // normal D S f}
abbrev PatchFace (S : OriginStar D) := {f : Face D S // ¬ normal D S f}
abbrev Charge (S : OriginStar D) := NormalFace D S ⊕ (PatchFace D S × Fin 2)

def chargeEdge (S : OriginStar D) (hz : ShellNeighbors D S) : Charge D S → Fin D.centralBoundary.size
  | .inl f => normalIndex D S f.val f.property
  | .inr p => portEdge D S hz p.1.val p.2

theorem chargeEdge_injective (S : OriginStar D) (hz : ShellNeighbors D S) :
    Function.Injective (chargeEdge D S hz) := by
  intro a b hab
  cases a with
  | inl f =>
    cases b with
    | inl g =>
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Subtype.ext
      exact (normalIndex_face D S f.val f.property).symm.trans
        ((congrArg D.centralBoundary.insideFace hab).trans (normalIndex_face D S g.val g.property))
    | inr p =>
      have hi := normalIndex_normal D S f.val f.property
      change normalEdge D S (normalIndex D S f.val f.property) at hi
      change normalIndex D S f.val f.property = portEdge D S hz p.1.val p.2 at hab
      rw [hab] at hi
      exact (nonnormal_port_unused D S hz p.1.val p.1.property p.2 hi).elim
  | inr p =>
    cases b with
    | inl g =>
      have hi := normalIndex_normal D S g.val g.property
      change portEdge D S hz p.1.val p.2 = normalIndex D S g.val g.property at hab
      rw [← hab] at hi
      exact (nonnormal_port_unused D S hz p.1.val p.1.property p.2 hi).elim
    | inr q =>
      obtain ⟨hf, hj⟩ := nonnormal_port_injective D S hz p.1.property q.1.property hab
      exact congrArg Sum.inr (Prod.ext (Subtype.ext hf) hj)

theorem charge_count (S : OriginStar D) (hz : ShellNeighbors D S) :
    Fintype.card (NormalFace D S) + 2 * Fintype.card (PatchFace D S) ≤ D.centralShell.card := by
  have h := Fintype.card_le_of_injective (chargeEdge D S hz) (chargeEdge_injective D S hz)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm, D.centralBoundary_size] using h

def starFaces (S : OriginStar D) := S.starFaces
def starBoundary (S : OriginStar D) := S.starBoundary

theorem starBoundary_nonroot (S : OriginStar D) {e : Fin D.m × Fin D.m} (he : e ∈ starBoundary D S) :
    e.1 ≠ S.site ∧ e.2 ≠ S.site := S.starBoundary_nonroot he

theorem starBoundary_turn_one (S : OriginStar D) (_hz : ShellNeighbors D S) :
    (∑ e ∈ starBoundary D S, DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 1 :=
  S.starBoundary_turn_one

def opposite (S : OriginStar D) (f : Face D S) : Fin D.m × Fin D.m :=
  if forward D S f 0 then (other f 0, other f 1) else (other f 1, other f 0)

theorem opposite_members (S : OriginStar D) (f : Face D S) :
    (opposite D S f).1 ∈ f.val.val ∧ (opposite D S f).2 ∈ f.val.val ∧
    (opposite D S f).1 ≠ S.site ∧ (opposite D S f).2 ≠ S.site ∧
    (opposite D S f).1 ≠ (opposite D S f).2 := by
  unfold opposite
  split_ifs <;>
    exact ⟨other_mem _ _, other_mem _ _, other_ne _ _, other_ne _ _,
      by first | exact other_distinct f | exact (other_distinct f).symm⟩

theorem opposite_direction (S : OriginStar D) (f : Face D S) :
    opposite D S f ∈ directedEdges (positiveTriangle f.val) := by
  unfold opposite
  split_ifs with h
  · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) h
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_ne f 1) (other_distinct f).symm).1
  · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) (reverse_of_not_forward D S f 0 h)
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_distinct f).symm (other_ne f 1)).2

theorem opposite_injective (S : OriginStar D) : Function.Injective (opposite D S) := by
  intro f g he
  apply Subtype.ext
  exact directed_edge_unique D.normalizedCover f.val g.val _
    (opposite_direction D S f) (by rw [he]; exact opposite_direction D S g)

theorem opposite_eq_of_mem (S : OriginStar D) (f : Face D S) {e : Fin D.m × Fin D.m}
    (he : e ∈ directedEdges (positiveTriangle f.val))
    (ha : e.1 ≠ S.site) (hb : e.2 ≠ S.site) : e = opposite D S f := by
  obtain ⟨_, _, hea, heb, hab, _⟩ := directed_edge_owners D.normalizedCover f.val he
  have hvertices := face_vertices_of_three D.normalizedCover f.val
    (opposite_members D S f).2.2.1.symm (opposite_members D S f).2.2.2.1.symm
    (opposite_members D S f).2.2.2.2 f.property
    (opposite_members D S f).1 (opposite_members D S f).2.1
  rw [hvertices] at hea heb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hea heb
  rcases hea.resolve_left ha with h₀ | h₁ <;> rcases heb.resolve_left hb with h₂ | h₃
  · exact (hab (h₀.trans h₂.symm)).elim
  · exact Prod.ext h₀ h₃
  · have hr : e = (opposite D S f).swap := Prod.ext h₁ h₂
    rw [hr] at he
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val
      (opposite_direction D S f) he).elim
  · exact (hab (h₁.trans h₃.symm)).elim

theorem opposite_boundary (S : OriginStar D) (f : Face D S) : opposite D S f ∈ starBoundary D S := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr
    ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩,
      opposite_direction D S f⟩, ?_⟩
  intro hh
  obtain ⟨g,hg,hge⟩ := Finset.mem_biUnion.mp hh
  let g' : Face D S := ⟨g,(Finset.mem_filter.mp hg).2⟩
  have he := opposite_eq_of_mem D S g' hge
    (opposite_members D S f).2.2.2.1 (opposite_members D S f).2.2.1
  have hfv := face_vertices_of_three D.normalizedCover f.val
    (opposite_members D S f).2.2.1.symm (opposite_members D S f).2.2.2.1.symm
    (opposite_members D S f).2.2.2.2 f.property
    (opposite_members D S f).1 (opposite_members D S f).2.1
  obtain ⟨_, _, hga, hgb, _, _⟩ := directed_edge_owners D.normalizedCover g hge
  have hgv := face_vertices_of_three D.normalizedCover g
    (opposite_members D S f).2.2.1.symm (opposite_members D S f).2.2.2.1.symm
    (opposite_members D S f).2.2.2.2 g'.property hgb hga
  have hfg : f.val = g := Subtype.ext (hfv.trans hgv.symm)
  rw [← hfg] at hge
  exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val
    (opposite_direction D S f) hge

theorem starBoundary_image (S : OriginStar D) : starBoundary D S = Finset.univ.image (opposite D S) := by
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    let f' : Face D S := ⟨f,(Finset.mem_filter.mp hf).2⟩
    exact Finset.mem_image.mpr ⟨f', Finset.mem_univ _,
      (opposite_eq_of_mem D S f' hef (starBoundary_nonroot D S he).1
        (starBoundary_nonroot D S he).2).symm⟩
  · intro he
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
    exact opposite_boundary D S f

def edgeView (S : OriginStar D) (f : Face D S) : ℝ := viewShare (D.center (other f 0)) (D.center (other f 1))

theorem edgeView_opposite (S : OriginStar D) (f : Face D S) :
    edgeView D S f = viewShare (D.center (opposite D S f).1) (D.center (opposite D S f).2) := by
  unfold opposite edgeView
  split_ifs <;> simp only [viewShare, DiskCovering.Geometry.Basic.VectorAngle.angle_symm]

/-- The actual star demand follows by cancellation in the complementary
face family.  In particular the origin may be a center or lie on a spoke;
no arbitrary general-position perturbation of the origin is assumed. -/
theorem edgeView_demand (S : OriginStar D) (hz : ShellNeighbors D S) :
    1 ≤ ∑ f : Face D S, edgeView D S f := by
  have h := starBoundary_turn_one D S hz
  rw [starBoundary_image, Finset.sum_image] at h
  · rw [← h]
    apply Finset.sum_le_sum
    intro f _
    rw [edgeView_opposite]
    exact (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  · exact fun _ _ _ _ he => opposite_injective D S he

def phaseOf (p q : Point) : ℝ := Real.arcsin (edgeLength p q/(2*U))/Real.pi

theorem lengthCapacity_eq_phase (kind : PricedKind) (T : ℝ) {p q : Point}
    (hl : edgeLength p q ≤ 2*U) :
    lengthCapacity kind T (normalizedLength U p q) =
      angularCapacity kind T (phaseOf p q) := by
  have hℓ : normalizedLength U p q ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨div_nonneg (length_nonneg _) U_pos.le, (div_le_iff₀ U_pos).mpr (by linarith)⟩
  rw [lengthCapacity_eq_chord kind T hℓ]
  congr 2
  unfold normalizedLength
  congr 1
  ring

theorem edgePhase_opposite (S : OriginStar D) (f : Face D S) :
    edgePhase D S f = phaseOf (D.center (opposite D S f).1) (D.center (opposite D S f).2) := by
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

theorem rim_E (_S : OriginStar D) (i : Fin D.centralBoundary.size) :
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

theorem normal_opposite (S : OriginStar D) (f : Face D S) (hf : normal D S f) :
    opposite D S f = (D.centralBoundary.vertex (normalIndex D S f hf),
      D.centralBoundary.vertex (finRotate D.centralBoundary.size (normalIndex D S f hf))) := by
  symm
  apply opposite_eq_of_mem D S f
  · rw [← normalIndex_face D S f hf]
    exact D.centralBoundary.inside_edge _
  · exact (S.ne_rim _).symm
  · exact (S.ne_rim _).symm

theorem normal_capacity (S : OriginStar D) (f : NormalFace D S) :
    edgeView D S f.val ≤ chordCapacity .E U
      ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S f.val f.property))) (edgePhase D S f.val) := by
  rw [edgeView_opposite, edgePhase_opposite, normal_opposite D S f.val f.property]
  exact rim_E D S _

theorem port_radius (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) (j : Fin 2) :
    U*(radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz f j)))-2) ≤
      length (D.center (other f j)) := by
  let i := portEdge D S hz f j
  let g := D.centralBoundary.outsideFace i
  have hp : other f j ∈ g.val := by
    dsimp only [g, i]
    rw [D.support_face_vertices]
    rcases port_incident D S hz f j with h | h <;> rw [h]
    · simp only [Finset.mem_insert, true_or]
    · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have ho : D.boundary.owner (D.supportOwner i) ∈ g.val := by
    rw [D.support_face_vertices]
    simp
  have hdist := D.face_edge_length g ho hp
  have hnear : length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
      (D.center (other f j))) ≤ 2*U := by linarith [D.rho_lt]
  have hh := length_lower_of_near (D.owner_radius_lower (D.supportOwner i)) hnear
  dsimp only [i] at hh
  linarith

theorem patch_capacity (S : OriginStar D) (hz : ShellNeighbors D S) (f : PatchFace D S) :
    edgeView D S f.val ≤
      (chordCapacity .J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz f.val 0))) (edgePhase D S f.val) +
       chordCapacity .J U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz f.val 1))) (edgePhase D S f.val))/2 := by
  have hl : edgeLength (D.center (other f.val 0)) (D.center (other f.val 1)) ≤ 2*U := by
    have hh := D.face_edge_length f.val.val (other_mem f.val 0) (other_mem f.val 1)
    change length (vsub _ _) ≤ _
    linarith [D.rho_lt]
  exact viewShare_le_J (D.owner_radius_gt_three _) (D.owner_radius_gt_three _) hl
    (port_radius D S hz f.val 0) (port_radius D S hz f.val 1)

def faceSplit (S : OriginStar D) : NormalFace D S ⊕ PatchFace D S ≃ Face D S where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun f := if h : normal D S f then .inl ⟨f,h⟩ else .inr ⟨f,h⟩
  left_inv f := by
    cases f with
    | inl f => dsimp only [Sum.elim]; rw [dite_eq_left f.property]
    | inr f => dsimp only [Sum.elim]; rw [dite_eq_right f.property]
  right_inv f := by
    dsimp only
    split_ifs <;> rfl

theorem sum_faces (S : OriginStar D) (w : Face D S → ℝ) :
    (∑ f : Face D S, w f) =
      (∑ f : NormalFace D S, w f.val) + ∑ f : PatchFace D S, w f.val := by
  have h := Equiv.sum_comp (faceSplit D S) w
  simpa only [faceSplit, Equiv.coe_fn_mk, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr] using h.symm

def chargeOwner (S : OriginStar D) (hz : ShellNeighbors D S) (c : Charge D S) : Fin D.B :=
  D.supportOwner (chargeEdge D S hz c)

def chargeCost (S : OriginStar D) (hz : ShellNeighbors D S) (c : Charge D S) : ℝ :=
  (DiskCovering.N23.Lower.Geometry.EarPriceInput.cost : ℝ)+(DiskCovering.N23.Lower.Geometry.EarPriceInput.price : ℝ)*
    ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))

theorem normal_priced (S : OriginStar D) (hz : ShellNeighbors D S) (f : NormalFace D S) :
    edgeView D S f.val ≤ chargeCost D S hz (.inl f)+
      (DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ)*edgePhase D S f.val :=
  (normal_capacity D S f).trans
    (DiskCovering.N23.Lower.Geometry.EarPrice.normal_bound (D.physical_arc _) (edgePhase_mem D S f.val))

theorem patch_priced (S : OriginStar D) (hz : ShellNeighbors D S) (f : PatchFace D S) :
    edgeView D S f.val ≤ (∑ j : Fin 2, chargeCost D S hz (.inr (f,j)))+
      (DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ)*edgePhase D S f.val := by
  have h₀ := DiskCovering.N23.Lower.Geometry.EarPrice.patch_bound
    (D.physical_arc (D.supportOwner (portEdge D S hz f.val 0))) (edgePhase_mem D S f.val)
  have h₁ := DiskCovering.N23.Lower.Geometry.EarPrice.patch_bound
    (D.physical_arc (D.supportOwner (portEdge D S hz f.val 1))) (edgePhase_mem D S f.val)
  have hc := patch_capacity D S hz f
  simp only [Fin.sum_univ_two, chargeCost, chargeOwner, chargeEdge]
  linarith only [hc,h₀,h₁]

/-- The geometric demand and both real resources are combined before any
owner count is simplified.  In particular each omitted owner contributes
only its nonnegative *actual* gap deficit in the next theorem. -/
theorem priced_demand (S : OriginStar D) (hz : ShellNeighbors D S) :
    1 ≤ (∑ c : Charge D S, chargeCost D S hz c)+2*(DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ) := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D S))) =>
    normal_priced D S hz f)
  have hp := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D S))) =>
    patch_priced D S hz f)
  have hd := edgeView_demand D S hz
  rw [sum_faces] at hd
  have hr := edgePhase_budget D S
  rw [sum_faces] at hr
  have hη : 0 ≤ (DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ) := by norm_num [DiskCovering.N23.Lower.Geometry.EarPriceInput.eta]
  have hm := mul_le_mul_of_nonneg_left hr hη
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hn hp
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  nlinarith only [hn,hp,hd,hm]

theorem charged_deficit (S : OriginStar D) (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner) :
    (∑ c : Charge D S, ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))) ≤
      (D.B : ℝ)*(gapCap : ℝ)-1 := by
  have hc : Function.Injective (chargeOwner D S hz) := hinj.comp (chargeEdge_injective D S hz)
  have hs : (∑ c : Charge D S, ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))) =
      ∑ o ∈ Finset.univ.image (chargeOwner D S hz), ((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => hc h
  rw [hs]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (chargeOwner D S hz)))
    (fun o _ _ => sub_nonneg.mpr (D.arc_lt_gapCap o).le)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)] using hh

theorem actual_ear_budget (S : OriginStar D) (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner) :
    1 ≤ (Fintype.card (Charge D S) : ℝ)*(DiskCovering.N23.Lower.Geometry.EarPriceInput.cost : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarPriceInput.price : ℝ)*((D.B : ℝ)*(gapCap : ℝ)-1)+
      2*(DiskCovering.N23.Lower.Geometry.EarPriceInput.eta : ℝ) := by
  have hh := priced_demand D S hz
  have hp : 0 ≤ (DiskCovering.N23.Lower.Geometry.EarPriceInput.price : ℝ) := by norm_num [DiskCovering.N23.Lower.Geometry.EarPriceInput.price]
  have hm := mul_le_mul_of_nonneg_left (charged_deficit D S hz hinj) hp
  simp only [chargeCost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hh
  linarith only [hh,hm]

theorem b13_eight_false (S : OriginStar D) (hB : D.B = 13)
    (hs : D.centralShell.card = 8) (hz : ShellNeighbors D S) : False := by
  have h := actual_ear_budget D S hz (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.EarStar.b13_support_injective D hB hs)
  have hcount := charge_count D S hz
  have hcount' : Fintype.card (Charge D S) ≤ 8 := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm,hs] using hcount
  have hm : (Fintype.card (Charge D S) : ℝ) ≤ 8 := by exact_mod_cast hcount'
  have hc : 0 ≤ (DiskCovering.N23.Lower.Geometry.EarPriceInput.cost : ℝ) := by norm_num [DiskCovering.N23.Lower.Geometry.EarPriceInput.cost]
  have hle := mul_le_mul_of_nonneg_right hm hc
  rw [hB] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hle,DiskCovering.N23.Lower.Geometry.EarPrice.eight_budget_strict]

/-- In every real B13 eight-shell case there is a genuine deep/deep
Voronoi edge. This excludes the nonadjacent-double-deep branch as well
as the single-deep branch, before any graph isomorphism is performed. -/
theorem b13_eight_deep_edge_exists (hB : D.B = 13) (hs : D.centralShell.card = 8) :
    ∃ x ∈ D.centralDeep, ∃ y ∈ D.centralDeep, VoronoiAdjacent D.center x y := by
  by_contra hnone
  let S := D.chosenOriginStar
  have hn : ShellNeighbors D S := by
    intro a ha
    have hQ : a ∈ D.centralBlock := block_deep_neighbors D.centralRoot
      (deep_bypass D.normalizedCover) S.central_mem S.not_shell ha
    refine Finset.mem_inter.mpr ⟨hQ,?_⟩
    by_contra hnot
    have hd : a ∈ D.centralDeep := Finset.mem_sdiff.mpr ⟨hQ,hnot⟩
    exact hnone ⟨S.site,S.central_deep,a,hd,ha⟩
  exact b13_eight_false D S hB hs hn

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
