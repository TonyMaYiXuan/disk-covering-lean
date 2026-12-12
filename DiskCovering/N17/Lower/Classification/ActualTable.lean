module

public import DiskCovering.N17.Lower.Classification.OuterChords
public import DiskCovering.N17.Lower.Classification.BareRoles
public import DiskCovering.N17.Lower.Classification.RodSemantics
public import DiskCovering.N17.Lower.Geometry.FinitePartitionRelabel
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.Geometry.Rod.IndexedRodTable

@[expose] public section

/-! Put an actual labelled Voronoi face table into the exact rod-node
numbering consumed by N17's certificates.

This is a geometric construction, not an assumption that a table is
realizable: each table row carries an actual face of the same prepared
cover and the original three membership proofs.  Its witness is that
face's canonical circumcenter.  The same real radius is used on every
anchor and witness rod.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap sqNorm unitDisk_iff vsub)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N17.Lower.Geometry.FiniteBoundaryShift DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift
open DiskCovering.N17.Lower.Classification.DirectCertificate
open scoped Classical

noncomputable section

namespace PreparedCover
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap sqNorm unitDisk_iff vsub)

variable {ρ : ℝ} (G : PreparedCover ρ)

structure ActualTable (faces : List (List ℕ)) where
  site : Fin 17 → Fin 17
  site_injective : Function.Injective site
  start : Fin G.boundary.count
  outer_site : ∀ i : Fin G.boundary.count,
    site ⟨i.val,lt_trans i.isLt G.boundary_count_lt_seventeen⟩ =
      G.boundary.owner (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner start i.val)
  face : Fin faces.length → G.Face
  face_members : ∀ h : Fin faces.length,∀ v ∈ faces[h],
    ∃ hv : v < 17,site ⟨v,hv⟩ ∈ (face h).val

namespace ActualTable
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap sqNorm unitDisk_iff vsub)

variable {G} {faces : List (List ℕ)} (T : G.ActualTable faces)

/-- All seventeen physical centers occur exactly once, not just all
outer owners.  This is derived from the actual geometric constructor. -/
def siteEquiv : Equiv.Perm (Fin 17) :=
  Equiv.ofBijective T.site
    ⟨T.site_injective, Finite.surjective_of_injective T.site_injective⟩

@[simp] theorem siteEquiv_apply (i : Fin 17) : T.siteEquiv i = T.site i := rfl

/-- The original physical face, pulled back through the one center
permutation shared by all rods and all certificate rows. -/
def originalFaceLabels (h : Fin faces.length) : Finset ℕ :=
  (T.face h).val.image (fun v => (T.siteEquiv.symm v).val)

/-- A three-vertex table row is exactly its actual face, not merely a
subset chosen independently for individual edges. -/
theorem face_labels_exact (h : Fin faces.length)
    (hcard : (faces[h]).toFinset.card = 3) :
    T.originalFaceLabels h = (faces[h]).toFinset := by
  classical
  have hs : (faces[h]).toFinset ⊆ T.originalFaceLabels h := by
    intro v hv
    obtain ⟨hv17,hm⟩ := T.face_members h v (List.mem_toFinset.mp hv)
    apply Finset.mem_image.mpr
    refine ⟨T.site ⟨v,hv17⟩,hm,?_⟩
    change (T.siteEquiv.symm (T.siteEquiv ⟨v,hv17⟩)).val = v
    rw [T.siteEquiv.symm_apply_apply]
  have hi : Function.Injective (fun v : Fin 17 => (T.siteEquiv.symm v).val) :=
    Fin.val_injective.comp T.siteEquiv.symm.injective
  have hc : (T.originalFaceLabels h).card = 3 := by
    rw [originalFaceLabels,Finset.card_image_of_injective _ hi]
    exact (T.face h).card
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le hs
  rw [hc,hcard]

def node (i : ℕ) : Point :=
  if _ha : i<G.boundary.count then
    G.anchor (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner T.start i)
  else if hs : i-G.boundary.count<17 then
    G.centers (T.site ⟨i-G.boundary.count,hs⟩)
  else if hf : i-(G.boundary.count+17)<faces.length then
    (T.face ⟨i-(G.boundary.count+17),hf⟩).witness
  else (0,0)

def turn : ℕ → ℝ := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.anchorTurn T.start G.ownerTurn

theorem node_anchor (i : ℕ) (hi : i<G.boundary.count) :
    T.node i=G.anchor (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner T.start i) := by
  simp only [node,dite_eq_left hi]

theorem node_site (i : ℕ) (hi : i<17) :
    T.node (G.boundary.count+i)=G.centers (T.site ⟨i,hi⟩) := by
  have hn : ¬G.boundary.count+i<G.boundary.count := by omega
  simp only [node, dite_eq_right hn, Nat.add_sub_cancel_left, dite_eq_left hi]

/-- Every original center has one and only one certificate center node. -/
theorem every_center (v : Fin 17) :
    ∃! i : Fin 17, T.node (G.boundary.count+i.val) = G.centers v := by
  refine ⟨T.siteEquiv.symm v,?_,?_⟩
  · change T.node (G.boundary.count + (T.siteEquiv.symm v).val) = G.centers v
    rw [T.node_site _ (T.siteEquiv.symm v).isLt]
    change G.centers (T.siteEquiv (T.siteEquiv.symm v)) = _
    rw [T.siteEquiv.apply_symm_apply]
  · intro i hi
    rw [T.node_site _ i.isLt] at hi
    have he : T.site i = v := G.normalized.distinct hi
    apply T.siteEquiv.injective
    rw [T.siteEquiv.apply_symm_apply]
    exact he

theorem node_face (h : Fin faces.length) :
    T.node (G.boundary.count+17+h.val)=(T.face h).witness := by
  have hn : ¬G.boundary.count+17+h.val<G.boundary.count := by omega
  have hsub : G.boundary.count+17+h.val-G.boundary.count=17+h.val := by omega
  have hn' : ¬17+h.val<17 := by omega
  simp only [node, dite_eq_right hn, hsub, dite_eq_right hn', Nat.add_sub_cancel_left, dite_eq_left h.isLt]

theorem node_norm (i : ℕ) : sqNorm (T.node i)≤1 := by
  unfold node
  split_ifs with ha hs hf
  · exact (G.anchor_unit _).le
  · exact (unitDisk_iff _).mp (G.centers_in_disk _)
  · exact (G.face_witness_inside _).le
  · norm_num [sqNorm]

theorem anchor (i : ℕ) (hi : i<G.boundary.count) :
    T.node i=boundaryPoint (T.turn i) := by
  rw [T.node_anchor i hi]
  change boundaryPoint (G.boundary.turns (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner T.start i).succ) =
    boundaryPoint (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.anchorTurn T.start G.ownerTurn i)
  rw [DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.anchorTurn_point T.start G.ownerTurn i hi]
  exact congrArg boundaryPoint (G.ownerTurn_at (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner T.start i).succ).symm

theorem period : T.turn G.boundary.count=T.turn 0+1 :=
  DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.anchorTurn_period T.start G.ownerTurn

theorem ordered : ∀ i j,i≤j → j≤G.boundary.count → T.turn i≤T.turn j :=
  DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.anchorTurn_ordered T.start G.ownerTurn G.ownerTurn_period
    (fun _ _ hij hj => G.ownerTurn_ordered hij hj)

theorem arc_upper (i : ℕ) (hi : i<G.boundary.count) :
    T.turn (i+1)-T.turn i≤arcTurnCap := by
  rw [turn,DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.anchorTurn_step T.start G.ownerTurn G.ownerTurn_period ⟨i,hi⟩]
  exact (G.ownerTurn_gap _ (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner T.start (i+1)).isLt).le

theorem anchor_site_left (i : ℕ) (hi : i<G.boundary.count) :
    length (vsub (T.node i) (T.node (G.boundary.count+i)))≤ρ := by
  rw [T.node_anchor i hi,T.node_site i (lt_trans hi G.boundary_count_lt_seventeen)]
  rw [T.outer_site ⟨i,hi⟩]
  exact length_le_of_sq_le G.radius_nonneg
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods G.boundary) G.covering (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner T.start i)).1

theorem anchor_site_right (i : ℕ) (hi : i<G.boundary.count) :
    length (vsub (T.node i)
      (T.node (G.boundary.count+(i+1)%G.boundary.count)))≤ρ := by
  have hj : (i+1)%G.boundary.count<G.boundary.count := Nat.mod_lt _ G.boundary.count_pos
  rw [T.node_anchor i hi,T.node_site _ (lt_trans hj G.boundary_count_lt_seventeen)]
  rw [T.outer_site ⟨(i+1)%G.boundary.count,hj⟩,
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner_mod,DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner_next,← G.next_eq_finRotate]
  exact length_le_of_sq_le G.radius_nonneg
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods G.boundary) G.covering (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner T.start i)).2

theorem face_site_rod (h : Fin faces.length) (v : ℕ) (hv : v∈faces[h]) :
    length (vsub (T.node (G.boundary.count+v))
      (T.node (G.boundary.count+17+h.val)))≤ρ := by
  obtain ⟨hbound,hmem⟩ := T.face_members h v hv
  rw [T.node_site v hbound,T.node_face h,length_vsub_swap]
  exact length_le_of_sq_le G.radius_nonneg
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (T.face h)) G.covering G.normalized.no_three_collinear hmem)

/-- Every literal anchor or face rod in the finite table is an original
distance inequality of this same real cover. -/
theorem rod (e : Edge) (he : e∈DiskCovering.N17.Lower.Classification.BareRoles.rods G.boundary.count faces) :
    length (vsub (T.node e.1) (T.node e.2))≤ρ := by
  refine DiskCovering.Geometry.Rod.IndexedRodTable.length_le G.boundary.count 17 faces id sortedEdge T.node ρ
    (sorted_rod_length T.node) (fun i => T.anchor_site_left i i.isLt)
    (fun i => T.anchor_site_right i i.isLt) ?_ (DiskCovering.N17.Lower.Classification.BareRoles.mem_rods.mp he)
  intro i v hv
  rw [length_vsub_swap]
  exact T.face_site_rod i v hv

end ActualTable
end PreparedCover

/-- The two source rod-list conventions differ only in list order and in
which endpoint is written first.  Both retain all 24 anchor rods. -/
theorem direct_rods_table (faces : List Face) :
    (DirectCertificate.rods faces).toFinset =
      (BareRoles.rods 12 (faces.map faceVertices)).toFinset := by
  classical
  have hfaces : DiskCovering.Geometry.Rod.IndexedRodTable.faceEdges 12 17 (faces.map faceVertices) id sortedEdge =
      DiskCovering.Geometry.Rod.IndexedRodTable.faceEdges 12 17 faces faceVertices sortedEdge := by
    simp only [DiskCovering.Geometry.Rod.IndexedRodTable.faceEdges, List.zipIdx_map, List.flatMap_map]
    rfl
  ext e
  simp only [List.mem_toFinset, DirectCertificate.rods, DiskCovering.Geometry.Rod.IndexedRodTable.mem_orderedEdges,
    BareRoles.mem_rods, hfaces]

end
end DiskCovering.N17.Lower.Classification
