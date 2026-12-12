module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Chain
public import DiskCovering.N25.Lower.Classification.BoundarySteps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (C : Prepared25 R) (D : Data C.center C.centralBlock)

theorem owner_not_block {o : Fin C.m} (ho : o ∈ (unitBoundaryCells C.center)) : o ∉ C.centralBlock := by
  intro hB
  exact (mem_interiorSites.mp (C.centralCutData.interior hB)) ho

/-- The chain may meet the central rim, but no central edge shared by two
block faces. Therefore all of its CENTRAL face coefficients are equal.
Faces outside the central block remain in the very same global filling. -/
theorem central_coefficients_constant {chain : Edge C.center → ZMod 2}
    (F : FaceFilling C chain) (hdeep : deepSites C.center ⊆ C.centralBlock)
    (hz : ∀ e : Edge C.center, e.val ⊆ C.centralBlock →
      (∀ i : Index D, e ≠ boundaryEdge C D i) → chain e = 0)
    (f g : (VoronoiFace C.center)) (hfB : f.val ⊆ C.centralBlock) (hgB : g.val ⊆ C.centralBlock) :
    F.coeff f = F.coeff g := by
  have hpair (p q : (VoronoiFace C.center)) (hpB : p.val ⊆ C.centralBlock) (hqB : q.val ⊆ C.centralBlock)
      (v a : Fin C.m) (hva : v ≠ a)
      (hvp : v ∈ p.val) (hap : a ∈ p.val) (hvq : v ∈ q.val) (haq : a ∈ q.val) :
      F.coeff p = F.coeff q := by
    by_cases hpq : p = q
    · exact congrArg F.coeff hpq
    have hnot : ¬((v,a) ∈ rim C.center C.centralBlock ∨
        (a,v) ∈ rim C.center C.centralBlock) := by
      intro hr
      have hc : (pairFaces C.center C.centralBlock v a).card = 1 :=
        (pair_card_one_iff_rim C.normalizedCover hva).mpr hr
      have hle : (pairFaces C.center C.centralBlock v a).card ≤ 1 := hc.le
      exact hpq (Finset.card_le_one.mp hle p
        (mem_pairFaces.mpr ⟨hpB,hvp,hap⟩) q (mem_pairFaces.mpr ⟨hqB,hvq,haq⟩))
    let hadj : VoronoiAdjacent C.center v a :=
      ⟨hva,p.witness,p.witness_mem C.normalizedCover.no_three_collinear _ hvp,
        p.witness_mem C.normalizedCover.no_three_collinear _ hap⟩
    have heB : (edgeOfAdjacent hadj).val ⊆ C.centralBlock := by
      simpa only [edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff]
        using And.intro (hpB hvp) (hpB hap)
    apply F.equal_across_zero (C := C) (edgeOfAdjacent hadj)
      (hz _ heB (not_boundary_of_not_rim C D hadj hnot)) p q
    · simpa only [touch,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using And.intro hvp hap
    · simpa only [touch,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using And.intro hvq haq
  have hg : F.coeff g = F.coeff f :=
    DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation.all_faces C.normalizedCover C.originSite
      (Finset.mem_sdiff.mp C.originSite_deep).2 hdeep (by have h := C.central_block_eight; change 8≤(DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock C.originSite).card at h; omega)
      (fun q => F.coeff q = F.coeff f)
      (fun p hp q hq v a hva hvp hap hvq haq hpf =>
        (hpair p q hp hq v a hva hvp hap hvq haq).symm.trans hpf)
      f g hfB hgB rfl
  exact hg.symm

theorem boundaryEdge_subset (i : Index D) : (boundaryEdge C D i).val ⊆ C.centralBlock := by
  simpa only [boundaryEdge,edgeOfAdjacent,Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using
    And.intro (shell_mem_block C D i) (shell_mem_block C D (finRotate D.size i))

theorem coefficient_at_untouched_support {chain : Edge C.center → ZMod 2}
    (F : FaceFilling C chain) (i : Index D)
    (hz : ∀ e : Edge C.center, D.support i ∈ e.val → chain e = 0) :
    chain (boundaryEdge C D i) = F.coeff (D.insideFace i) := by
  have hfg : D.insideFace i ≠ D.outsideFace i := by
    intro heq
    have hInterior : C.centralBlock ⊆ interiorSites C.center := C.centralCutData.interior
    exact D.outside_not_subset hInterior i
      (by simpa only [←heq] using D.inside_subset i)
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.normalizedCover (D.insideFace i) (D.inside_edge i)
  have hinside : touch (D.insideFace i) (boundaryEdge C D i) := by
    simpa only [touch,boundaryEdge,edgeOfAdjacent,Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro ha hb
  have houtside : touch (D.outsideFace i) (boundaryEdge C D i) := by
    simp [touch,boundaryEdge,edgeOfAdjacent,D.outside_vertices]
  have ho : F.coeff (D.outsideFace i) = 0 :=
    F.zero_at_untouched_owner (C := C) (D.support i) (D.support_outer i) hz
      (D.outsideFace i) (by rw [D.outside_vertices]; simp)
  have he := F.two_face_equation (C := C) (boundaryEdge C D i)
    (D.insideFace i) (D.outsideFace i) hfg hinside houtside
  simpa only [ho,add_zero] using he.symm

/-- An explicit equation, before any ordering convention is chosen. -/
theorem untouched_supports_have_equal_boundary_coefficients
    {chain : Edge C.center → ZMod 2} (F : FaceFilling C chain)
    (hdeep : deepSites C.center ⊆ C.centralBlock)
    (hz : ∀ e : Edge C.center, e.val ⊆ C.centralBlock →
      (∀ i : Index D, e ≠ boundaryEdge C D i) → chain e = 0)
    (i j : Index D)
    (hi : ∀ e : Edge C.center, D.support i ∈ e.val → chain e = 0)
    (hj : ∀ e : Edge C.center, D.support j ∈ e.val → chain e = 0) :
    chain (boundaryEdge C D i) = chain (boundaryEdge C D j) := by
  exact (coefficient_at_untouched_support C D F i hi).trans
    ((central_coefficients_constant C D F hdeep hz
      (D.insideFace i) (D.insideFace j) (D.inside_subset i) (D.inside_subset j)).trans
      (coefficient_at_untouched_support C D F j hj).symm)

private theorem atom_zero_if_avoids (d e : Edge C.center) (v : Fin C.m)
    (hvd : v ∉ d.val) (hve : v ∈ e.val) : atom d e = 0 := by
  have hne : e ≠ d := by intro he; exact hvd (he ▸ hve)
  simp only [atom,hne,ite_false]

theorem walk_zero_at_avoided {o q : Fin C.m} (p : (siteGraph C.center).Walk o q)
    (v : Fin C.m) (hv : v ∉ p.support) (e : Edge C.center) (hve : v ∈ e.val) :
    walkChain p e = 0 := by
  apply walkChain_support p.support.toFinset p
    (fun z hz => by simpa only [List.mem_toFinset] using hz) e
  intro he
  exact hv (by simpa only [List.mem_toFinset] using he hve)

private theorem owner_walk_zero_on_block {o q : Fin C.m}
    (p : (siteGraph C.center).Walk o q) (hp : ∀ z ∈ p.support, z ∈ (unitBoundaryCells C.center))
    (e : Edge C.center) (heB : e.val ⊆ C.centralBlock) : walkChain p e = 0 := by
  apply walkChain_support (unitBoundaryCells C.center) p hp e
  intro heO
  exact owner_not_block C (heO (e.labels_mem 0)) (heB (e.labels_mem 0))

private theorem owner_atom_zero_on_block {u o : Fin C.m}
    (h : VoronoiAdjacent C.center u o) (ho : o ∈ (unitBoundaryCells C.center))
    (e : Edge C.center) (heB : e.val ⊆ C.centralBlock) :
    atom (edgeOfAdjacent h) e = 0 := by
  have hne : e ≠ edgeOfAdjacent h := by
    intro he
    apply owner_not_block C ho
    apply heB
    rw [he]
    simp [edgeOfAdjacent]
  simp only [atom,hne,ite_false]

/-- One physical chain, with the two endpoint spokes kept as actual edges. -/
def cutChain (start : Index D) (length : ℕ) {o q : Fin C.m}
    (p : (siteGraph C.center).Walk o q)
    (hleft : VoronoiAdjacent C.center (site D start 0) o)
    (hright : VoronoiAdjacent C.center (site D start length) q) :
    Edge C.center → ZMod 2 :=
  pathChain C D start length + atom (edgeOfAdjacent hleft) +
    walkChain p + atom (edgeOfAdjacent hright)

theorem cutChain_closed (start : Index D) (length : ℕ) {o q : Fin C.m}
    (p : (siteGraph C.center).Walk o q)
    (hleft : VoronoiAdjacent C.center (site D start 0) o)
    (hright : VoronoiAdjacent C.center (site D start length) q) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin
      (cutChain C D start length p hleft hright) = 0 := by
  rw [cutChain,map_add,map_add,map_add,path_boundary,incidence_atom,
    walkChain_boundary,incidence_atom]
  funext v
  change (((endpoint (site D start 0) v + endpoint (site D start length) v) +
    (endpoint (site D start 0) v + endpoint o v)) +
    (endpoint o v + endpoint q v)) +
    (endpoint (site D start length) v + endpoint q v) = 0
  calc
    _ = (endpoint (site D start 0) v + endpoint (site D start 0) v) +
        (endpoint (site D start length) v + endpoint (site D start length) v) +
        (endpoint o v + endpoint o v) + (endpoint q v + endpoint q v) := by ring
    _ = 0 := by simp

theorem cutChain_on_block (start : Index D) (length : ℕ) {o q : Fin C.m}
    (p : (siteGraph C.center).Walk o q) (hp : ∀ z ∈ p.support, z ∈ (unitBoundaryCells C.center))
    (hleft : VoronoiAdjacent C.center (site D start 0) o)
    (hright : VoronoiAdjacent C.center (site D start length) q)
    (e : Edge C.center) (heB : e.val ⊆ C.centralBlock) :
    cutChain C D start length p hleft hright e = pathChain C D start length e := by
  change ((pathChain C D start length e + atom (edgeOfAdjacent hleft) e) +
    walkChain p e) + atom (edgeOfAdjacent hright) e = _
  rw [owner_atom_zero_on_block C hleft (hp _ p.start_mem_support) e heB,
    owner_walk_zero_on_block C p hp e heB,
    owner_atom_zero_on_block C hright (hp _ p.end_mem_support) e heB]
  simp

theorem cutChain_zero_at_avoided_owner (start : Index D) (length : ℕ)
    {o q : Fin C.m} (p : (siteGraph C.center).Walk o q)
    (hleft : VoronoiAdjacent C.center (site D start 0) o)
    (hright : VoronoiAdjacent C.center (site D start length) q)
    (v : Fin C.m) (hv : v ∈ (unitBoundaryCells C.center)) (havoid : v ∉ p.support)
    (e : Edge C.center) (hve : v ∈ e.val) :
    cutChain C D start length p hleft hright e = 0 := by
  have hvshell (j : ℕ) : v ≠ site D start j := by
    intro he
    exact owner_not_block C hv (by simpa only [he] using site_mem_block C D start j)
  have hvo : v ≠ o := by
    intro he
    exact havoid (by simpa only [he] using p.start_mem_support)
  have hvq : v ≠ q := by
    intro he
    exact havoid (by simpa only [he] using p.end_mem_support)
  have hL : v ∉ (edgeOfAdjacent hleft).val := by
    simp only [edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hvshell 0,hvo⟩
  have hQ : v ∉ (edgeOfAdjacent hright).val := by
    simp only [edgeOfAdjacent,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hvshell length,hvq⟩
  change ((pathChain C D start length e + atom (edgeOfAdjacent hleft) e) +
    walkChain p e) + atom (edgeOfAdjacent hright) e = 0
  rw [path_zero_of_avoids C D start length e v (fun j _ => hvshell j) hve,
    atom_zero_if_avoids C _ e v hL hve,walk_zero_at_avoided C p v havoid e hve,
    atom_zero_if_avoids C _ e v hQ hve]
  simp

/-- Weak circular separation, directly from the actual cover. Both closed
shell endpoints and every vertex of the original owner walk are accounted
for. No selected owner order or full outer triangulation is an assumption. -/
theorem avoided_supports_on_same_side (hdeep : deepSites C.center ⊆ C.centralBlock)
    (start length : Index D) {o q : Fin C.m}
    (p : (siteGraph C.center).Walk o q) (hp : ∀ z ∈ p.support, z ∈ (unitBoundaryCells C.center))
    (hleft : VoronoiAdjacent C.center (site D start 0) o)
    (hright : VoronoiAdjacent C.center (site D start length.val) q)
    (i j : Index D) (hi : D.support i ∉ p.support) (hj : D.support j ∉ p.support) :
    (Arc.position start i < length.val ↔
      Arc.position start j < length.val) := by
  let chain := cutChain C D start length.val p hleft hright
  let F := FaceFilling.of_cycle C chain (cutChain_closed C D start length.val p hleft hright)
  have hz : ∀ e : Edge C.center, e.val ⊆ C.centralBlock →
      (∀ i : Index D, e ≠ boundaryEdge C D i) → chain e = 0 := by
    intro e heB hne
    exact (cutChain_on_block C D start length.val p hp hleft hright e heB).trans
      (path_zero_nonboundary C D start length.val e hne)
  have he := untouched_supports_have_equal_boundary_coefficients C D F hdeep hz i j
    (fun e hoe => cutChain_zero_at_avoided_owner C D start length.val p hleft hright
      (D.support i) (D.support_outer i) hi e hoe)
    (fun e hoe => cutChain_zero_at_avoided_owner C D start length.val p hleft hright
      (D.support j) (D.support_outer j) hj e hoe)
  have heval (v : Index D) : chain (boundaryEdge C D v) =
      if Arc.position start v < length.val then (1 : ZMod 2) else 0 := by
    rw [show chain (boundaryEdge C D v) =
      pathChain C D start length.val (boundaryEdge C D v) from
        cutChain_on_block C D start length.val p hp hleft hright _
          (boundaryEdge_subset C D v)]
    rw [path_eval C D start v (finRotate D.size v) length.val
      (boundaryEdge C D v) rfl]
    exact Arc.path_boundary_coefficient D.size_ge_three start v length.val length.isLt
  rw [heval i,heval j] at he
  by_cases hiSide : Arc.position start i < length.val
  · have hjSide : Arc.position start j < length.val := by
      by_contra hjSide
      simp only [hiSide,hjSide,ite_true,ite_false] at he
      exact one_ne_zero he
    exact ⟨fun _ => hjSide,fun _ => hiSide⟩
  · have hjSide : ¬Arc.position start j < length.val := by
      intro hjSide
      simp only [hiSide,hjSide,ite_false,ite_true] at he
      exact zero_ne_one he
    exact ⟨fun h => False.elim (hiSide h),fun h => False.elim (hjSide h)⟩

def ownerPoint (start : Fin C.boundary.count) (j : Nat) : Fin C.m :=
  C.boundary.owner (Arc.point start j)

theorem owner_next_point (start : Fin C.boundary.count) (j : ℕ) :
    C.boundary.next (Arc.point start j) = Arc.point start (j+1) := by
  rw [Arc.point_succ]
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (Arc.point start j)).symm

theorem owner_step (start : Fin C.boundary.count) (j : ℕ) :
    VoronoiAdjacent C.center (ownerPoint C start j) (ownerPoint C start (j+1)) := by
  change VoronoiAdjacent C.center
    (C.boundary.owner (Arc.point start j))
    (C.boundary.owner (Arc.point start (j+1)))
  rw [←owner_next_point C start j]
  exact C.boundary_step_adjacent _

def ownerWalk (start : Fin C.boundary.count) :
    (length : ℕ) → (siteGraph C.center).Walk
      (ownerPoint C start 0) (ownerPoint C start length)
  | 0 => .nil
  | length+1 => (ownerWalk start length).append (.cons (owner_step C start length) .nil)

theorem ownerWalk_support (start : Fin C.boundary.count) (length : ℕ) :
    ∀ v ∈ (ownerWalk C start length).support,
      ∃ j ≤ length, v = ownerPoint C start j := by
  induction length with
  | zero =>
    intro v hv
    exact ⟨0,le_rfl,by simpa only [ownerWalk,SimpleGraph.Walk.support_nil,
      List.mem_singleton] using hv⟩
  | succ length ih =>
    intro v hv
    change v ∈ ((ownerWalk C start length).append
      (.cons (owner_step C start length) .nil)).support at hv
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
    · obtain ⟨j,hj,hv⟩ := ih v hv
      exact ⟨j,by omega,hv⟩
    · have hv' : v = ownerPoint C start length ∨ v = ownerPoint C start (length+1) := by
        change v ∈ [ownerPoint C start length,ownerPoint C start (length+1)] at hv
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hv
      rcases hv' with hv' | hv'
      · exact ⟨length,by omega,hv'⟩
      · exact ⟨length+1,le_rfl,hv'⟩

theorem ownerWalk_owners (start : Fin C.boundary.count) (length : ℕ) :
    ∀ v ∈ (ownerWalk C start length).support, v ∈ (unitBoundaryCells C.center) := by
  intro v hv
  obtain ⟨j,_,hv⟩ := ownerWalk_support C start length v hv
  rw [hv, ownerPoint]
  exact (C.boundary.owner_range _).2 ⟨Arc.point start j, rfl⟩

theorem ownerWalk_avoids (start : Fin C.boundary.count) (length : ℕ)
    (i : Index D)
    (havoid : ∀ j ≤ length, Arc.point start j ≠ C.centralSupporter D i) :
    D.support i ∉ (ownerWalk C start length).support := by
  intro hi
  obtain ⟨j,hj,hij⟩ := ownerWalk_support C start length (D.support i) hi
  apply havoid j hj
  apply C.boundary.owner_injective
  exact hij.symm.trans (C.centralSupporter_owner D i).symm

/-- Pure endpoint-and-avoidance version on the ONE actual owner cycle.
A length-zero owner arc is allowed and keeps repeated owners identified. -/
theorem owner_arc_separation (hdeep : deepSites C.center ⊆ C.centralBlock)
    (a b i j : Index D) (length : ℕ)
    (hend : Arc.point (C.centralSupporter D a) length = C.centralSupporter D b)
    (hi : ∀ t ≤ length,
      Arc.point (C.centralSupporter D a) t ≠ C.centralSupporter D i)
    (hj : ∀ t ≤ length,
      Arc.point (C.centralSupporter D a) t ≠ C.centralSupporter D j) :
    (Arc.position a i < Arc.position a b ↔
      Arc.position a j < Arc.position a b) := by
  let shellLength := Arc.endpoint a b
  let p := ownerWalk C (C.centralSupporter D a) length
  have hsend : Arc.point a shellLength.val = b :=
    Arc.point_position a b
  have hleft : VoronoiAdjacent C.center (site D a 0)
      (ownerPoint C (C.centralSupporter D a) 0) := by
    simpa only [site,ownerPoint,Arc.point_zero,C.centralSupporter_owner,siteGraph] using
      ((siteGraph C.center).adj_comm _ _).mp (C.central_support_left_adj D a)
  have hright : VoronoiAdjacent C.center (site D a shellLength.val)
      (ownerPoint C (C.centralSupporter D a) length) := by
    simpa only [site,ownerPoint,hsend,hend,C.centralSupporter_owner,siteGraph] using
      ((siteGraph C.center).adj_comm _ _).mp (C.central_support_left_adj D b)
  exact avoided_supports_on_same_side C D hdeep a shellLength p
    (ownerWalk_owners C _ _) hleft hright i j
    (ownerWalk_avoids C D _ _ i hi) (ownerWalk_avoids C D _ _ j hj)

/-- Fully discrete weak circular order, with every closed outer endpoint
retained. The two outer supports lie outside the closed forward owner arc;
the conclusion says they cannot be separated by its paired shell arc. -/
theorem owner_interval_separation (hdeep : deepSites C.center ⊆ C.centralBlock)
    (a b i j : Index D)
    (hi : Arc.position (C.centralSupporter D a) (C.centralSupporter D b) <
      Arc.position (C.centralSupporter D a) (C.centralSupporter D i))
    (hj : Arc.position (C.centralSupporter D a) (C.centralSupporter D b) <
      Arc.position (C.centralSupporter D a) (C.centralSupporter D j)) :
    (Arc.position a i < Arc.position a b ↔
      Arc.position a j < Arc.position a b) := by
  let start := C.centralSupporter D a
  let length := Arc.position start (C.centralSupporter D b)
  have hlength : length < C.boundary.count :=
    Nat.mod_lt _ C.boundary.count_pos
  have avoid (v : Index D)
      (hv : length < Arc.position start (C.centralSupporter D v)) :
      ∀ t ≤ length, Arc.point start t ≠ C.centralSupporter D v := by
    intro t ht he
    let k : Fin C.boundary.count := ⟨t,lt_of_le_of_lt ht hlength⟩
    have hpos : Arc.position start (Arc.point start t) = t :=
      Arc.position_point start k
    rw [he] at hpos
    omega
  exact owner_arc_separation C D hdeep a b i j length
    (Arc.point_position start _) (avoid i hi) (avoid j hj)

structure SupportSeparation {n m : ℕ} (s : Fin n → Fin m) : Prop where
  outside_arc : ∀ a b i j,
    Arc.position (s a) (s b) < Arc.position (s a) (s i) →
    Arc.position (s a) (s b) < Arc.position (s a) (s j) →
    (Arc.position a i < Arc.position a b ↔
      Arc.position a j < Arc.position a b)
  repeated : ∀ a b i j, s a = s b → s i ≠ s a → s j ≠ s a →
    (Arc.position a i < Arc.position a b ↔
      Arc.position a j < Arc.position a b)

theorem actual_support_separation : SupportSeparation (C.centralSupporter D) := by
  let H := owner_interval_separation C D C.deep_in_centralBlock
  refine ⟨H,?_⟩
  intro a b i j hab hi hj
  apply H a b i j
  all_goals rw [←hab]
  all_goals
    have ha := (C.centralSupporter D a).isLt
    have hm : 0<C.boundary.count := C.boundary.count_pos
    simp only [Arc.position]
    rw [show (C.centralSupporter D a).val+C.boundary.count-(C.centralSupporter D a).val =
      C.boundary.count by omega,Nat.mod_self]
  · by_contra h
    have hv := (C.centralSupporter D i).isLt
    have hz : Arc.position (C.centralSupporter D a) (C.centralSupporter D i)=0 := Nat.eq_zero_of_not_pos h
    have hp := Arc.point_position (C.centralSupporter D a) (C.centralSupporter D i)
    rw [hz,Arc.point_zero] at hp
    exact hi hp.symm
  · by_contra h
    have hv := (C.centralSupporter D j).isLt
    have hz : Arc.position (C.centralSupporter D a) (C.centralSupporter D j)=0 := Nat.eq_zero_of_not_pos h
    have hp := Arc.point_position (C.centralSupporter D a) (C.centralSupporter D j)
    rw [hz,Arc.point_zero] at hp
    exact hj hp.symm

end
end DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior
