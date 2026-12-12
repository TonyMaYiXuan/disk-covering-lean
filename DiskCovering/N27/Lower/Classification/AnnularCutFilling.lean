module

public import DiskCovering.N27.Lower.Classification.Bundle01
meta import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Classification.ShellChordFilling
meta import DiskCovering.N27.Lower.Classification.ShellChordFilling
public import DiskCovering.N27.Lower.Classification.Bundle02
meta import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation
meta import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation

@[expose] public section


/-! An actual annular cut, without a Jordan or order premise.

Close an original shell arc by two real owner-to-shell edges and a real
walk using only owner labels. The unique full-face F₂ filling is constant
on all original central faces. At every support owner not visited by the
walk the exterior face coefficient is zero. Consequently all such support
edges lie on the same side of the selected shell arc. -/
namespace DiskCovering.N27.Lower.Classification.AnnularCutFilling
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients DiskCovering.N27.Lower.Classification.ShellChordFilling
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

theorem owner_not_block {o : Fin C.siteCount} (ho : o ∈ C.owners) : o ∉ C.block := by
  intro hB
  exact (mem_interiorSites.mp (C.block_subset_nonowners hB)) ho

/-- The chain may meet the central rim, but no central edge shared by two
block faces. Therefore all of its CENTRAL face coefficients are equal.
Faces outside the central block remain in the very same global filling. -/
theorem central_coefficients_constant {chain : Edge C.centers → ZMod 2}
    (F : FaceFilling C chain) (hdeep : deepSites C.centers ⊆ C.block)
    (hz : ∀ e : Edge C.centers, e.val ⊆ C.block →
      (∀ i : Index D, e ≠ boundaryEdge C D i) → chain e = 0)
    (f g : C.Face) (hfB : f.val ⊆ C.block) (hgB : g.val ⊆ C.block) :
    F.coeff f = F.coeff g := by
  have hpair (p q : C.Face) (hpB : p.val ⊆ C.block) (hqB : q.val ⊆ C.block)
      (v a : Fin C.siteCount) (hva : v ≠ a)
      (hvp : v ∈ p.val) (hap : a ∈ p.val) (hvq : v ∈ q.val) (haq : a ∈ q.val) :
      F.coeff p = F.coeff q := by
    by_cases hpq : p = q
    · exact congrArg F.coeff hpq
    have hnot : ¬((v,a) ∈ rim C.centers C.block ∨
        (a,v) ∈ rim C.centers C.block) := by
      intro hr
      have hc : (pairFaces C.centers C.block v a).card = 1 :=
        (pair_card_one_iff_rim C.prepared.normalizedCover hva).mpr hr
      have hle : (pairFaces C.centers C.block v a).card ≤ 1 := hc.le
      exact hpq (Finset.card_le_one.mp hle p
        (mem_pairFaces.mpr ⟨hpB,hvp,hap⟩) q (mem_pairFaces.mpr ⟨hqB,hvq,haq⟩))
    let hadj : VoronoiAdjacent C.centers v a :=
      ⟨hva,p.witness,p.witness_mem C.prepared.normalizedCover.no_three_collinear _ hvp,
        p.witness_mem C.prepared.normalizedCover.no_three_collinear _ hap⟩
    have heB : (edgeOfAdjacent hadj).val ⊆ C.block := by
      simpa only [edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff]
        using And.intro (hpB hvp) (hpB hap)
    apply F.equal_across_zero (C := C) (edgeOfAdjacent hadj)
      (hz _ heB (not_boundary_of_not_rim C D hadj hnot)) p q
    · simpa only [touch,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using And.intro hvp hap
    · simpa only [touch,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using And.intro hvq haq
  have hg : F.coeff g = F.coeff f :=
    DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation.all_faces C.prepared.normalizedCover C.root
      (Finset.mem_sdiff.mp C.originLabel_deep).2 hdeep C.block_card_ge_three
      (fun q => F.coeff q = F.coeff f)
      (fun p hp q hq v a hva hvp hap hvq haq hpf =>
        (hpair p q hp hq v a hva hvp hap hvq haq).symm.trans hpf)
      f g hfB hgB rfl
  exact hg.symm

theorem boundaryEdge_subset (i : Index D) : (boundaryEdge C D i).val ⊆ C.block := by
  simpa only [boundaryEdge,edgeOfAdjacent,Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using
    And.intro (shell_mem_block C D i) (shell_mem_block C D (finRotate D.size i))

theorem coefficient_at_untouched_support {chain : Edge C.centers → ZMod 2}
    (F : FaceFilling C chain) (i : Index D)
    (hz : ∀ e : Edge C.centers, D.support i ∈ e.val → chain e = 0) :
    chain (boundaryEdge C D i) = F.coeff (D.insideFace i) := by
  have hfg : D.insideFace i ≠ D.outsideFace i := by
    intro heq
    exact D.outside_not_subset C.block_subset_nonowners i
      (by simpa only [←heq] using D.inside_subset i)
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.prepared.normalizedCover (D.insideFace i) (D.inside_edge i)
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
    {chain : Edge C.centers → ZMod 2} (F : FaceFilling C chain)
    (hdeep : deepSites C.centers ⊆ C.block)
    (hz : ∀ e : Edge C.centers, e.val ⊆ C.block →
      (∀ i : Index D, e ≠ boundaryEdge C D i) → chain e = 0)
    (i j : Index D)
    (hi : ∀ e : Edge C.centers, D.support i ∈ e.val → chain e = 0)
    (hj : ∀ e : Edge C.centers, D.support j ∈ e.val → chain e = 0) :
    chain (boundaryEdge C D i) = chain (boundaryEdge C D j) := by
  exact (coefficient_at_untouched_support C D F i hi).trans
    ((central_coefficients_constant C D F hdeep hz
      (D.insideFace i) (D.insideFace j) (D.inside_subset i) (D.inside_subset j)).trans
      (coefficient_at_untouched_support C D F j hj).symm)

private theorem atom_zero_if_avoids (d e : Edge C.centers) (v : Fin C.siteCount)
    (hvd : v ∉ d.val) (hve : v ∈ e.val) : atom d e = 0 := by
  have hne : e ≠ d := by intro he; exact hvd (he ▸ hve)
  simp only [atom,hne,ite_false]

theorem walk_zero_at_avoided {o q : Fin C.siteCount} (p : (siteGraph C.centers).Walk o q)
    (v : Fin C.siteCount) (hv : v ∉ p.support) (e : Edge C.centers) (hve : v ∈ e.val) :
    walkChain p e = 0 := by
  apply walkChain_support p.support.toFinset p
    (fun z hz => by simpa only [List.mem_toFinset] using hz) e
  intro he
  exact hv (by simpa only [List.mem_toFinset] using he hve)

private theorem owner_walk_zero_on_block {o q : Fin C.siteCount}
    (p : (siteGraph C.centers).Walk o q) (hp : ∀ z ∈ p.support, z ∈ C.owners)
    (e : Edge C.centers) (heB : e.val ⊆ C.block) : walkChain p e = 0 := by
  apply walkChain_support C.owners p hp e
  intro heO
  exact owner_not_block C (heO (e.labels_mem 0)) (heB (e.labels_mem 0))

private theorem owner_atom_zero_on_block {u o : Fin C.siteCount}
    (h : VoronoiAdjacent C.centers u o) (ho : o ∈ C.owners)
    (e : Edge C.centers) (heB : e.val ⊆ C.block) :
    atom (edgeOfAdjacent h) e = 0 := by
  have hne : e ≠ edgeOfAdjacent h := by
    intro he
    apply owner_not_block C ho
    apply heB
    rw [he]
    simp [edgeOfAdjacent]
  simp only [atom,hne,ite_false]

/-- One physical chain, with the two endpoint spokes kept as actual edges. -/
def cutChain (start : Index D) (length : ℕ) {o q : Fin C.siteCount}
    (p : (siteGraph C.centers).Walk o q)
    (hleft : VoronoiAdjacent C.centers (site D start 0) o)
    (hright : VoronoiAdjacent C.centers (site D start length) q) :
    Edge C.centers → ZMod 2 :=
  pathChain C D start length + atom (edgeOfAdjacent hleft) +
    walkChain p + atom (edgeOfAdjacent hright)

theorem cutChain_closed (start : Index D) (length : ℕ) {o q : Fin C.siteCount}
    (p : (siteGraph C.centers).Walk o q)
    (hleft : VoronoiAdjacent C.centers (site D start 0) o)
    (hright : VoronoiAdjacent C.centers (site D start length) q) :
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

theorem cutChain_on_block (start : Index D) (length : ℕ) {o q : Fin C.siteCount}
    (p : (siteGraph C.centers).Walk o q) (hp : ∀ z ∈ p.support, z ∈ C.owners)
    (hleft : VoronoiAdjacent C.centers (site D start 0) o)
    (hright : VoronoiAdjacent C.centers (site D start length) q)
    (e : Edge C.centers) (heB : e.val ⊆ C.block) :
    cutChain C D start length p hleft hright e = pathChain C D start length e := by
  change ((pathChain C D start length e + atom (edgeOfAdjacent hleft) e) +
    walkChain p e) + atom (edgeOfAdjacent hright) e = _
  rw [owner_atom_zero_on_block C hleft (hp _ p.start_mem_support) e heB,
    owner_walk_zero_on_block C p hp e heB,
    owner_atom_zero_on_block C hright (hp _ p.end_mem_support) e heB]
  simp

theorem cutChain_zero_at_avoided_owner (start : Index D) (length : ℕ)
    {o q : Fin C.siteCount} (p : (siteGraph C.centers).Walk o q)
    (hleft : VoronoiAdjacent C.centers (site D start 0) o)
    (hright : VoronoiAdjacent C.centers (site D start length) q)
    (v : Fin C.siteCount) (hv : v ∈ C.owners) (havoid : v ∉ p.support)
    (e : Edge C.centers) (hve : v ∈ e.val) :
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
theorem avoided_supports_on_same_side (hdeep : deepSites C.centers ⊆ C.block)
    (start length : Index D) {o q : Fin C.siteCount}
    (p : (siteGraph C.centers).Walk o q) (hp : ∀ z ∈ p.support, z ∈ C.owners)
    (hleft : VoronoiAdjacent C.centers (site D start 0) o)
    (hright : VoronoiAdjacent C.centers (site D start length.val) q)
    (i j : Index D) (hi : D.support i ∉ p.support) (hj : D.support j ∉ p.support) :
    (DiskCovering.N27.Lower.Classification.ShellArcData.position start i < length.val ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position start j < length.val) := by
  let chain := cutChain C D start length.val p hleft hright
  let F := OwnerBoundaryCoefficients.FaceFilling.of_cycle C chain (cutChain_closed C D start length.val p hleft hright)
  have hz : ∀ e : Edge C.centers, e.val ⊆ C.block →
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
      if DiskCovering.N27.Lower.Classification.ShellArcData.position start v < length.val then (1 : ZMod 2) else 0 := by
    rw [show chain (boundaryEdge C D v) =
      pathChain C D start length.val (boundaryEdge C D v) from
        cutChain_on_block C D start length.val p hp hleft hright _
          (boundaryEdge_subset C D v)]
    rw [path_eval C D start v (finRotate D.size v) length.val
      (boundaryEdge C D v) rfl]
    exact DiskCovering.N27.Lower.Classification.ShellArcData.path_boundary_coefficient (shell_size_le_twelve C D)
      D.size_ge_three start length v
  rw [heval i,heval j] at he
  by_cases hiSide : DiskCovering.N27.Lower.Classification.ShellArcData.position start i < length.val
  · have hjSide : DiskCovering.N27.Lower.Classification.ShellArcData.position start j < length.val := by
      by_contra hjSide
      simp only [hiSide,hjSide,ite_true,ite_false] at he
      exact one_ne_zero he
    exact ⟨fun _ => hjSide,fun _ => hiSide⟩
  · have hjSide : ¬DiskCovering.N27.Lower.Classification.ShellArcData.position start j < length.val := by
      intro hjSide
      simp only [hiSide,hjSide,ite_false,ite_true] at he
      exact zero_ne_one he
    exact ⟨fun h => False.elim (hiSide h),fun h => False.elim (hjSide h)⟩

/-- Repeated support labels cannot surround other support labels on BOTH
open sides. The nil owner walk handles repeated physical owners exactly,
rather than splitting one owner into distinct occurrences. -/
theorem repeated_support_separation (hdeep : deepSites C.centers ⊆ C.block)
    (a b i j : Index D) (hab : D.support a = D.support b)
    (hi : D.support i ≠ D.support a) (hj : D.support j ≠ D.support a) :
    (DiskCovering.N27.Lower.Classification.ShellArcData.position a i < DiskCovering.N27.Lower.Classification.ShellArcData.position a b ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position a j < DiskCovering.N27.Lower.Classification.ShellArcData.position a b) := by
  let length := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point a length.val = b :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point (shell_size_le_twelve C D) D.size_ge_three a b
  let p : (siteGraph C.centers).Walk (D.support a) (D.support a) := .nil
  have hp : ∀ z ∈ p.support, z ∈ C.owners := by
    intro z hz
    have hz' : z = D.support a := by simpa only [p,SimpleGraph.Walk.support_nil,
      List.mem_singleton] using hz
    simpa only [hz',DiskCovering.N27.Lower.Classification.ActualCompetitor.owners] using D.support_outer a
  have hleft : VoronoiAdjacent C.centers (site D a 0) (D.support a) := by
    simpa only [site,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,siteGraph] using
      ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_left_adj D a)
  have hright : VoronoiAdjacent C.centers (site D a length.val) (D.support a) := by
    simpa only [site,hend,hab,siteGraph] using
      ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_left_adj D b)
  apply avoided_supports_on_same_side C D hdeep a length p hp hleft hright i j
  · simpa only [p,SimpleGraph.Walk.support_nil,List.mem_singleton] using hi
  · simpa only [p,SimpleGraph.Walk.support_nil,List.mem_singleton] using hj


/-- Only cyclic arithmetic on the actual at-most-eighteen owner labels. -/
def ownerCoordinateCheck : Bool := decide
  (∀ n : Fin 19, ∀ start j : Fin n.val,
    DiskCovering.N27.Lower.Classification.ShellArcData.point start (DiskCovering.N27.Lower.Classification.ShellArcData.position start j) = j ∧
      DiskCovering.N27.Lower.Classification.ShellArcData.position start (DiskCovering.N27.Lower.Classification.ShellArcData.point start j.val) = j.val)

theorem owner_coordinate_check : ownerCoordinateCheck = true := by native_decide

theorem owner_count_le_eighteen : C.ownerCycle.count ≤ 18 := by
  rw [C.ownerCycle_count]
  exact C.owners_range.2

theorem owner_point_position (start v : Fin C.ownerCycle.count) :
    DiskCovering.N27.Lower.Classification.ShellArcData.point start (DiskCovering.N27.Lower.Classification.ShellArcData.position start v) = v :=
  ((of_decide_eq_true owner_coordinate_check)
    ⟨C.ownerCycle.count,by have := owner_count_le_eighteen C; omega⟩ start v).1

theorem owner_position_point (start j : Fin C.ownerCycle.count) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position start (DiskCovering.N27.Lower.Classification.ShellArcData.point start j.val) = j.val :=
  ((of_decide_eq_true owner_coordinate_check)
    ⟨C.ownerCycle.count,by have := owner_count_le_eighteen C; omega⟩ start j).2

def ownerPoint (start : Fin C.ownerCycle.count) (j : ℕ) : Fin C.siteCount :=
  C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point start j)

theorem owner_next_point (start : Fin C.ownerCycle.count) (j : ℕ) :
    C.ownerCycle.next (DiskCovering.N27.Lower.Classification.ShellArcData.point start j) = DiskCovering.N27.Lower.Classification.ShellArcData.point start (j+1) := by
  rw [DiskCovering.N27.Lower.Classification.ShellArcData.point_succ]
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (DiskCovering.N27.Lower.Classification.ShellArcData.point start j)).symm

theorem owner_step (start : Fin C.ownerCycle.count) (j : ℕ) :
    VoronoiAdjacent C.centers (ownerPoint C start j) (ownerPoint C start (j+1)) := by
  change VoronoiAdjacent C.centers
    (C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point start j))
    (C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point start (j+1)))
  rw [←owner_next_point C start j]
  exact owner_step_adjacent C (DiskCovering.N27.Lower.Classification.ShellArcData.point start j)

def ownerWalk (start : Fin C.ownerCycle.count) :
    (length : ℕ) → (siteGraph C.centers).Walk
      (ownerPoint C start 0) (ownerPoint C start length)
  | 0 => .nil
  | length+1 => (ownerWalk start length).append (.cons (owner_step C start length) .nil)

theorem ownerWalk_support (start : Fin C.ownerCycle.count) (length : ℕ) :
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

theorem ownerWalk_owners (start : Fin C.ownerCycle.count) (length : ℕ) :
    ∀ v ∈ (ownerWalk C start length).support, v ∈ C.owners := by
  intro v hv
  obtain ⟨j,_,hv⟩ := ownerWalk_support C start length v hv
  simpa only [hv,ownerPoint,DiskCovering.N27.Lower.Classification.ActualCompetitor.owners] using
    C.ownerCycle.owner_boundary (DiskCovering.N27.Lower.Classification.ShellArcData.point start j)

theorem ownerWalk_avoids (start : Fin C.ownerCycle.count) (length : ℕ)
    (i : Index D)
    (havoid : ∀ j ≤ length, DiskCovering.N27.Lower.Classification.ShellArcData.point start j ≠ C.supportCycleIndex D i) :
    D.support i ∉ (ownerWalk C start length).support := by
  intro hi
  obtain ⟨j,hj,hij⟩ := ownerWalk_support C start length (D.support i) hi
  apply havoid j hj
  apply C.ownerCycle.owner_injective
  exact hij.symm.trans (C.supportCycleIndex_label D i).symm

/-- Pure endpoint-and-avoidance version on the ONE actual owner cycle.
A length-zero owner arc is allowed and keeps repeated owners identified. -/
theorem owner_arc_separation (hdeep : deepSites C.centers ⊆ C.block)
    (a b i j : Index D) (length : ℕ)
    (hend : DiskCovering.N27.Lower.Classification.ShellArcData.point (C.supportCycleIndex D a) length = C.supportCycleIndex D b)
    (hi : ∀ t ≤ length,
      DiskCovering.N27.Lower.Classification.ShellArcData.point (C.supportCycleIndex D a) t ≠ C.supportCycleIndex D i)
    (hj : ∀ t ≤ length,
      DiskCovering.N27.Lower.Classification.ShellArcData.point (C.supportCycleIndex D a) t ≠ C.supportCycleIndex D j) :
    (DiskCovering.N27.Lower.Classification.ShellArcData.position a i < DiskCovering.N27.Lower.Classification.ShellArcData.position a b ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position a j < DiskCovering.N27.Lower.Classification.ShellArcData.position a b) := by
  let shellLength := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b
  let p := ownerWalk C (C.supportCycleIndex D a) length
  have hsend : DiskCovering.N27.Lower.Classification.ShellArcData.point a shellLength.val = b :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point (shell_size_le_twelve C D) D.size_ge_three a b
  have hleft : VoronoiAdjacent C.centers (site D a 0)
      (ownerPoint C (C.supportCycleIndex D a) 0) := by
    simpa only [site,ownerPoint,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,C.supportCycleIndex_label,siteGraph] using
      ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_left_adj D a)
  have hright : VoronoiAdjacent C.centers (site D a shellLength.val)
      (ownerPoint C (C.supportCycleIndex D a) length) := by
    simpa only [site,ownerPoint,hsend,hend,C.supportCycleIndex_label,siteGraph] using
      ((siteGraph C.centers).adj_comm _ _).mp (C.central_support_left_adj D b)
  exact avoided_supports_on_same_side C D hdeep a shellLength p
    (ownerWalk_owners C _ _) hleft hright i j
    (ownerWalk_avoids C D _ _ i hi) (ownerWalk_avoids C D _ _ j hj)

/-- Fully discrete weak circular order, with every closed outer endpoint
retained. The two outer supports lie outside the closed forward owner arc;
the conclusion says they cannot be separated by its paired shell arc. -/
theorem owner_interval_separation (hdeep : deepSites C.centers ⊆ C.block)
    (a b i j : Index D)
    (hi : DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D a) (C.supportCycleIndex D b) <
      DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D a) (C.supportCycleIndex D i))
    (hj : DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D a) (C.supportCycleIndex D b) <
      DiskCovering.N27.Lower.Classification.ShellArcData.position (C.supportCycleIndex D a) (C.supportCycleIndex D j)) :
    (DiskCovering.N27.Lower.Classification.ShellArcData.position a i < DiskCovering.N27.Lower.Classification.ShellArcData.position a b ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position a j < DiskCovering.N27.Lower.Classification.ShellArcData.position a b) := by
  let start := C.supportCycleIndex D a
  let length := DiskCovering.N27.Lower.Classification.ShellArcData.position start (C.supportCycleIndex D b)
  have hlength : length < C.ownerCycle.count :=
    Nat.mod_lt _ C.ownerCycle.count_pos
  have avoid (v : Index D)
      (hv : length < DiskCovering.N27.Lower.Classification.ShellArcData.position start (C.supportCycleIndex D v)) :
      ∀ t ≤ length, DiskCovering.N27.Lower.Classification.ShellArcData.point start t ≠ C.supportCycleIndex D v := by
    intro t ht he
    let k : Fin C.ownerCycle.count := ⟨t,lt_of_le_of_lt ht hlength⟩
    have hpos : DiskCovering.N27.Lower.Classification.ShellArcData.position start (DiskCovering.N27.Lower.Classification.ShellArcData.point start t) = t :=
      owner_position_point C start k
    rw [he] at hpos
    omega
  exact owner_arc_separation C D hdeep a b i j length
    (owner_point_position C start _) (avoid i hi) (avoid j hj)



/-- Pure finite conditions handed to the support-word consumer. They refer
to one support map, use both sides of every cyclic cut, and keep repetitions
as equality of that same map. -/
structure SupportSeparation {n m : ℕ} (s : Fin n → Fin m) : Prop where
  outside_arc : ∀ a b i j,
    DiskCovering.N27.Lower.Classification.ShellArcData.position (s a) (s b) < DiskCovering.N27.Lower.Classification.ShellArcData.position (s a) (s i) →
    DiskCovering.N27.Lower.Classification.ShellArcData.position (s a) (s b) < DiskCovering.N27.Lower.Classification.ShellArcData.position (s a) (s j) →
    (DiskCovering.N27.Lower.Classification.ShellArcData.position a i < DiskCovering.N27.Lower.Classification.ShellArcData.position a b ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position a j < DiskCovering.N27.Lower.Classification.ShellArcData.position a b)
  repeated : ∀ a b i j, s a = s b → s i ≠ s a → s j ≠ s a →
    (DiskCovering.N27.Lower.Classification.ShellArcData.position a i < DiskCovering.N27.Lower.Classification.ShellArcData.position a b ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.position a j < DiskCovering.N27.Lower.Classification.ShellArcData.position a b)

theorem actual_support_separation (hdeep : deepSites C.centers ⊆ C.block) :
    SupportSeparation (C.supportCycleIndex D) := by
  constructor
  · exact owner_interval_separation C D hdeep
  · intro a b i j hab hi hj
    have hlabel : D.support a = D.support b := by
      rw [←C.supportCycleIndex_label D a,←C.supportCycleIndex_label D b,hab]
    have hne (v : Index D) (hv : C.supportCycleIndex D v ≠ C.supportCycleIndex D a) :
        D.support v ≠ D.support a := by
      intro he
      apply hv
      apply C.ownerCycle.owner_injective
      simpa only [C.supportCycleIndex_label] using he
    exact repeated_support_separation C D hdeep a b i j hlabel (hne i hi) (hne j hj)






end
end DiskCovering.N27.Lower.Classification.AnnularCutFilling

