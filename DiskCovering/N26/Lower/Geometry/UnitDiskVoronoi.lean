module

public import DiskCovering.Geometry.UnitDiskVoronoi.FiniteFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence
public import DiskCovering.Geometry.UnitDiskVoronoi.PairIncidence
public import DiskCovering.N26.Lower.Geometry.RadialBoundaryIncidence
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCount

@[expose] public section

/-!
The full actual site links of a normalized cover below radius one half.

The outer edge set is extracted from the original responsibility cycle.
Common-cell extrema prove one actual triangle at an outer edge and two
at every other edge.  Free-edge elimination, the true outer cycle, and
Euler then prove connectedness of every actual site link.  No prescribed
face table, Hamiltonian core, or annular structure occurs in the input.
-/

namespace DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle
open DiskCovering.Geometry.UnitDiskVoronoi (ActualEdge VoronoiFace actualLinkSkeleton actualLink_face_card actualLink_faces_free actualLink_pair_faces_card actualLink_skeleton_edge_card actualLink_unique_face_of_two_edges mem_voronoiEdges_iff mem_voronoiFaces_iff pair_faces_eq_two_of_no_boundary pair_faces_le_one_of_boundary pair_mem_voronoiEdges_iff sym2SiteSet_injective triple_voronoi_tie_mem_faces voronoiDualGraph voronoiDualGraph_reachable voronoiEdges voronoiFaces voronoiPairFaces voronoi_dual_euler)
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle (boundaryEdge boundaryEdges boundaryEdges_card pair_mem_boundaryEdges_iff)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle (neighbor_labels_ne next seven_le_count switch switch_cells)
open DiskCovering.Geometry.Basic (sqNorm unitDisk_iff)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical

noncomputable section

variable {m : ℕ} {centers : Fin m → Point} {R : ℝ}

theorem centers_mem_unit (_C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) : ∀ i, inUnitDisk (centers i) := by
  intro i
  apply (unitDisk_iff _).mpr
  nlinarith [hnorm.radial_wall i, sq_nonneg R]

theorem siteCount_pos (C : BoundaryCycle centers) : 0 < m := by
  have hle : C.count ≤ m := by
    simpa using Fintype.card_le_of_injective C.owner C.owner_injective
  have hp := C.count_pos
  omega

theorem boundary_step_adjacent (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2) (i : Fin C.count) :
    (actualLinkSkeleton centers).Adj (C.owner i) (C.owner (C.next i)) := by
  have hn := C.seven_le_count hnorm hR
  refine ⟨C.neighbor_labels_ne (by omega) i, C.switch i, ?_, ?_⟩
  · exact (C.switch_cells i).1
  · exact (C.switch_cells i).2

theorem boundaryEdges_subset_voronoiEdges (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2) :
    (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) ⊆ voronoiEdges centers := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (pair_mem_voronoiEdges_iff centers _ _).mpr ((boundary_step_adjacent C) hnorm hR i)

/-- A boundary switch has a real interior triple and at most one such
triple on its common-cell segment, hence exactly one actual face. -/
theorem boundary_pair_faces_eq_one (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card = 1 := by
  classical
  obtain ⟨q,k,_,hki,hkj,hqi,hqj,hqk⟩ :=
    boundary_switch_has_inner_triple hnorm hR hij hp hi hj
  obtain ⟨f,hf,_⟩ := triple_voronoi_tie_mem_faces centers hnorm.no_three_collinear
    hij hkj.symm hki.symm hqi hqj hqk
  have hmem : f.val ∈ voronoiPairFaces centers i j := by
    exact Finset.mem_filter.mpr ⟨f.prop, by rw [hf]; simp⟩
  have hpos := Finset.card_pos.mpr ⟨f.val,hmem⟩
  have hle := pair_faces_le_one_of_boundary centers hnorm.distinct ((centers_mem_unit C) hnorm)
    hnorm.no_three_collinear hnorm.no_four_cocircular hnorm.no_boundary_circumcenter hij hp hi hj
  omega

/-- Every edge of the actual skeleton belongs to a real three-center face.
Boundary edges have one incident face and all other edges have two. -/
theorem actualLink_edge_has_face
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (i j : Fin m) (hadj : (actualLinkSkeleton centers).Adj i j) :
    ∃ f : VoronoiFace centers,
      i ∈ f.linkTriangle.vertices ∧ j ∈ f.linkTriangle.vertices := by
  classical
  change voronoiDualGraph centers i j at hadj
  have hij : i ≠ j := hadj.1
  have hcard : (voronoiPairFaces centers i j).card = 1 ∨
      (voronoiPairFaces centers i j).card = 2 := by
    by_cases hboundary : ({i,j} : Finset (Fin m)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)
    · obtain ⟨p, hp, hi, hj⟩ :=
        ((DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.pair_mem_boundaryEdges_iff C) hnorm hR hij).mp hboundary
      exact Or.inl ((boundary_pair_faces_eq_one C) hnorm hR
        hij hp hi hj)
    · have hnot : ∀ p, sqNorm p = 1 →
          ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p) := by
        intro p hp hpairs
        exact hboundary (((DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.pair_mem_boundaryEdges_iff C) hnorm hR hij).mpr
          ⟨p, hp, hpairs.1, hpairs.2⟩)
      exact Or.inr (pair_faces_eq_two_of_no_boundary centers hnorm.distinct
        ((centers_mem_unit C) hnorm) hnorm.no_three_collinear hnorm.no_four_cocircular hnorm.no_boundary_circumcenter hij hadj.2 hnot)
  have hne : (voronoiPairFaces centers i j).Nonempty := Finset.card_pos.mp (by
    rcases hcard with h | h <;> omega)
  obtain ⟨s, hs⟩ := hne
  have hs' : s ∈ voronoiFaces centers ∧ i ∈ s ∧ j ∈ s := by
    simpa [voronoiPairFaces, DiskCovering.Geometry.UnitDiskVoronoi.voronoiPairFaces] using hs
  let f : VoronoiFace centers := ⟨s, hs'.1⟩
  refine ⟨f, ?_, ?_⟩ <;> rw [f.linkTriangle_vertices]
  · exact hs'.2.1
  · exact hs'.2.2

/-- The generic incidence count is one precisely on the real owner boundary
and two on every other actual Voronoi edge. -/
theorem actualLink_pair_incidence
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (i j : Fin m) (hadj : (actualLinkSkeleton centers).Adj i j) :
    (Finset.univ.filter (fun f : VoronoiFace centers => s(i,j) ∈ f.linkTriangle.edges)).card =
      if ({i,j} : Finset (Fin m)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) then 1 else 2 := by
  classical
  change voronoiDualGraph centers i j at hadj
  have hij : i ≠ j := hadj.1
  rw [actualLink_pair_faces_card centers i j hij]
  by_cases hboundary : ({i,j} : Finset (Fin m)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)
  · obtain ⟨p, hp, hi, hj⟩ :=
      ((DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.pair_mem_boundaryEdges_iff C) hnorm hR hij).mp hboundary
    simp only [hboundary, ite_true]
    exact (boundary_pair_faces_eq_one C) hnorm hR hij hp hi hj
  · have hnot : ∀ p, sqNorm p = 1 →
        ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p) := by
      intro p hp hpairs
      exact hboundary (((DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.pair_mem_boundaryEdges_iff C) hnorm hR hij).mpr
        ⟨p, hp, hpairs.1, hpairs.2⟩)
    simp only [hboundary, ite_false]
    exact pair_faces_eq_two_of_no_boundary centers hnorm.distinct
      ((centers_mem_unit C) hnorm) hnorm.no_three_collinear hnorm.no_four_cocircular hnorm.no_boundary_circumcenter hij hadj.2 hnot

/-- Euler and complete real incidence give the exact number of faces. -/
theorem actual_face_euler (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2) :
    (voronoiFaces centers).card + C.count + 2 = 2 * m := by
  classical
  have : NeZero m := ⟨Nat.ne_of_gt (siteCount_pos C)⟩
  have hedge : ∀ e ∈ voronoiEdges centers, e.card = 2 :=
    fun e he => ((mem_voronoiEdges_iff centers e).mp he).1
  have hface : ∀ f ∈ voronoiFaces centers, f.card = 3 :=
    fun f hf => ((mem_voronoiFaces_iff centers f).mp hf).1
  have hpair : ∀ f ∈ voronoiFaces centers, ∀ e, e ⊆ f → e.card = 2 →
      e ∈ voronoiEdges centers := by
    intro f hf e hef hecard
    obtain ⟨_,p,hp⟩ := (mem_voronoiFaces_iff centers f).mp hf
    exact (mem_voronoiEdges_iff centers e).mpr ⟨hecard,p,fun i hi => hp i (hef hi)⟩
  have hinc : ∀ e ∈ voronoiEdges centers,
      ((voronoiFaces centers).filter (fun f => e ⊆ f)).card =
        if e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) then 1 else 2 := by
    intro e he
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (hedge e he)
    have hpairFilter : (voronoiFaces centers).filter
        (fun f => ({i,j} : Finset (Fin m)) ⊆ f) = voronoiPairFaces centers i j := by
      ext f
      simp [voronoiPairFaces,Finset.insert_subset_iff]
    rw [hpairFilter, ←actualLink_pair_faces_card centers i j hij]
    exact (actualLink_pair_incidence C) hnorm hR i j
      ((pair_mem_voronoiEdges_iff centers i j).mp he)
  have hcount := DiskCovering.Geometry.FiniteComplex.FiniteFaceCount.face_count_from_euler m (voronoiEdges centers)
    (voronoiFaces centers) (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) hedge hface hpair
    ((boundaryEdges_subset_voronoiEdges C) hnorm hR) hinc
    (voronoi_dual_euler centers ((centers_mem_unit C) hnorm) hnorm.no_four_cocircular)
  have hB : 3 ≤ C.count := le_trans (by decide) (C.seven_le_count hnorm hR)
  simpa only [(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_card C) hB] using hcount

/-- At a real boundary owner, the only boundary edges are its two adjacent
edges in the original cyclic owner order. -/
theorem actualLink_boundary_edges_at_owner
    (C : BoundaryCycle centers)
    (i : Fin C.count) (e : Sym2 (Fin m)) :
    (e.toFinset ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) ∧ C.owner i ∈ e) ↔
      e = s(C.owner i,
        C.owner (C.next i)) ∨
      e = s(C.owner
        ((finRotate C.count).symm i), C.owner i) := by
  classical
  let n := C.count
  let owner := C.owner
  let prev := (finRotate n).symm i
  have hnext (j : Fin n) : C.next j = finRotate n j := by
    apply Fin.ext
    simpa [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, n] using
      (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j).symm
  have hprev : C.next prev = i := by
    rw [hnext]
    exact (finRotate n).apply_symm_apply i
  constructor
  · rintro ⟨hedge, hmem⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hedge
    have hej : e = s(owner j, owner (C.next j)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, owner] using hj.symm
    subst e
    rcases (Sym2.mem_iff.mp hmem) with h | h
    · have hji : j = i := C.owner_injective h.symm
      subst j
      exact Or.inl rfl
    · have hni : C.next j = i := C.owner_injective h.symm
      have hjprev : j = prev := by
        calc
          j = (finRotate n).symm (finRotate n j) := ((finRotate n).symm_apply_apply j).symm
          _ = prev := by rw [← hnext j, hni]
      subst j
      exact Or.inr (by rw [hprev])
  · rintro (h | h)
    · subst e
      constructor
      · apply Finset.mem_image.mpr
        exact ⟨i, Finset.mem_univ _, by simp [Sym2.toFinset_mk_eq, DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]⟩
      · simp
    · subst e
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨prev, Finset.mem_univ _, ?_⟩
        rw [Sym2.toFinset_mk_eq]
        change ({owner prev, owner (C.next prev)} : Finset (Fin m)) =
          {owner prev, owner i}
        rw [hprev]
      · simp

/-- The two actual faces on the boundary edges adjacent to one boundary
owner are connected through faces at that same owner. -/
theorem actualLink_boundary_faces_reachable
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (i : Fin C.count) (f g : VoronoiFace centers)
    (hf : s(C.owner
      ((finRotate C.count).symm i),
      C.owner i) ∈ f.linkTriangle.edges)
    (hg : s(C.owner i,
      C.owner (C.next i)) ∈ g.linkTriangle.edges) :
    (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)).Reachable f g := by
  classical
  let n := C.count
  let owner := C.owner
  let prev := (finRotate n).symm i
  let e₀ : Sym2 (Fin m) := s(owner prev, owner i)
  let e₁ : Sym2 (Fin m) := s(owner i, owner (C.next i))
  let near : Sym2 (Fin m) → Prop := fun e => owner i ∈ e
  let inc : VoronoiFace centers → Sym2 (Fin m) → Prop :=
    fun h e => e ∈ h.linkTriangle.edges
  have hcount (e : Sym2 (Fin m)) (he : ∃ h, inc h e) :
      (Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card =
        if e.toFinset ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) then 1 else 2 := by
    obtain ⟨x,y⟩ := e
    obtain ⟨h, hh⟩ := he
    have hed : s(x,y) ∈ (actualLinkSkeleton centers).edgeSet :=
      (h.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
        (h.linkTriangle_valid hnorm.no_three_collinear) s(x,y) hh
    have hadj : (actualLinkSkeleton centers).Adj x y := by
      simpa only [SimpleGraph.mem_edgeSet] using hed
    simpa [inc, Sym2.toFinset_mk_eq] using
      (actualLink_pair_incidence C) hnorm hR x y hadj
  have hboundaryCount (e : Sym2 (Fin m)) (he : e.toFinset ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)) :
      (Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card = 1 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have hej : e = s(owner j, owner (C.next j)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, owner] using hj.symm
    subst e
    have hadj : (actualLinkSkeleton centers).Adj (owner j)
        (owner (C.next j)) := (boundary_step_adjacent C) hnorm hR j
    have hpair : ({owner j, owner (C.next j)} : Finset (Fin m)) ∈
        (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) := by
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_univ _, rfl⟩
    simpa [inc, hpair] using
      (actualLink_pair_incidence C) hnorm hR _ _ hadj
  have hboundary (e : Sym2 (Fin m)) (he : near e) :
      ((Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card = 1 ↔
        e = e₀ ∨ e = e₁) := by
    constructor
    · intro hcard
      have hfound : ∃ h, inc h e := by
        have hpos : 0 < (Finset.univ.filter (fun h : VoronoiFace centers => inc h e)).card := by omega
        obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
        exact ⟨h, (Finset.mem_filter.mp hh).2⟩
      have hbound : e.toFinset ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) := by
        by_contra hb
        have h := hcount e hfound
        simp only [hb, ite_false] at h
        omega
      have h := ((actualLink_boundary_edges_at_owner C) i e).mp ⟨hbound, he⟩
      rcases h with h | h
      · exact Or.inr (by simpa [e₀, e₁, prev, n, owner] using h)
      · exact Or.inl (by simpa [e₀, e₁, prev, n, owner] using h)
    · intro heq
      have howner : e = e₁ ∨ e = e₀ := by tauto
      have hbound := ((actualLink_boundary_edges_at_owner C) i e).mpr (by
        simpa [e₀, e₁, prev, n, owner] using howner)
      exact hboundaryCount e hbound.1
  have hlocal := DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence.two_boundary_faces_reachable near inc e₀ e₁ f g
    (by simp [near,e₀]) (by simp [near,e₁]) hf hg
    (fun h => h.local_edge_card (owner i))
    (by
      intro e he hfound
      have hh := hcount e hfound
      by_cases hb : e.toFinset ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)
      · exact Or.inl (by simpa [hb] using hh)
      · exact Or.inr (by simpa [hb] using hh))
    hboundary
    (actualLink_unique_face_of_two_edges hnorm.no_three_collinear)
  have hle : DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph near inc ≤
      DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph inc := by
    intro a b hab
    obtain ⟨hne,e,_,ha,hb⟩ := hab
    exact ⟨hne,e,ha,hb⟩
  exact hlocal.mono hle

/-- Every original owner-cycle edge has exactly one actual face. -/
theorem actualLink_boundary_face_unique
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (i : Fin C.count) :
    ∃! f : VoronoiFace centers,
      s(C.owner i,
        C.owner (C.next i)) ∈ f.linkTriangle.edges := by
  classical
  let a := C.owner i
  let b := C.owner (C.next i)
  have hadj : (actualLinkSkeleton centers).Adj a b := (boundary_step_adjacent C) hnorm hR i
  have hbound : ({a,b} : Finset (Fin m)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) := by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, rfl⟩
  have hcount := (actualLink_pair_incidence C) hnorm hR a b hadj
  simp only [hbound, ite_true] at hcount
  simpa using Finset.card_eq_one_iff_existsUnique.mp hcount

noncomputable def actualLink_boundaryFace
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (i : Fin C.count) : VoronoiFace centers :=
  Classical.choose ((actualLink_boundary_face_unique C) hnorm hR i)

theorem actualLink_boundaryFace_incident
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (i : Fin C.count) :
    s(C.owner i,
      C.owner (C.next i)) ∈
        ((actualLink_boundaryFace C) hnorm hR i).linkTriangle.edges :=
  (Classical.choose_spec ((actualLink_boundary_face_unique C) hnorm hR i)).1

/-- All real faces are connected by shared real edges.  First the boundary
faces connect through each boundary owner, then free-edge elimination rules
out any remaining face component without a boundary edge. -/
theorem actualLink_faces_connected
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2) :
    (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)).Connected := by
  classical
  let n := C.count
  let owner := C.owner
  let face := (actualLink_boundaryFace C) hnorm hR
  let H := DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
    (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)
  let zero : Fin n := ⟨0, by have h := C.seven_le_count hnorm hR; omega⟩
  have hnext (i : Fin n) : C.next i = finRotate n i := by
    apply Fin.ext
    simpa [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, n] using
      (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have hstep (i : Fin n) : H.Reachable (face i) (face (finRotate n i)) := by
    let j := finRotate n i
    have hprev : (finRotate n).symm j = i := (finRotate n).symm_apply_apply i
    have hfirst := (actualLink_boundaryFace_incident C) hnorm hR i
    have hsecond := (actualLink_boundaryFace_incident C) hnorm hR j
    apply (actualLink_boundary_faces_reachable C) hnorm hR j (face i) (face j)
    · change s(owner ((finRotate n).symm j), owner j) ∈ (face i).linkTriangle.edges
      rw [hprev]
      change s(owner i, owner (finRotate n i)) ∈ (face i).linkTriangle.edges
      rw [← hnext i]
      exact hfirst
    · exact hsecond
  have hseq : ∀ k : ℕ, H.Reachable (face zero) (face ((finRotate n)^[k] zero)) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using
          ih.trans (hstep ((finRotate n)^[k] zero))
  have hreach (i : Fin n) : H.Reachable (face zero) (face i) := by
    have hi : (finRotate n)^[i.val] zero = i := by
      apply Fin.ext
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
      simp [zero, Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq i.val
  apply DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph_connected_of_free_edges
    (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges) (face zero)
  · exact actualLink_faces_free hnorm.distinct hnorm.no_three_collinear hnorm.no_four_cocircular hnorm.no_boundary_circumcenter
  · intro e f hcount hfe
    have hed : e ∈ (actualLinkSkeleton centers).edgeSet :=
      (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
        (f.linkTriangle_valid hnorm.no_three_collinear) e hfe
    obtain ⟨x,y⟩ := e
    have hadj : (actualLinkSkeleton centers).Adj x y := by
      simpa only [SimpleGraph.mem_edgeSet] using hed
    have hformula := (actualLink_pair_incidence C) hnorm hR x y hadj
    have hbound : ({x,y} : Finset (Fin m)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) := by
      by_contra hb
      have hcount' : (Finset.univ.filter (fun g : VoronoiFace centers =>
          s(x,y) ∈ g.linkTriangle.edges)).card = 1 := hcount
      have htwo : (Finset.univ.filter (fun g : VoronoiFace centers =>
          s(x,y) ∈ g.linkTriangle.edges)).card = 2 := by
        simpa only [hb, ite_false] using hformula
      have hfalse : (1 : ℕ) = 2 := hcount'.symm.trans htwo
      omega
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbound
    have heq : s(x,y) = s(owner i, owner (C.next i)) := by
      apply sym2SiteSet_injective
      simpa [Sym2.toFinset_mk_eq, owner, DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge] using hi.symm
    have hfe' : s(owner i, owner (C.next i)) ∈ f.linkTriangle.edges := by
      simpa [← heq] using hfe
    have huniq := (Classical.choose_spec
      ((actualLink_boundary_face_unique C) hnorm hR i)).2
    have hsame : f = face i := huniq f hfe'
    rw [hsame]
    exact hreach i

/-- Every actual site belongs to a real face once there are at least two
sites.  Connectivity supplies an actual neighboring site, and the
previous theorem supplies their common actual face. -/
theorem actualLink_vertex_has_face
    (C : BoundaryCycle centers) (hm : 2 ≤ m)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (i : Fin m) : ∃ f : VoronoiFace centers, i ∈ f.linkTriangle.vertices := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega⟩
  have hconnected : (actualLinkSkeleton centers).Preconnected := by
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact voronoiDualGraph_reachable centers ((centers_mem_unit C) hnorm) a b
  obtain ⟨j, hij⟩ := hconnected.exists_adj_of_nontrivial i
  obtain ⟨f, hi, _⟩ := (actualLink_edge_has_face C) hnorm hR i j hij
  exact ⟨f, hi⟩

/-- Once the genuine actual face adjacency graph is connected, the generic
split argument gives the link connectivity of every actual site. -/
theorem actualLink_connected_of_faceGraph
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (hfaces : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : VoronoiFace centers => fun e => e ∈ f.linkTriangle.edges)).Connected)
    (v : Fin m) :
    ∀ a b, (actualLinkSkeleton centers).Adj v a → (actualLinkSkeleton centers).Adj v b →
      (triangleLinkGraph (fun f : VoronoiFace centers => f.linkTriangle) v).Reachable a b := by
  classical
  have hB : C.count ≤ m := by
    simpa using Fintype.card_le_of_injective C.owner
      C.owner_injective
  have hm : 2 ≤ m := by
    have h := C.seven_le_count hnorm hR
    omega
  apply actual_neighbor_link_connected (fun f : VoronoiFace centers => f.linkTriangle)
    (actualLinkSkeleton centers) v
  · exact fun f => f.linkTriangle_valid hnorm.no_three_collinear
  · exact fun x => (actualLink_vertex_has_face C) hm hnorm hR x
  · exact fun x y h => (actualLink_edge_has_face C) hnorm hR x y h
  · exact actualLink_faces_free hnorm.distinct hnorm.no_three_collinear hnorm.no_four_cocircular hnorm.no_boundary_circumcenter
  · exact hfaces
  · have : NeZero m := ⟨Nat.ne_of_gt (siteCount_pos C)⟩
    have he := voronoi_dual_euler centers ((centers_mem_unit C) hnorm)
      hnorm.no_four_cocircular
    have hcount : Fintype.card (Fin m) + Fintype.card (VoronoiFace centers) =
        Nat.card (actualLinkSkeleton centers).edgeSet + 1 := by
      change (m : ℤ) - ((voronoiEdges centers).card : ℤ) +
        ((voronoiFaces centers).card : ℤ) = 1 at he
      rw [actualLink_skeleton_edge_card, actualLink_face_card]
      simp only [Fintype.card_fin]
      omega
    simpa [ActualEdge, Nat.card_eq_fintype_card, Nat.add_comm] using hcount

/-- Each actual site's Voronoi-neighbor link is connected. -/
theorem actualLink_connected
    (C : BoundaryCycle centers)
    (hnorm : NormalizedCover centers R) (hR : R < 1 / 2)
    (v : Fin m) :
    ∀ a b, (actualLinkSkeleton centers).Adj v a → (actualLinkSkeleton centers).Adj v b →
      (triangleLinkGraph (fun f : VoronoiFace centers => f.linkTriangle) v).Reachable a b :=
  (actualLink_connected_of_faceGraph C) hnorm hR
    ((actualLink_faces_connected C) hnorm hR) v

end
end DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle
