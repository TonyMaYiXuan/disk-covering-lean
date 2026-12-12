module

public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import DiskCovering.N16.Lower.Classification.Edge
public import DiskCovering.N16.Lower.Classification.Angles
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-! The shared unit-disk dual graph specialized to the N16 boundary-owner
walk. Numeric walk bounds remain in this case. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular blend dot length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.N16.Root

noncomputable abbrev VoronoiAdjacent {m : ℕ} (centers : Fin m → Point) (i j : Fin m) : Prop :=
  Geometry.UnitDiskVoronoi.VoronoiAdjacent (m := m) (centers := centers) (i := i) (j := j)

noncomputable abbrev voronoiDualGraph {m : ℕ} (centers : Fin m → Point) (i j : Fin m) : Prop :=
  Geometry.UnitDiskVoronoi.voronoiDualGraph (m := m) (centers := centers) (i := i) (j := j)

def cyclicSuccessor {B : ℕ} (hB : 0 < B) (i : Fin B) : Fin B :=
  ⟨(i.val+1)%B, Nat.mod_lt _ hB⟩

theorem voronoiDualGraph_symmetric {m : ℕ} (centers : Fin m → Point) :
    ∀ {i j}, voronoiDualGraph centers i j → voronoiDualGraph centers j i := by
  intro i j
  exact Geometry.UnitDiskVoronoi.voronoiDualGraph_symmetric centers

theorem voronoiDualGraph_irrefl {m : ℕ} (centers : Fin m → Point) :
    ∀ i, ¬voronoiDualGraph centers i i :=
  Geometry.UnitDiskVoronoi.voronoiDualGraph_irrefl centers

/-- Each pair of sites in an extracted trivalent face is an edge of the
actual Voronoi adjacency relation, witnessed by that face's common point. -/
theorem VoronoiFace.edge_is_voronoi_adjacent
    {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) (a b : Fin 3) (hab : a ≠ b) :
    voronoiDualGraph centers (f.labels a) (f.labels b) := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.edge_is_voronoi_adjacent
     (m := m) (centers := centers) (hnoThree := hnoThree) (f := f) (a := a) (b := b)
     (hab := hab)

/-- Each actual owner change on the boundary cycle is an edge of the same
Voronoi adjacency relation, including the identified 0/1 seam. -/
theorem CyclicBoundaryOwnerWalk.owner_entry_is_voronoi_edge
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (j : Fin (model.cuts.length-1)) (hj : j ∈ model.ownerEntryGaps) :
    VoronoiAdjacent centers
      (model.gapOwner (model.previousGap j)) (model.gapOwner j) := by
  have hne : model.gapOwner (model.previousGap j) ≠ model.gapOwner j :=
    (Finset.mem_filter.mp hj).2
  have hlen : 12 ≤ model.cuts.length := model.cuts_lower
  have hjcut : j.val < model.cuts.length := by
    have hjlt := j.isLt
    omega
  let p := boundaryPoint (model.cuts.get ⟨j.val,hjcut⟩)
  have hnewCell : VoronoiCell centers (model.gapOwner j) p := by
    have hnew := model.gap_endpoints j (by omega)
    change VoronoiCell centers (model.gapOwner j)
      (boundaryPoint (model.cuts.get ⟨j.val,by omega⟩))
    exact hnew.1
  have holdCell : VoronoiCell centers (model.gapOwner (model.previousGap j)) p := by
    change VoronoiCell centers (model.gapOwner (model.previousGap j))
      (boundaryPoint (model.cuts.get ⟨j.val,hjcut⟩))
    by_cases hjzero : j.val=0
    · have hlast := model.gap_endpoints
        (⟨model.cuts.length-2,by omega⟩ : Fin (model.cuts.length-1)) (by omega)
      have hlastIdx : (⟨model.cuts.length-2+1,by omega⟩ : Fin model.cuts.length) =
          ⟨model.cuts.length-1,by omega⟩ := by
        have hval : model.cuts.length-2+1=model.cuts.length-1 := by omega
        exact Fin.ext hval
      have hlastAtOne : VoronoiCell centers
          (model.gapOwner ⟨model.cuts.length-2,by omega⟩) (boundaryPoint 1) := by
        rw [hlastIdx,model.last_cut_one] at hlast
        exact hlast.2
      have hperiod : boundaryPoint 1=boundaryPoint 0 := by
        simpa using boundaryPoint_period_one 0
      have hcutzero : model.cuts.get ⟨j.val,hjcut⟩=0 := by
        have hidx : (⟨j.val,hjcut⟩ : Fin model.cuts.length) =
            ⟨0,by omega⟩ := Fin.ext hjzero
        rw [hidx,model.first_cut_zero]
      have hprev : model.previousGap j =
          (⟨model.cuts.length-2,by omega⟩ : Fin (model.cuts.length-1)) := by
        apply Fin.ext
        simp [CyclicBoundaryOwnerWalk.previousGap,hjzero]
      rw [hcutzero,hprev,←hperiod]
      exact hlastAtOne
    · have hprev : model.previousGap j =
          (⟨j.val-1,by have hjlt := j.isLt; omega⟩ :
            Fin (model.cuts.length-1)) := by
        apply Fin.ext
        simp [CyclicBoundaryOwnerWalk.previousGap,hjzero]
      have hrightIdx :
          (⟨(model.previousGap j).val+1,by omega⟩ : Fin model.cuts.length) =
            ⟨j.val,hjcut⟩ := by
        apply Fin.ext
        have hprevVal : (model.previousGap j).val=j.val-1 := by
          simp [CyclicBoundaryOwnerWalk.previousGap,hjzero]
        change (model.previousGap j).val+1=j.val
        rw [hprevVal]
        omega
      have hold := (model.gap_endpoints (model.previousGap j) (by omega)).2
      rw [hrightIdx] at hold
      exact hold
  exact ⟨hne,p,holdCell,hnewCell⟩

/-- Under the general-position boundary condition, every owner-entry edge has
a nontrivial shared-cell segment entering the disk. This includes the 0/1
seam of the cyclic boundary walk. -/
theorem CyclicBoundaryOwnerWalk.owner_entry_has_interior_shared_segment
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (j : Fin (model.cuts.length-1)) (hj : j ∈ model.ownerEntryGaps) :
    ∃ q, sqNorm q<1 ∧
      VoronoiCell centers (model.gapOwner (model.previousGap j)) q ∧
      VoronoiCell centers (model.gapOwner j) q ∧
      (∃ qMinus qPlus a,
        qMinus≠q ∧ qPlus≠q ∧ qMinus≠qPlus ∧
        dot (pairNormal
          (centers (model.gapOwner (model.previousGap j)))
          (centers (model.gapOwner j))) qMinus <
          dot (pairNormal
            (centers (model.gapOwner (model.previousGap j)))
            (centers (model.gapOwner j))) q ∧
        dot (pairNormal
          (centers (model.gapOwner (model.previousGap j)))
          (centers (model.gapOwner j))) q <
          dot (pairNormal
            (centers (model.gapOwner (model.previousGap j)))
            (centers (model.gapOwner j))) qPlus ∧
        VoronoiCell centers (model.gapOwner (model.previousGap j)) qMinus ∧
        VoronoiCell centers (model.gapOwner j) qMinus ∧
        VoronoiCell centers (model.gapOwner (model.previousGap j)) qPlus ∧
        VoronoiCell centers (model.gapOwner j) qPlus ∧
        0<a ∧ a<1 ∧ q=blend a qMinus qPlus) ∧
      (∃ pmin pmax,
        VoronoiCell centers (model.gapOwner (model.previousGap j)) pmin ∧
        VoronoiCell centers (model.gapOwner j) pmin ∧
        VoronoiCell centers (model.gapOwner (model.previousGap j)) pmax ∧
        VoronoiCell centers (model.gapOwner j) pmax ∧
        (boundaryPoint (model.cuts.get ⟨j.val,by
          have hlen := model.cuts_lower
          omega⟩)=pmin ∨
         boundaryPoint (model.cuts.get ⟨j.val,by
          have hlen := model.cuts_lower
          omega⟩)=pmax)) := by
  have hlen : 12≤model.cuts.length := model.cuts_lower
  have hjcut : j.val<model.cuts.length := by
    have hjlt := j.isLt
    omega
  let old := model.gapOwner (model.previousGap j)
  let new := model.gapOwner j
  let p := boundaryPoint (model.cuts.get ⟨j.val,hjcut⟩)
  have hchange : old≠new := (Finset.mem_filter.mp hj).2
  have htie : p∈boundaryTiePoints centers := by
    simpa [p] using model.ownerEntry_is_boundary_tie hnoBoundary j hj
  have hpunit : sqNorm p=1 := boundaryTiePoints_unit htie
  have hnewCell : VoronoiCell centers new p := by
    have hnew := model.gap_endpoints j (by omega)
    change VoronoiCell centers new
      (boundaryPoint (model.cuts.get ⟨j.val,by omega⟩))
    exact hnew.1
  have holdCell : VoronoiCell centers old p := by
    change VoronoiCell centers (model.gapOwner (model.previousGap j))
      (boundaryPoint (model.cuts.get ⟨j.val,hjcut⟩))
    by_cases hjzero : j.val=0
    · have hlast := model.gap_endpoints
        (⟨model.cuts.length-2,by omega⟩ : Fin (model.cuts.length-1)) (by omega)
      have hlastIdx :
          (⟨model.cuts.length-2+1,by omega⟩ : Fin model.cuts.length) =
            ⟨model.cuts.length-1,by omega⟩ := by
        have hval : model.cuts.length-2+1=model.cuts.length-1 := by omega
        exact Fin.ext hval
      have hlastAtOne : VoronoiCell centers
          (model.gapOwner ⟨model.cuts.length-2,by omega⟩)
          (boundaryPoint 1) := by
        rw [hlastIdx,model.last_cut_one] at hlast
        exact hlast.2
      have hperiod : boundaryPoint 1=boundaryPoint 0 := by
        simpa using boundaryPoint_period_one 0
      have hcutzero : model.cuts.get ⟨j.val,hjcut⟩=0 := by
        have hidx : (⟨j.val,hjcut⟩ : Fin model.cuts.length) = ⟨0,by omega⟩ :=
          Fin.ext hjzero
        rw [hidx,model.first_cut_zero]
      have hprev : model.previousGap j =
          (⟨model.cuts.length-2,by omega⟩ : Fin (model.cuts.length-1)) := by
        apply Fin.ext
        simp [CyclicBoundaryOwnerWalk.previousGap,hjzero]
      rw [hcutzero,hprev,←hperiod]
      exact hlastAtOne
    · have hprev : model.previousGap j =
          (⟨j.val-1,by have hjlt := j.isLt; omega⟩ : Fin (model.cuts.length-1)) := by
        apply Fin.ext
        simp [CyclicBoundaryOwnerWalk.previousGap,hjzero]
      have hrightIdx :
          (⟨(model.previousGap j).val+1,by omega⟩ : Fin model.cuts.length) =
            ⟨j.val,hjcut⟩ := by
        apply Fin.ext
        have hprevVal : (model.previousGap j).val=j.val-1 := by
          simp [CyclicBoundaryOwnerWalk.previousGap,hjzero]
        change (model.previousGap j).val+1=j.val
        rw [hprevVal]
        omega
      have hold := (model.gap_endpoints (model.previousGap j) (by omega)).2
      rw [hrightIdx] at hold
      exact hold
  have howners : ∀ k, VoronoiCell centers k p → k=old ∨ k=new := by
    intro k hk
    by_cases hko : k=old
    · exact Or.inl hko
    by_cases hkn : k=new
    · exact Or.inr hkn
    have hone : old≠k := fun h => hko h.symm
    have htwo : new≠k := fun h => hkn h.symm
    exact False.elim (no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
      centers hnoBoundary hpunit hchange htwo hone holdCell hnewCell hk)
  obtain ⟨q,hqInside,hqi,hqj,hqSegment⟩ :=
    boundary_pair_tie_lies_on_nontrivial_shared_edge centers
      model.centers_injective model.centers_in_disk hchange hpunit holdCell
      hnewCell howners
  refine ⟨q,hqInside,hqi,hqj,?_,?_⟩
  · simpa [old,new] using hqSegment
  · obtain ⟨pmin,pmax,hminOld,hminNew,hmaxOld,hmaxNew,hendpoint⟩ :=
      boundary_pair_tie_is_shared_segment_endpoint centers
        model.centers_injective model.centers_in_disk hchange hpunit holdCell
        hnewCell howners
    refine ⟨pmin,pmax,hminOld,hminNew,hmaxOld,hmaxNew,?_⟩
    simpa [p] using hendpoint

/-- Every geometric tie on the outer circle occurs at an owner-entry cut of
the cyclic boundary walk, including the identified 0/1 seam. -/
theorem CyclicBoundaryOwnerWalk.boundary_tie_is_owner_entry
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} (hp : p∈boundaryTiePoints centers) :
    ∃ j, j∈model.ownerEntryGaps ∧
      boundaryPoint (model.cuts.get ⟨j.val,by
        have hlen := model.cuts_lower
        omega⟩)=p := by
  obtain ⟨u,hu,hpoint⟩ := exists_boundary_turn_param
    (boundaryTiePoints_unit hp)
  have htieAtU : boundaryPoint u∈boundaryTiePoints centers := by
    rw [hpoint]
    exact hp
  have hturn : u∈boundaryTieTurns centers := ⟨hu,htieAtU⟩
  have hcutmem : u∈model.cuts :=
    (model.cuts_exact u).2 (Or.inr (Or.inr hturn))
  have hlen : 12≤model.cuts.length := model.cuts_lower
  let first : Fin (model.cuts.length-1) := ⟨0,by omega⟩
  have seam_entry (hzero : boundaryPoint 0∈boundaryTiePoints centers) :
      first∈model.ownerEntryGaps := by
    have hwrap : model.gapOwner first ≠
        model.gapOwner ⟨model.cuts.length-2,by omega⟩ := by
      simpa [first] using model.wrap_tie_is_owner_change hnoBoundary hzero
    have hprev : model.previousGap first =
        (⟨model.cuts.length-2,by omega⟩ : Fin (model.cuts.length-1)) := by
      apply Fin.ext
      simp [CyclicBoundaryOwnerWalk.previousGap,first]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hprev]
    exact hwrap.symm
  by_cases hu0 : u=0
  · have hzero : boundaryPoint 0∈boundaryTiePoints centers := by
      simpa [hu0] using htieAtU
    refine ⟨first,seam_entry hzero,?_⟩
    change boundaryPoint (model.cuts.get ⟨0,by omega⟩)=p
    rw [model.first_cut_zero]
    simpa [hu0] using hpoint
  · by_cases hu1 : u=1
    · have hperiod : boundaryPoint 1=boundaryPoint 0 := by
        simpa using boundaryPoint_period_one 0
      have hpoint1 : boundaryPoint 1=p := by simpa [hu1] using hpoint
      have hone : boundaryPoint 1∈boundaryTiePoints centers := by
        rw [hpoint1]
        exact hp
      have hzero : boundaryPoint 0∈boundaryTiePoints centers := by
        rw [←hperiod]
        exact hone
      refine ⟨first,seam_entry hzero,?_⟩
      change boundaryPoint (model.cuts.get ⟨0,by omega⟩)=p
      rw [model.first_cut_zero]
      calc
        boundaryPoint 0 = boundaryPoint 1 := hperiod.symm
        _ = p := hpoint1
    · have huPos : 0<u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have huLt : u<1 := lt_of_le_of_ne hu.2 hu1
      obtain ⟨idx,hidx⟩ :=
        (List.exists_mem_iff_get (p:=fun x : ℝ => x=u)).mp ⟨u,hcutmem,rfl⟩
      have hidxNotZero : idx.val≠0 := by
        intro hzero
        have hidx0 : idx=(⟨0,by omega⟩ : Fin model.cuts.length) := Fin.ext hzero
        have hget0 : model.cuts.get idx=0 := by
          rw [hidx0,model.first_cut_zero]
        exact hu0 (hidx.symm.trans hget0)
      have hidxNotLast : idx.val≠model.cuts.length-1 := by
        intro hlast
        have hidxLast : idx=(⟨model.cuts.length-1,by omega⟩ :
            Fin model.cuts.length) := Fin.ext hlast
        have hgetLast : model.cuts.get idx=1 := by
          rw [hidxLast,model.last_cut_one]
        exact hu1 (hidx.symm.trans hgetLast)
      let j : Fin (model.cuts.length-1) := ⟨idx.val,by omega⟩
      have hjzero : j.val≠0 := by simpa [j] using hidxNotZero
      have hjEntry : j∈model.ownerEntryGaps :=
        model.ownerEntry_interior_cut_mem hnoBoundary j hjzero
      have hcut : model.cuts.get ⟨j.val,by omega⟩=u := by
        simpa [j] using hidx
      refine ⟨j,hjEntry,?_⟩
      rw [hcut]
      exact hpoint

/-- The normalized boundary-cell sequence gives a simple cycle of actual
Voronoi adjacency edges, with one distinct site label per boundary cell. -/
theorem CyclicBoundaryOwnerWalk.boundaryCycleIndex_step_edge
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    VoronoiAdjacent centers (model.boundaryCycleSiteIndex i)
      (model.boundaryCycleSiteIndex (model.nextEntryIndex i)) := by
  let entry := model.ownerEntrySequence.get i
  have hseq : entry ∈ model.ownerEntrySequence := List.get_mem _ i
  have hmem : entry ∈ model.ownerEntryGaps :=
    (model.ownerEntrySequence_mem entry).mp hseq
  have hedge := model.owner_entry_is_voronoi_edge entry hmem
  have hleft : model.boundaryCycleSiteIndex i =
      model.gapOwner (model.previousGap entry) := by
    simpa [CyclicBoundaryOwnerWalk.boundaryCycleSiteIndex,
      CyclicBoundaryOwnerWalk.entryOwner, entry] using
      (model.ownerEntrySequence_previous_owner i).symm
  have hright : model.boundaryCycleSiteIndex (model.nextEntryIndex i) =
      model.gapOwner entry := by
    dsimp [CyclicBoundaryOwnerWalk.boundaryCycleSiteIndex,
      CyclicBoundaryOwnerWalk.entryOwner, entry]
    rw [model.previousEntryIndex_nextEntryIndex i]
  rw [hleft,hright]
  exact hedge

/-- The actual boundary owner walk is a finite simple cycle in the actual
Voronoi adjacency relation, with between eleven and fifteen distinct sites. -/
theorem CyclicBoundaryOwnerWalk.exists_finite_simple_boundary_dual_cycle
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    ∃ B, ∃ hB : 0 < B, ∃ sites : Fin B → Fin m,
      11 ≤ B ∧ B ≤ 15 ∧ Function.Injective sites ∧
        ∀ i, VoronoiAdjacent centers (sites i) (sites (cyclicSuccessor hB i)) := by
  refine ⟨model.ownerEntrySequence.length, ?_, model.boundaryCycleSiteIndex, ?_⟩
  · have hlow := model.ownerEntrySequence_length_ge_eleven
    omega
  · refine ⟨model.ownerEntrySequence_length_ge_eleven, ?_,
      model.boundaryCycleSiteIndex_injective, ?_⟩
    · calc
        model.ownerEntrySequence.length =
            (positiveBoundaryCells centers model.arcLo model.arcHi).card :=
          model.ownerEntrySequence_length
        _ ≤ (unitBoundaryCells centers).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ 15 := model.boundary_cells_upper
    · intro i
      have hnext : cyclicSuccessor
          (by have h := model.ownerEntrySequence_length_ge_eleven; omega) i =
          model.nextEntryIndex i := by
        apply Fin.ext
        rfl
      rw [hnext]
      exact model.boundaryCycleIndex_step_edge i

theorem voronoiCell_isClosed {m : ℕ} (centers : Fin m → Point) (i : Fin m) :
    IsClosed {p : Point | VoronoiCell centers i p} := by
  exact Geometry.UnitDiskVoronoi.voronoiCell_isClosed
     (m := m) (centers := centers) (i := i)

/-- The actual Voronoi adjacency graph is connected on every nonempty
collection of centers contained in the unit disk.  This follows from the
connected unit disk and the finite closed cover by its Voronoi cells. -/
theorem voronoiDualGraph_reachable {m : ℕ} [NeZero m] (centers : Fin m → Point)
    (hcenters : ∀ i, inUnitDisk (centers i)) :
    ∀ i j, Relation.ReflTransGen (VoronoiAdjacent centers) i j := by
  exact Geometry.UnitDiskVoronoi.voronoiDualGraph_reachable
     (m := m) (centers := centers) (hcenters := hcenters)

/-- No two actual disjoint-endpoint edges of the Voronoi dual cross properly
when drawn as straight segments between their center labels. -/
theorem voronoiDualGraph_crossing_free {m : ℕ} (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j k l : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hijEdge : voronoiDualGraph centers i j)
    (hklEdge : voronoiDualGraph centers k l)
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hcross : blend a (centers i) (centers j) = blend b (centers k) (centers l)) : False := by
  exact Geometry.UnitDiskVoronoi.voronoiDualGraph_crossing_free
     (m := m) (centers := centers) (hnoFour := hnoFour) (i := i) (j := j) (k := k) (l := l)
     (hij := hij) (hik := hik) (hil := hil) (hjk := hjk) (hjl := hjl) (hkl := hkl)
     (hijEdge := hijEdge) (hklEdge := hklEdge) (a := a) (b := b) (ha := ha) (ha1 := ha1)
     (hb := hb) (hb1 := hb1) (hcross := hcross)

/-- No third site center lies on the affine line through two distinct centers
in general position. -/
theorem third_center_not_on_site_line {m : ℕ}
    (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a : ℝ}
    (hpoint : blend a (centers i) (centers j) = centers k) : False := by
  exact Geometry.UnitDiskVoronoi.third_center_not_on_site_line
     (m := m) (centers := centers) (hnoThree := hnoThree) (i := i) (j := j) (k := k)
     (hij := hij) (hjk := hjk) (hik := hik) (a := a) (hpoint := hpoint)

/-- Any intersection of two closed straight segments for actual Voronoi graph
edges forces the edges to share a center label. The proof separates interior
crossings, third-center-on-edge cases, and common endpoints. -/
theorem voronoiDualGraph_segment_intersection_shares_endpoint {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j k l : Fin m}
    (hij : voronoiDualGraph centers i j)
    (hkl : voronoiDualGraph centers k l)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers k) (centers l)) :
    i = k ∨ i = l ∨ j = k ∨ j = l := by
  exact Geometry.UnitDiskVoronoi.voronoiDualGraph_segment_intersection_shares_endpoint
     (m := m) (centers := centers) (hinj := hinj) (hnoThree := hnoThree) (hnoFour := hnoFour)
     (i := i) (j := j) (k := k) (l := l) (hij := hij) (hkl := hkl) (a := a) (b := b)
     (ha0 := ha0) (ha1 := ha1) (hb0 := hb0) (hb1 := hb1) (hcross := hcross)

/-- Two lines through one site and two other noncollinear sites meet only at
the shared site; parameters other than `1` represent points away from it. -/
theorem incident_site_lines_intersect_only_at_common_site {m : ℕ}
    (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers i) (centers k)) : False := by
  exact Geometry.UnitDiskVoronoi.incident_site_lines_intersect_only_at_common_site
     (m := m) (centers := centers) (hnoThree := hnoThree) (i := i) (j := j) (k := k)
     (hij := hij) (hjk := hjk) (hik := hik) (a := a) (b := b) (ha := ha) (hb := hb)
     (hcross := hcross)

/-- Two consecutive straight edges of a noncollinear site cycle intersect
only at their shared center, even when their full closed segments are used. -/
theorem adjacent_site_segments_intersect_at_shared_site {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers j) (centers k)) : a = 0 ∧ b = 1 := by
  exact Geometry.UnitDiskVoronoi.adjacent_site_segments_intersect_at_shared_site
     (m := m) (centers := centers) (hinj := hinj) (hnoThree := hnoThree) (i := i) (j := j)
     (k := k) (hij := hij) (hjk := hjk) (hik := hik) (a := a) (b := b) (ha0 := ha0) (ha1 := ha1)
     (hcross := hcross)

/-- Nonadjacent edges of the boundary owner cycle have disjoint closed
straight segments. The cycle labels are injective, so any segment intersection
would contradict the graph-edge endpoint theorem. -/
theorem CyclicBoundaryOwnerWalk.nonadjacent_boundary_cycle_segments_disjoint
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j : Fin model.ownerEntrySequence.length}
    (hij : i ≠ j)
    (hijNext : i ≠ model.nextEntryIndex j)
    (hnextI_j : model.nextEntryIndex i ≠ j)
    (hnexts : model.nextEntryIndex i ≠ model.nextEntryIndex j)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcross : blend a (centers (model.boundaryCycleSiteIndex i))
        (centers (model.boundaryCycleSiteIndex (model.nextEntryIndex i))) =
      blend b (centers (model.boundaryCycleSiteIndex j))
        (centers (model.boundaryCycleSiteIndex (model.nextEntryIndex j)))) : False := by
  let si := model.boundaryCycleSiteIndex i
  let ni := model.boundaryCycleSiteIndex (model.nextEntryIndex i)
  let sj := model.boundaryCycleSiteIndex j
  let nj := model.boundaryCycleSiteIndex (model.nextEntryIndex j)
  have hiEdge : voronoiDualGraph centers si ni := by
    simpa [voronoiDualGraph, Geometry.UnitDiskVoronoi.voronoiDualGraph,
      VoronoiAdjacent, si, ni] using model.boundaryCycleIndex_step_edge i
  have hjEdge : voronoiDualGraph centers sj nj := by
    simpa [voronoiDualGraph, Geometry.UnitDiskVoronoi.voronoiDualGraph,
      VoronoiAdjacent, sj, nj] using model.boundaryCycleIndex_step_edge j
  have hik : si ≠ sj := by
    intro h
    exact hij (model.boundaryCycleSiteIndex_injective h)
  have hil : si ≠ nj := by
    intro h
    exact hijNext (model.boundaryCycleSiteIndex_injective h)
  have hjk : ni ≠ sj := by
    intro h
    exact hnextI_j (model.boundaryCycleSiteIndex_injective h)
  have hjl : ni ≠ nj := by
    intro h
    exact hnexts (model.boundaryCycleSiteIndex_injective h)
  have hshared := voronoiDualGraph_segment_intersection_shares_endpoint
    centers model.centers_injective hnoThree hnoFour hiEdge hjEdge
    ha0 ha1 hb0 hb1 (by simpa [si,ni,sj,nj] using hcross)
  rcases hshared with h | h | h | h
  · exact hij (model.boundaryCycleSiteIndex_injective h)
  · exact hijNext (model.boundaryCycleSiteIndex_injective h)
  · exact hnextI_j (model.boundaryCycleSiteIndex_injective h)
  · exact hnexts (model.boundaryCycleSiteIndex_injective h)

/-- The two projection-extreme endpoints of every actual dual edge lie on
the outer circle or are witnesses of actual extracted trivalent faces. -/
theorem voronoiDualGraph_edge_extrema_types {m : ℕ}
    (centers : Fin m → Point) (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j : Fin m} (hedge : voronoiDualGraph centers i j) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      (sqNorm pmin = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin) ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (sqNorm pmax = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmax) := by
  exact Geometry.UnitDiskVoronoi.voronoiDualGraph_edge_extrema_types
     (m := m) (centers := centers) (hcenters := hcenters) (hnoThree := hnoThree) (i := i)
     (j := j) (hedge := hedge)

end DiskCovering.N16.Lower.Classification

