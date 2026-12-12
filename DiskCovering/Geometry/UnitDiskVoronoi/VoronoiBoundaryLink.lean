module

public import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

/-!
The full actual link at an outer Voronoi site is a path from its next
boundary owner to its previous boundary owner.  Add one temporary vertex
for the unit-circle part of the real cell frontier.  The finite closed
cover of that connected frontier gives a connected augmented link.
Parity joins the two genuine endpoints before the temporary vertex is
removed.  Thus neither a boundary-link ordering nor its connectedness is
assumed.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
open DiskCovering.Geometry.Basic (length sqNorm)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open Radial.UnitDiskVoronoi.RadialBoundaryCycle Radial.UnitDiskVoronoi.RadialBoundaryVertices
open Radial.UnitDiskVoronoi.RadialFaceExtension Radial.UnitDiskVoronoi.BoundaryFaceIncidence
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients FiniteComplex.FiniteLinkEuler
open scoped Classical
noncomputable section

def BoundaryTie {n : ℕ} (c : Fin n → Point) (v : Fin n) (a : Neighbor c v) : Prop :=
  ∃ p : Point, sqNorm p = 1 ∧ VoronoiCell c v p ∧ VoronoiCell c a.val p

def extendedAdj {n : ℕ} (c : Fin n → Point) (v : Fin n) :
    Option (Neighbor c v) → Option (Neighbor c v) → Prop
  | none, none => False
  | none, some a => BoundaryTie c v a
  | some a, none => BoundaryTie c v a
  | some a, some b => (activeLink c v).Adj a b

def extendedLink {n : ℕ} (c : Fin n → Point) (v : Fin n) :
    SimpleGraph (Option (Neighbor c v)) where
  Adj := extendedAdj c v
  symm := ⟨by
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hab
    · exact hab
    · exact SimpleGraph.Adj.symm (G := activeLink c v) hab⟩
  loopless := ⟨by
    intro a
    cases a with
    | none => exact id
    | some a =>
      intro haa
      exact ((activeLink_adj_iff a a).mp haa).1 rfl⟩

def piece {n : ℕ} (c : Fin n → Point) (v : Fin n) :
    Option (Neighbor c v) → Set Point
  | none => {p | VoronoiCell c v p ∧ sqNorm p = 1}
  | some a => {p | VoronoiCell c v p ∧ VoronoiCell c a.val p}

theorem piece_closed {n : ℕ} (c : Fin n → Point) (v : Fin n)
    (a : Option (Neighbor c v)) : IsClosed (piece c v a) := by
  cases a with
  | none =>
    exact (voronoiCell_isClosed c v).inter
      (isClosed_eq (by fun_prop [sqNorm]) continuous_const)
  | some a =>
    exact (voronoiCell_isClosed c v).inter (voronoiCell_isClosed c a.val)

theorem piece_nonempty {n : ℕ} {c : Fin n → Point} {v : Fin n}
    (hv : v ∈ unitBoundaryCells c) (a : Option (Neighbor c v)) :
    (piece c v a).Nonempty := by
  cases a with
  | none =>
    obtain ⟨p, hp, hpc⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨p, hpc, hp⟩
  | some a => exact a.property.2

theorem piece_frontier {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (v : Fin n) (a : Option (Neighbor c v)) :
    piece c v a ⊆ frontier {p : Point | VoronoiCell c v p} := by
  intro p hp
  cases a with
  | none => exact unit_cell_frontier hp.2 hp.1
  | some a => exact shared_point_frontier h a.property.1 hp.1 hp.2

theorem pieces_cover {n : ℕ} {c : Fin n → Point} (v : Fin n) :
    frontier {p : Point | VoronoiCell c v p} ⊆ ⋃ a, piece c v a := by
  intro p hp
  have hpc : VoronoiCell c v p := by
    have hh := hp.1
    rwa [(voronoiCell_isClosed c v).closure_eq] at hh
  rcases DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_unit_or_neighbor hp with hu | ⟨j, hj, hpj⟩
  · exact Set.mem_iUnion.mpr ⟨none, hpc, hu⟩
  · exact Set.mem_iUnion.mpr
      ⟨some ⟨j, DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj⟩, hpc, hpj⟩

theorem adjacent_of_piece_intersection {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {v : Fin n} {a b : Option (Neighbor c v)}
    (hab : a ≠ b) {p : Point} (ha : p ∈ piece c v a) (hb : p ∈ piece c v b) :
    (extendedLink c v).Adj a b := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (hab rfl)
    | some b => exact ⟨p, ha.2, ha.1, hb.2⟩
  | some a =>
    cases b with
    | none => exact ⟨p, hb.2, hb.1, ha.2⟩
    | some b =>
      exact activeLink_adj_of_shared_point h
        (fun he => hab (congrArg some he)) ha.1 ha.2 hb.2

theorem extended_connected {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {v : Fin n} (hv : v ∈ unitBoundaryCells c) :
    (extendedLink c v).Connected := by
  let Reach : Option (Neighbor c v) → Option (Neighbor c v) → Prop :=
    (extendedLink c v).Reachable
  refine ⟨?_⟩
  intro a b
  by_contra hnot
  let A : Set Point := ⋃ j, if Reach a j then piece c v j else ∅
  let B : Set Point := ⋃ j, if Reach a j then ∅ else piece c v j
  have hA : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Reach a j <;> simp [hj, piece_closed]
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : Reach a j <;> simp [hj, piece_closed]
  have hcover : frontier {p : Point | VoronoiCell c v p} ⊆ A ∪ B := by
    intro p hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (pieces_cover v hp)
    by_cases hr : Reach a j
    · exact Or.inl (Set.mem_iUnion.mpr ⟨j, by simp [hr, hj]⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, by simp [hr, hj]⟩)
  have hAne : (frontier {p : Point | VoronoiCell c v p} ∩ A).Nonempty := by
    obtain ⟨p, hp⟩ := piece_nonempty hv a
    exact ⟨p, piece_frontier h v a hp,
      Set.mem_iUnion.mpr ⟨a, by simp [Reach, hp]⟩⟩
  have hBne : (frontier {p : Point | VoronoiCell c v p} ∩ B).Nonempty := by
    obtain ⟨p, hp⟩ := piece_nonempty hv b
    exact ⟨p, piece_frontier h v b hp,
      Set.mem_iUnion.mpr ⟨b, by simp [Reach, hnot, hp]⟩⟩
  obtain ⟨p, _, hpA, hpB⟩ :=
    (isPreconnected_closed_iff.mp (cell_frontier_connected h v).2)
      A B hA hB hcover hAne hBne
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hpA
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hpB
  by_cases hrx : Reach a x
  · by_cases hry : Reach a y
    · simp [hry] at hy
    · have hpx : p ∈ piece c v x := by simpa [hrx] using hx
      have hpy : p ∈ piece c v y := by simpa [hry] using hy
      have hxy : x ≠ y := by intro he; exact hry (he ▸ hrx)
      exact hry (hrx.trans (adjacent_of_piece_intersection h hxy hpx hpy).reachable)
  · simp [hrx] at hx

/-- The degree is the number of original faces at the same real edge. -/
theorem link_degree_pair {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (v : Fin n) (a : Neighbor c v) :
    (activeLink c v).degree a =
      (Finset.univ.filter (fun f : VoronoiFace c => v ∈ f.val ∧ a.val ∈ f.val)).card := by
  calc
    _ = (triangleLinkGraph (faceTriangle (centers := c)) v).degree a.val :=
      activeLinkGraph_degree (faceTriangle (centers := c)) (siteGraph c)
        (faceTriangle_valid h) v a
    _ = _ := by
      simpa only [faceTriangle_vertices] using triangleLink_degree
        (faceTriangle (centers := c)) (siteGraph c) v a.val a.property.1
        (faceTriangle_valid h) faceTriangle_unique

theorem link_degree {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hr : r < 1/2) (v : Fin n) (a : Neighbor c v) :
    (activeLink c v).degree a = if BoundaryTie c v a then 1 else 2 := by
  rw [link_degree_pair h]
  let S : Finset (VoronoiFace c) := Finset.univ.filter
    (fun f => v ∈ f.val ∧ a.val ∈ f.val)
  obtain ⟨f, hvf, haf⟩ := Radial.BoundaryFaceOrientation.edge_has_face h hr
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent a.property)
  have hpair : ∃ f : VoronoiFace c, v ∈ f.val ∧ a.val ∈ f.val := by
    have he := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch_iff f
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent a.property)).mpr ⟨hvf, haf⟩
    have hs : ({v, a.val} : Finset (Fin n)) ⊆ f.val := he
    exact ⟨f, hs (by simp), hs (by simp)⟩
  obtain ⟨f, hvf, haf⟩ := hpair
  have hfm : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, haf⟩
  by_cases hb : BoundaryTie c v a
  · rw [ite_eq_left hb]
    obtain ⟨p, hp, hpv, hpa⟩ := hb
    have heq : S = {f} := by
      ext g
      constructor
      · intro hg
        have hgm := (Finset.mem_filter.mp hg).2
        exact Finset.mem_singleton.mpr
          (boundary_pair_face_unique h a.property.1 hp hpv hpa g f hgm.1 hgm.2 hvf haf)
      · intro hg
        have hgf := Finset.mem_singleton.mp hg
        simpa only [hgf] using hfm
    change S.card = 1
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right hb]
    obtain hunit | ⟨g, hgf, hvg, hag⟩ := face_pair_boundary_or_second h f hvf haf a.property.1
    · exact False.elim (hb hunit)
    · have hu : S.card ≤ 2 := by
        simpa [S, CentralPatch.CentralPatchIncidence.pairFaces, CentralPatch.CentralPatchBoundary.faces] using
          CentralPatch.CentralPatchIncidence.pair_card_le_two h Finset.univ a.property.1
      have hsub : ({f, g} : Finset (VoronoiFace c)) ⊆ S := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hfm
        · have hkg := Finset.mem_singleton.mp hk
          subst k
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvg, hag⟩
      have hl := Finset.card_le_card hsub
      have hfg : f ≠ g := hgf.symm
      have htwo : ({f, g} : Finset (VoronoiFace c)).card = 2 := by simp [hfg]
      rw [htwo] at hl
      change S.card = 2
      omega

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}

def prev (C : BoundaryCycle c) (i : Fin C.count) : Fin C.count :=
  (finRotate C.count).symm i

theorem next_eq_rotate (C : BoundaryCycle c) (i : Fin C.count) :
    C.next i = finRotate C.count i := by
  apply Fin.ext
  simp only [Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, FiniteComplex.FiniteDirectedCycles.finRotate_val]

@[simp] theorem next_prev (C : BoundaryCycle c) (i : Fin C.count) :
    C.next (prev C i) = i := by
  rw [next_eq_rotate]
  exact (finRotate C.count).apply_symm_apply i

theorem eq_prev_of_next (C : BoundaryCycle c) {i j : Fin C.count}
    (hji : C.next j = i) : j = prev C i := by
  apply C.next_injective
  rw [hji, next_prev]

def nextNeighbor (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (i : Fin C.count) : Neighbor c (C.owner i) :=
  ⟨C.owner (C.next i), C.neighbor_labels_ne (by have hh := C.seven_le_count h hr; omega) i,
    C.switch i, (C.switch_cells i).1, (C.switch_cells i).2⟩

def prevNeighbor (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (i : Fin C.count) : Neighbor c (C.owner i) := by
  have hne := C.neighbor_labels_ne (by have hh := C.seven_le_count h hr; omega) (prev C i)
  have hc := C.switch_cells (prev C i)
  rw [next_prev] at hne hc
  exact ⟨C.owner (prev C i), hne.symm, C.switch (prev C i), hc.2, hc.1⟩

theorem prev_next_distinct (C : BoundaryCycle c) (h : NormalizedCover c r)
    (hr : r < 1/2) (i : Fin C.count) :
    prevNeighbor C h hr i ≠ nextNeighbor C h hr i := by
  intro he
  have hidx := C.owner_injective (congrArg Subtype.val he)
  change prev C i = C.next i at hidx
  have hn := C.next_next_ne_self (by have hh := C.seven_le_count h hr; omega) (prev C i)
  rw [next_prev] at hn
  exact hn hidx.symm

theorem boundaryTie_iff (C : BoundaryCycle c) (h : NormalizedCover c r)
    (hr : r < 1/2) (i : Fin C.count) (a : Neighbor c (C.owner i)) :
    BoundaryTie c (C.owner i) a ↔
      a = prevNeighbor C h hr i ∨ a = nextNeighbor C h hr i := by
  constructor
  · rintro ⟨p, hp, hpi, hpa⟩
    have ha : a.val ∈ unitBoundaryCells c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hpa⟩
    obtain ⟨j, hj⟩ := (C.owner_range a.val).mp ha
    have hij : i ≠ j := by intro he; exact a.property.1 (by simpa only [he] using hj)
    have hjp : VoronoiCell c (C.owner j) p := by simpa only [hj] using hpa
    rcases C.shared_unit_indices_adjacent h hr i j hij hp hpi hjp with he | he
    · right
      apply Subtype.ext
      change a.val = C.owner (C.next i)
      rw [he]
      exact hj.symm
    · left
      apply Subtype.ext
      change a.val = C.owner (prev C i)
      rw [← eq_prev_of_next C he]
      exact hj.symm
  · rintro (rfl | rfl)
    · refine ⟨C.switch (prev C i), C.switch_unit _, ?_, (C.switch_cells _).1⟩
      simpa only [next_prev] using (C.switch_cells (prev C i)).2
    · exact ⟨C.switch i, C.switch_unit i, (C.switch_cells i).1, (C.switch_cells i).2⟩

theorem activeLink_connected (C : BoundaryCycle c) (h : NormalizedCover c r)
    (hr : r < 1/2) (i : Fin C.count) : (activeLink c (C.owner i)).Connected := by
  let a := prevNeighbor C h hr i
  let b := nextNeighbor C h hr i
  have ha : (activeLink c (C.owner i)).degree a = 1 := by
    rw [link_degree h hr]
    exact ite_eq_left ((boundaryTie_iff C h hr i a).mpr (Or.inl rfl))
  have hab : (activeLink c (C.owner i)).Reachable a b := by
    apply FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd _ a b (by rw [ha]; decide)
    intro j hj
    by_cases hbound : BoundaryTie c (C.owner i) j
    · exact (boundaryTie_iff C h hr i j).mp hbound
    · rw [link_degree h hr, ite_eq_right hbound] at hj
      norm_num at hj
  let collapse : Option (Neighbor c (C.owner i)) → Neighbor c (C.owner i) :=
    fun j => j.getD a
  have hstep {x y : Option (Neighbor c (C.owner i))}
      (hxy : (extendedLink c (C.owner i)).Adj x y) :
      (activeLink c (C.owner i)).Reachable (collapse x) (collapse y) := by
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some y =>
        rcases (boundaryTie_iff C h hr i y).mp hxy with hy | hy
        · simpa only [collapse, Option.getD, hy] using
            (SimpleGraph.Reachable.rfl : (activeLink c (C.owner i)).Reachable a a)
        · simpa only [collapse, Option.getD, hy] using hab
    | some x =>
      cases y with
      | none =>
        rcases (boundaryTie_iff C h hr i x).mp hxy with hx | hx
        · simpa only [collapse, Option.getD, hx] using
            (SimpleGraph.Reachable.rfl : (activeLink c (C.owner i)).Reachable a a)
        · simpa only [collapse, Option.getD, hx] using hab.symm
      | some y => exact (show (activeLink c (C.owner i)).Adj x y from hxy).reachable
  let : Nonempty (Neighbor c (C.owner i)) := ⟨a⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨p⟩ := (extended_connected h (C.owner_boundary i)).preconnected (some x) (some y)
  have transport {u v : Option (Neighbor c (C.owner i))}
      (q : (extendedLink c (C.owner i)).Walk u v) :
      (activeLink c (C.owner i)).Reachable (collapse u) (collapse v) := by
    induction q with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons hq q ih => exact (hstep hq).trans ih
  exact transport p

/-- Every actual outer link is the full path between its two actual
boundary neighbors.  Its consecutive pairs name exactly the original
incident faces, with no supplied face order. -/
theorem exists_ordered_boundary_link (C : BoundaryCycle c) (h : NormalizedCover c r)
    (hr : r < 1/2) (i : Fin C.count) :
    ∃ xs : List (Neighbor c (C.owner i)), xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some (nextNeighbor C h hr i) ∧
      xs.getLast? = some (prevNeighbor C h hr i) ∧ (∀ x, x ∈ xs) ∧
      (∀ x y, (activeLink c (C.owner i)).Adj x y ↔
        s(x,y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : VoronoiFace c => C.owner i ∈ f.val)).image Subtype.val =
        ((xs.zip xs.tail).map
          (fun ab => ({C.owner i,ab.1.val,ab.2.val} : Finset (Fin n)))).toFinset := by
  have hnext : (activeLink c (C.owner i)).degree (nextNeighbor C h hr i) = 1 := by
    rw [link_degree h hr]
    exact ite_eq_left ((boundaryTie_iff C h hr i _).mpr (Or.inr rfl))
  have hprev : (activeLink c (C.owner i)).degree (prevNeighbor C h hr i) = 1 := by
    rw [link_degree h hr]
    exact ite_eq_left ((boundaryTie_iff C h hr i _).mpr (Or.inl rfl))
  have hinner (x : Neighbor c (C.owner i)) (hx : x ≠ nextNeighbor C h hr i)
      (hy : x ≠ prevNeighbor C h hr i) : (activeLink c (C.owner i)).degree x = 2 := by
    rw [link_degree h hr]
    apply ite_eq_right
    intro hb
    rcases (boundaryTie_iff C h hr i x).mp hb with he | he
    · exact hy he
    · exact hx he
  obtain ⟨xs, hnodup, hlength, hhead, hlast, hfull, hedges⟩ :=
    FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees (activeLink c (C.owner i))
      (nextNeighbor C h hr i) (prevNeighbor C h hr i) (prev_next_distinct C h hr i).symm
      (activeLink_connected C h hr i) hnext hprev hinner
  refine ⟨xs, hnodup, hlength, hhead, hlast, hfull, hedges, ?_⟩
  have hf := incident_faces_eq_link_pairs (faceTriangle (centers := c)) (siteGraph c)
    (C.owner i) (faceTriangle_valid h) (xs.zip xs.tail) hedges
  simp only [faceTriangle_vertices] at hf
  convert hf
  apply List.map_congr_left
  intro ab _
  ext x
  simp


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
