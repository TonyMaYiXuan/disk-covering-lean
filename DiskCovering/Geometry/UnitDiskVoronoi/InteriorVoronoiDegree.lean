module

public import DiskCovering.Geometry.Circle.ThreeNeighborDisks
public import DiskCovering.Geometry.Radial.RadialFaceExtension

@[expose] public section

/-!
Every genuine interior Voronoi site of a normalized irredundant equal-disk
cover has at least four actual neighbors.

The frontier is first shown to be covered by neighbor disks.  Compact shared
edge extrema give an initial real face.  The real second-incidence theorem
then gives two distinct faces at an interior edge.  If there are at most
three neighbors, repeating this at another edge supplies all three subfaces.
Their strict empty-circle inequalities force the cyclic enclosure needed by
the three-subcircle radius theorem.  A common point of all neighbor disks
then contradicts the actual private point through StarBoundaryCover.

No triangulated polygon, list of Voronoi vertices, cyclic order, or degree
bound is taken as a geometric input.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.Basic (cross sqNorm unitDisk_iff vsub)
open Radial.RadialNormalization Circle.ThreeNeighborDisks
noncomputable section

/-- Actual adjacency through a common clipped Voronoi point. -/
def neighbors {n : ℕ} (centers : Fin n → Point) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (VoronoiAdjacent centers i)

theorem mem_neighbors {n : ℕ} {centers : Fin n → Point} {i j : Fin n} :
    j ∈ neighbors centers i ↔ VoronoiAdjacent centers i j := by
  classical
  simp [neighbors]

theorem self_not_neighbor {n : ℕ} (centers : Fin n → Point) (i : Fin n) :
    i ∉ neighbors centers i := by
  rw [mem_neighbors]
  rintro ⟨h, _⟩
  exact h rfl

theorem cell_strict_unit {n : ℕ} {centers : Fin n → Point} {i : Fin n}
    (hi : i ∉ unitBoundaryCells centers) {x : Point} (hx : VoronoiCell centers i x) :
    sqNorm x < 1 := by
  have hle : sqNorm x ≤ 1 := (unitDisk_iff x).mp hx.1
  by_contra! hge
  have heq : sqNorm x = 1 := le_antisymm hle hge
  apply hi
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, heq, hx⟩

/-- Every cell frontier point is on the unit circle or has another actual
nearest-site owner.  Strict nearest inequalities would give an open neighborhood. -/
theorem frontier_unit_or_neighbor {n : ℕ} {centers : Fin n → Point} {i : Fin n}
    {x : Point}
    (hx : x ∈ frontier {p : Point | VoronoiCell centers i p}) :
    sqNorm x=1 ∨ ∃ j ∈ neighbors centers i, VoronoiCell centers j x := by
  classical
  have hxi : VoronoiCell centers i x := by
    have hxcl := hx.1
    rwa [(voronoiCell_isClosed centers i).closure_eq] at hxcl
  by_cases hboundary : sqNorm x=1
  · exact Or.inl hboundary
  right
  have hstrictUnit : sqNorm x<1 :=
    lt_of_le_of_ne ((unitDisk_iff x).mp hxi.1) hboundary
  by_contra! hnone
  have hstrict : ∀ j, j ≠ i → sqDist x (centers i) < sqDist x (centers j) := by
    intro j hji
    by_contra! hle
    have heq : sqDist x (centers i) = sqDist x (centers j) :=
      le_antisymm (hxi.2 j) hle
    have hxj : VoronoiCell centers j x :=
      ⟨hxi.1, fun k => heq.symm.trans_le (hxi.2 k)⟩
    exact hnone j (mem_neighbors.mpr ⟨Ne.symm hji, x, hxi, hxj⟩) hxj
  let U : Set Point := {p | sqNorm p < 1} ∩
    ⋂ j : Fin n, {p | j = i ∨ sqDist p (centers i) < sqDist p (centers j)}
  have hUopen : IsOpen U := by
    apply IsOpen.inter (isOpen_lt (by fun_prop [sqNorm]) continuous_const)
    apply isOpen_iInter_of_finite
    intro j
    by_cases hji : j = i
    · simp [hji]
    · simpa [hji] using
        (isOpen_lt (by fun_prop [sqDist]) (by fun_prop [sqDist]) :
          IsOpen {p : Point | sqDist p (centers i) < sqDist p (centers j)})
  have hxU : x ∈ U := by
    refine ⟨hstrictUnit, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro j
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr (hstrict j hji)
  have hUcell : U ⊆ {p : Point | VoronoiCell centers i p} := by
    intro p hp
    refine ⟨(unitDisk_iff p).mpr hp.1.le, ?_⟩
    intro j
    have hj := Set.mem_iInter.mp hp.2 j
    rcases hj with hji | hlt
    · simp [hji]
    · exact hlt.le
  have hxInt : x ∈ interior {p : Point | VoronoiCell centers i p} :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hUopen.mem_nhds hxU) hUcell)
  exact hx.2 hxInt

theorem frontier_has_neighbor {n : ℕ} {centers : Fin n → Point} {i : Fin n}
    (hi : i ∉ unitBoundaryCells centers) {x : Point}
    (hx : x ∈ frontier {p : Point | VoronoiCell centers i p}) :
    ∃ j ∈ neighbors centers i, VoronoiCell centers j x := by
  classical
  rcases frontier_unit_or_neighbor hx with hunit | hneighbor
  · have hcell : VoronoiCell centers i x := by
      have hh := hx.1
      rwa [(voronoiCell_isClosed centers i).closure_eq] at hh
    exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hunit,hcell⟩))
  · exact hneighbor

theorem frontier_neighbor_cover {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hc : covers n centers r) {i : Fin n} (hi : i ∉ unitBoundaryCells centers) :
    ∀ x ∈ frontier {p : Point | VoronoiCell centers i p},
      ∃ j ∈ neighbors centers i, sqDist x (centers j) ≤ r^2 := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := frontier_has_neighbor hi hx
  exact ⟨j, hj, cell_distance_le hc hxj⟩

/-- A true interior cell with a private point cannot have all its neighbor
disks passing through one common point. -/
theorem neighbor_disks_not_common {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hc : covers n centers r) (hprivate : PrivateWitnesses centers r)
    (i : Fin n) (hi : i ∉ unitBoundaryCells centers) :
    ¬ ∃ u : Point, ∀ j ∈ neighbors centers i, sqDist u (centers j) ≤ r^2 := by
  rintro ⟨u, hu⟩
  exact CentralPatch.StarBoundaryCover.private_cell_frontier_not_covered hprivate i
    (neighbors centers i) (self_not_neighbor centers i) u hu (frontier_neighbor_cover hc hi)

theorem neighbors_nonempty {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hprivate : PrivateWitnesses centers r) (i : Fin n)
    (hi : i ∉ unitBoundaryCells centers) : (neighbors centers i).Nonempty := by
  obtain ⟨p, hp, hpi, hpother⟩ := hprivate i
  have hpCell : VoronoiCell centers i p := private_point_cell hp hpi hpother
  obtain ⟨x, hx⟩ := CentralPatch.StarBoundaryCover.frontier_nonempty
    (CentralPatch.StarBoundaryCover.voronoiCell_isCompact centers i) ⟨p, hpCell⟩
  obtain ⟨j, hj, _⟩ := frontier_has_neighbor hi hx
  exact ⟨j, hj⟩

private theorem face_vertices_eq {n : ℕ} {centers : Fin n → Point}
    (f : VoronoiFace centers) {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hi : i ∈ f.val) (ha : a ∈ f.val) (hb : b ∈ f.val) : f.val = {i,a,b} := by
  classical
  have hsub : ({i,a,b} : Finset (Fin n)) ⊆ f.val := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [f.card]
  simp [hia, hib, hab]

private theorem face_neighbor {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (f : VoronoiFace centers) {i j : Fin n}
    (hij : i ≠ j) (hi : i ∈ f.val) (hj : j ∈ f.val) :
    j ∈ neighbors centers i :=
  mem_neighbors.mpr ⟨hij, f.witness,
    f.witness_mem h.no_three_collinear i hi, f.witness_mem h.no_three_collinear j hj⟩

/-- An interior real edge has a real incident face, obtained from its
compact projection extrema rather than from a combinatorial face list. -/
theorem neighbor_has_face {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i j : Fin n}
    (hi : i ∉ unitBoundaryCells centers) (hj : j ∈ neighbors centers i) :
    ∃ f : VoronoiFace centers, i ∈ f.val ∧ j ∈ f.val := by
  have ha := mem_neighbors.mp hj
  obtain ⟨p, _q, hpi, _hpj, htype, _hqi, _hqj, _htypeq⟩ :=
    shared_pair_cell_extrema_are_boundary_or_face centers h.distinct
      h.no_three_collinear ha.1 ha.2
  rcases htype with hb | ⟨f, hif, hjf, _⟩
  · have hh := cell_strict_unit hi hpi
    linarith
  · exact ⟨f, hif, hjf⟩

theorem interior_edge_second_face {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) {i j : Fin n}
    (hi : i ∉ unitBoundaryCells centers) (f : VoronoiFace centers)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hij : i ≠ j) :
    ∃ g : VoronoiFace centers, g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
  rcases Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second h f hif hjf hij with hb | hg
  · obtain ⟨q, hqUnit, hqi, _hqj⟩ := hb
    have hstrict := cell_strict_unit hi hqi
    linarith
  · exact hg

private theorem empty_circle_of_three_owners {n : ℕ}
    {centers : Fin n → Point} {r : ℝ} (h : NormalizedCover centers r)
    {i a b d : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hid : i ≠ d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {q : Point} (hqi : VoronoiCell centers i q)
    (hqa : VoronoiCell centers a q) (hqb : VoronoiCell centers b q) :
    EmptyCircleBound (centers i) (centers a) (centers b) (centers d) r := by
  have heqA := le_antisymm (hqi.2 a) (hqa.2 i)
  have heqB := le_antisymm (hqi.2 b) (hqb.2 i)
  refine ⟨q, heqA, heqB, cell_distance_le h.covering hqi, ?_⟩
  by_contra! hle
  have heqD := le_antisymm (hqi.2 d) hle
  exact h.no_four_cocircular i a b d hia hib hid hab had hbd
    ⟨q, heqA, heqB, heqD⟩

/-- The actual interior minimum degree bound.  Its only geometric inputs
are the produced normalized cover, genuine private witnesses, and the fact
that the selected actual cell misses the unit boundary. -/
theorem interior_degree_at_least_four {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hprivate : PrivateWitnesses centers r)
    (i : Fin n) (hi : i ∉ unitBoundaryCells centers) :
    4 ≤ (neighbors centers i).card := by
  classical
  by_contra hbad
  have hcard : (neighbors centers i).card ≤ 3 := by omega
  obtain ⟨a, ha⟩ := neighbors_nonempty hprivate i hi
  have hia : i ≠ a := (mem_neighbors.mp ha).1
  obtain ⟨f, hif, haf⟩ := neighbor_has_face h hi ha
  obtain ⟨b, hbf, hbi, hba⟩ := face_exists_third_label f i a
  have hib : i ≠ b := Ne.symm hbi
  have hab : a ≠ b := Ne.symm hba
  have hb : b ∈ neighbors centers i := face_neighbor h f hib hif hbf
  have hfval : f.val = {i,a,b} := face_vertices_eq f hia hib hab hif haf hbf
  obtain ⟨g, hgf, hig, hag⟩ := interior_edge_second_face h hi f hif haf hia
  obtain ⟨d, hdg, hdi, hda⟩ := face_exists_third_label g i a
  have hid : i ≠ d := Ne.symm hdi
  have had : a ≠ d := Ne.symm hda
  have hgval : g.val = {i,a,d} := face_vertices_eq g hia hid had hig hag hdg
  have hdb : d ≠ b := by
    intro heq
    apply hgf
    apply Subtype.ext
    rw [hgval, hfval, heq]
  have hbd : b ≠ d := Ne.symm hdb
  have hd : d ∈ neighbors centers i := face_neighbor h g hid hig hdg
  have htripleCard : ({a,b,d} : Finset (Fin n)).card = 3 := by
    simp [hab, had, hbd]
  have htripleSub : ({a,b,d} : Finset (Fin n)) ⊆ neighbors centers i := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  have hneigh : neighbors centers i = {a,b,d} := by
    apply (Finset.eq_of_subset_of_card_le htripleSub ?_).symm
    rw [htripleCard]
    exact hcard
  obtain ⟨k, hkf, hik, hbk⟩ := interior_edge_second_face h hi f hif hbf hib
  obtain ⟨e, hek, hei, heb⟩ := face_exists_third_label k i b
  have hie : i ≠ e := Ne.symm hei
  have hbe : b ≠ e := Ne.symm heb
  have hkval : k.val = {i,b,e} := face_vertices_eq k hib hie hbe hik hbk hek
  have heMem : e ∈ neighbors centers i := face_neighbor h k hie hik hek
  have hea : e ≠ a := by
    intro heq
    apply hkf
    apply Subtype.ext
    rw [hkval, hfval, heq]
    ext j
    simp [or_comm]
  have hed : e = d := by
    rw [hneigh] at heMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at heMem
    rcases heMem with he | he | he
    · exact (hea he).elim
    · exact (heb he).elim
    · exact he
  have hdk : d ∈ k.val := by simpa only [hed] using hek
  have hAB : EmptyCircleBound (centers i) (centers a) (centers b) (centers d) r :=
    empty_circle_of_three_owners h hia hib hid hab had hbd
      (f.witness_mem h.no_three_collinear i hif)
      (f.witness_mem h.no_three_collinear a haf)
      (f.witness_mem h.no_three_collinear b hbf)
  have hBD : EmptyCircleBound (centers i) (centers b) (centers d) (centers a) r :=
    empty_circle_of_three_owners h hib hid hia hbd (Ne.symm hab) (Ne.symm had)
      (k.witness_mem h.no_three_collinear i hik)
      (k.witness_mem h.no_three_collinear b hbk)
      (k.witness_mem h.no_three_collinear d hdk)
  have hDA : EmptyCircleBound (centers i) (centers d) (centers a) (centers b) r :=
    empty_circle_of_three_owners h hid hia hib (Ne.symm had) (Ne.symm hbd) hab
      (g.witness_mem h.no_three_collinear i hig)
      (g.witness_mem h.no_three_collinear d hdg)
      (g.witness_mem h.no_three_collinear a hag)
  have harea : cross (vsub (centers a) (centers i))
      (vsub (centers b) (centers i)) ≠ 0 := h.no_three_collinear i a b hia hab hib
  obtain ⟨u, hua, hub, hud⟩ :=
    common_point_of_empty_subcircles h.covering.1 harea hAB hBD hDA
  apply neighbor_disks_not_common h.covering hprivate i hi
  refine ⟨u, ?_⟩
  intro j hj
  rw [hneigh] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;> assumption

end
end DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
