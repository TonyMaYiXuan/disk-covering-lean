module

public import DiskCovering.N29.Lower.B15.K11.Ear
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (DiagramLabels Recurs Rim ShellPatch cyclicEdges diskEdges normalized_edges onBlock ownerShell positiveOwners)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

private theorem original_triangle {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (recurs : Recurs d mark r K) {a b c : Fin n}
    (ab : {a,b} ∈ diskEdges K.1) (bc : {b,c} ∈ diskEdges K.1) (ca : {c,a} ∈ diskEdges K.1) :
    ({a,b,c} : Finset (Fin n)) ∈ K.1 := by
  obtain ⟨_, _, _, e, C, ha, hr, hF, _⟩ := recurs 1 zero_lt_one
  have hE := normalized_edges C ha.normalized hr
  have lift {x y : Fin n} (h : {x,y} ∈ diskEdges K.1) : VoronoiAdjacent e x y := by
    apply (pair_mem_voronoiEdges_iff e x y).mp
    rw [← hE, hF]
    exact h
  have actual : ({a,b,c} : Finset (Fin n)) ∈ voronoiFaces e :=
    Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces ha.normalized ha.privatePoints
      (lift ab) (lift bc) (lift ca)
  exact hF ▸ actual

private theorem at_most_two_common_neighbors {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (recurs : Recurs d mark r K) {x y : Fin n}
    (edge : {x,y} ∈ diskEdges K.1) {common : Finset (Fin n)}
    (adjacent : ∀ z ∈ common, {x,z} ∈ diskEdges K.1 ∧ {y,z} ∈ diskEdges K.1) : common.card ≤ 2 := by
  classical
  let faces := K.1.filter fun f => ({x,y} : Finset (Fin n)) ⊆ f
  let face (z : Fin n) : Finset (Fin n) := {x,y,z}
  have pairCard {a b : Fin n} (hm : {a,b} ∈ diskEdges K.1) : ({a,b} : Finset (Fin n)).card = 2 := by
    obtain ⟨_, _, sub⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_powersetCard.mp sub).2
  have different {a b : Fin n} (hm : {a,b} ∈ diskEdges K.1) : a ≠ b := by
    rintro rfl
    simpa using pairCard hm
  have actual (z : Fin n) (hm : z ∈ common) : face z ∈ faces := by
    obtain ⟨hx, hy⟩ := adjacent z hm
    exact Finset.mem_filter.mpr ⟨original_triangle recurs edge hy
      (by simpa only [Finset.pair_comm] using hx), by simp [face, Finset.insert_subset_iff]⟩
  have injective : Set.InjOn face (↑common : Set (Fin n)) := by
    intro a ha b hb eq
    have hx := (different (adjacent a ha).1).symm
    have hy := (different (adjacent a ha).2).symm
    have hm : a ∈ face b := eq ▸ (by simp [face] : a ∈ face a)
    simpa [face, hx, hy] using hm
  obtain ⟨f,hf,sub⟩ := Finset.mem_biUnion.mp edge
  have count := recurs.edge_incidence hf (Finset.mem_powersetCard.mp sub).1 (pairCard edge)
  have le : faces.card ≤ 2 := by
    change (K.1.filter fun f => ({x,y} : Finset (Fin n)) ⊆ f).card ≤ 2
    rw [count]
    split <;> decide
  have card := Finset.card_le_card (Finset.image_subset_iff.mpr actual)
  rw [Finset.card_image_of_injOn injective] at card
  exact card.trans le

/-- A cap supported on at most four rim sites and three deep sites is pure
when it retains every original neighbor of each deep site and their degrees
are at least five. Adjacent deep sites would share at least three original
neighbors, each producing an actual face through their common edge. -/
theorem short_cap_deep_empty_of_neighbor_support {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (recurs : Recurs d mark r K) (boundary deep : Finset (Fin n))
    (fewBoundary : boundary.card ≤ 4) (fewDeep : deep.card ≤ 3)
    (degree : ∀ x ∈ deep, 5 ≤ (Finset.univ.filter fun y => {x,y} ∈ diskEdges K.1).card)
    (support : ∀ x ∈ deep, ∀ y, {x,y} ∈ diskEdges K.1 → y ∈ boundary ∪ deep) : deep = ∅ := by
  classical
  let N (x : Fin n) := Finset.univ.filter fun y => {x,y} ∈ diskEdges K.1
  have adj {x y : Fin n} (h : y ∈ N x) : {x,y} ∈ diskEdges K.1 := (Finset.mem_filter.mp h).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have xDegree : 5 ≤ (N x).card := degree x hx
  obtain ⟨y, hy, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := boundary) (t := N x) (by omega)
  have yDeep := (Finset.mem_union.mp (support x hx y (adj hy))).resolve_left hb
  have yDegree : 5 ≤ (N y).card := degree y yDeep
  have all : N x ∪ N y ⊆ boundary ∪ deep :=
    Finset.union_subset (fun z hz => support x hx z (adj hz)) (fun z hz => support y yDeep z (adj hz))
  have cap := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  have sum := Finset.card_union_add_card_inter (N x) (N y)
  have bound := at_most_two_common_neighbors recurs (adj hy) (common := N x ∩ N y)
    (fun z hz => ⟨adj (Finset.mem_inter.mp hz).1, adj (Finset.mem_inter.mp hz).2⟩)
  omega

/-- The original two-step shell chord closes a true triangular ear. Both
shell-edge incidences select that same original face. -/
theorem inside_of_two_step_chord {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (recurs : Recurs d mark r K)
    (P : ShellPatch (positiveOwners d) Q K.1) (i : Fin P.size)
    (chord : {P.vertices i, P.vertices (finRotate P.size (finRotate P.size i))} ∈ diskEdges K.1) :
    P.inside i = shellEar P i ∧ P.inside (finRotate P.size i) = shellEar P i := by
  classical
  let next := finRotate P.size
  let edge (j : Fin P.size) : Finset (Fin n) := {P.vertices j, P.vertices (next j)}
  have subInside (j : Fin P.size) : edge j ⊆ P.inside j := by
    simpa only [edge, Finset.insert_subset_iff, Finset.singleton_subset_iff] using P.inside_edge j
  have onEdge (j : Fin P.size) : edge j ∈ onBlock (diskEdges K.1) Q := by
    obtain ⟨real, contained⟩ := Finset.mem_filter.mp (P.inside_mem j)
    have ne := P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := P.size_ge; omega) j).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨P.inside j, real,
      Finset.mem_powersetCard.mpr ⟨subInside j, Finset.card_pair ne⟩⟩, (subInside j).trans contained⟩
  have original : shellEar P i ∈ K.1 := original_triangle recurs
    (Finset.mem_filter.mp (onEdge i)).1 (Finset.mem_filter.mp (onEdge (next i))).1
    (by simpa only [Finset.pair_comm] using chord)
  have inQ (j : Fin P.size) : P.vertices j ∈ Q := by
    have onShell : P.vertices j ∈ ownerShell Q (positiveOwners d) (diskEdges K.1) :=
      P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact (Finset.mem_filter.mp onShell).1
  have retained : shellEar P i ∈ onBlock K.1 Q := by
    apply Finset.mem_filter.mpr ⟨original, ?_⟩
    simp [shellEar, Finset.insert_subset_iff, inQ]
  have same (j : Fin P.size) (onEar : edge j ⊆ shellEar P i) : P.inside j = shellEar P i := by
    have rim : edge j ∈ cyclicEdges P.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have count := P.incidence _ (onEdge j)
    rw [ite_eq_left rim] at count
    exact Finset.card_le_one.mp count.le _ (Finset.mem_filter.mpr ⟨P.inside_mem j, subInside j⟩)
      _ (Finset.mem_filter.mpr ⟨retained, onEar⟩)
  exact ⟨same i (by simp [edge, next, shellEar, Finset.insert_subset_iff]),
    same (next i) (by simp [edge, next, shellEar])⟩

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
