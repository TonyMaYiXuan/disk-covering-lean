module

public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import DiskCovering.Geometry.FiniteComplex.FiniteConvexEuler

@[expose] public section

/-! Euler counting for the actual restricted Voronoi diagram.  Both edges
and faces are defined by nonempty intersections of the real cells. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (FourPointCocircular blend blend_inUnitDisk sqNorm unitDisk_iff)

open FiniteComplex.FiniteConvexValuation
noncomputable section

def restrictedVoronoiCellSet {m : ℕ} (centers : Fin m → Point)
    (i : Fin m) : Set Point := {p | VoronoiCell centers i p}

/-- Unordered pairs of actual sites whose restricted Voronoi cells meet. -/
def voronoiEdges {m : ℕ} (centers : Fin m → Point) : Finset (Finset (Fin m)) := by
  classical
  exact (Finset.univ.powersetCard 2).filter
    (fun s => ∃ p, ∀ i ∈ s, VoronoiCell centers i p)

theorem mem_voronoiEdges_iff {m : ℕ} (centers : Fin m → Point)
    (s : Finset (Fin m)) :
    s ∈ voronoiEdges centers ↔
      s.card = 2 ∧ ∃ p, ∀ i ∈ s, VoronoiCell centers i p := by
  classical
  simp [voronoiEdges, Finset.mem_powersetCard]

theorem pair_mem_voronoiEdges_iff {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) :
    ({i, j} : Finset (Fin m)) ∈ voronoiEdges centers ↔
      voronoiDualGraph centers i j := by
  classical
  simp [mem_voronoiEdges_iff, voronoiDualGraph, VoronoiAdjacent,
    Finset.card_pair_eq_two_iff]

private theorem unitDisk_compact_euler : IsCompact {p : Point | inUnitDisk p} := by
  have hbox : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed {p : Point | inUnitDisk p} := by
    change IsClosed {p : Point | sqDist p (0,0) ≤ 1}
    exact isClosed_le (by fun_prop [sqDist]) continuous_const
  have hsubset : {p : Point | inUnitDisk p} ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro p hp
    change p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1
    have hnorm : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp
    have hx : p.1^2 ≤ 1 := by
      dsimp [sqNorm] at hnorm
      nlinarith [sq_nonneg p.2]
    have hy : p.2^2 ≤ 1 := by
      dsimp [sqNorm] at hnorm
      nlinarith [sq_nonneg p.1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  exact hbox.of_isClosed_subset hclosed hsubset

private theorem unitDisk_convex_euler : Convex ℝ {p : Point | inUnitDisk p} := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  have hb' : b = 1-a := by linarith
  subst b
  have hsum : a ≤ 1 := by linarith
  have heq : a • p + (1-a) • q = blend a p q := by
    ext <;> simp [blend]
  rw [heq]
  exact blend_inUnitDisk ha hsum hp hq

private theorem restrictedVoronoiCellSet_convex {m : ℕ}
    (centers : Fin m → Point) (i : Fin m) :
    Convex ℝ (restrictedVoronoiCellSet centers i) := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  have hb' : b = 1-a := by linarith
  subst b
  have hsum : a ≤ 1 := by linarith
  have heq : a • p + (1-a) • q = blend a p q := by
    ext <;> simp [blend]
  rw [heq]
  exact cell_blend ha hsum hp hq

private theorem restrictedVoronoiCellSet_compact {m : ℕ}
    (centers : Fin m → Point) (i : Fin m) :
    IsCompact (restrictedVoronoiCellSet centers i) := by
  apply unitDisk_compact_euler.of_isClosed_subset (voronoiCell_isClosed centers i)
  intro p hp
  exact hp.1

private theorem restrictedVoronoiCellSet_nonempty {m : ℕ}
    (centers : Fin m → Point) (hcenters : ∀ i, inUnitDisk (centers i))
    (i : Fin m) : (restrictedVoronoiCellSet centers i).Nonempty := by
  refine ⟨centers i, hcenters i, ?_⟩
  intro j
  simp [sqDist]
  positivity

private def voronoiIntersections {m : ℕ} (centers : Fin m → Point)
    (k : ℕ) : Finset (Finset (Fin m)) := by
  classical
  exact (Finset.univ.powersetCard k).filter
    (fun s => ∃ p, ∀ i ∈ s, VoronoiCell centers i p)

private theorem actual_intersections {m : ℕ} (centers : Fin m → Point)
    (k : ℕ) (hk : 0 < k) :
    nonemptyIntersections {p | inUnitDisk p} (restrictedVoronoiCellSet centers) k =
      voronoiIntersections centers k := by
  classical
  ext s
  simp only [nonemptyIntersections, voronoiIntersections,
    Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, p, hp, hcells⟩
    exact ⟨hcard, p, hcells⟩
  · rintro ⟨hcard, p, hcells⟩
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hsne
    exact ⟨hcard, p, (hcells i hi).1, hcells⟩

private theorem voronoi_cell_multiplicity_le_three {m : ℕ}
    (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (p : Point) : (cellsAt (restrictedVoronoiCellSet centers) p).card ≤ 3 := by
  classical
  by_contra hnot
  have hfour : 4 ≤ (cellsAt (restrictedVoronoiCellSet centers) p).card := by omega
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hfour
  let f : Fin 4 ↪o Fin m := s.orderEmbOfFin hscard
  have howner (i : Fin 4) : VoronoiCell centers (f i) p := by
    apply (mem_cellsAt (restrictedVoronoiCellSet centers) p (f i)).mp
    apply hs
    exact s.orderEmbOfFin_mem hscard i
  exact no_four_way_voronoi_tie_of_no_cocircular centers hnoFour
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 3))
    (f.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    (f.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (f.injective.ne (by decide : (2 : Fin 4) ≠ 3))
    (howner 0) (howner 1) (howner 2) (howner 3)

/-- Actual Voronoi Euler relation, independent of edge-face incidence and
without assuming a triangulation or a list of faces. -/
theorem voronoi_dual_euler {m : ℕ} [NeZero m]
    (centers : Fin m → Point) (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l)) :
    (m : ℤ) - ((voronoiEdges centers).card : ℤ) +
      ((voronoiFaces centers).card : ℤ) = 1 := by
  classical
  let D : Set Point := {p | inUnitDisk p}
  let V : Fin m → Set Point := restrictedVoronoiCellSet centers
  have hcover : ∀ p, p ∈ D ↔ ∃ i, p ∈ V i := by
    intro p
    constructor
    · intro hp
      exact closest_cell_exists centers p hp
    · rintro ⟨i, hi⟩
      exact hi.1
  have h := finite_compact_convex_cover_euler3 D V
    unitDisk_convex_euler unitDisk_compact_euler
    ⟨(0,0), by norm_num [D, inUnitDisk, sqDist]⟩
    (restrictedVoronoiCellSet_convex centers)
    (restrictedVoronoiCellSet_compact centers)
    (restrictedVoronoiCellSet_nonempty centers hcenters)
    hcover (voronoi_cell_multiplicity_le_three centers hnoFour)
  dsimp [D, V] at h
  rw [actual_intersections centers 2 (by decide),
    actual_intersections centers 3 (by decide)] at h
  simpa [voronoiIntersections, voronoiEdges, voronoiFaces] using h

end
end DiskCovering.Geometry.UnitDiskVoronoi
