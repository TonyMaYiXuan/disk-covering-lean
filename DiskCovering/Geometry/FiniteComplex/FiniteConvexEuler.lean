module

public import DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Euler counting for a finite compact convex cover of the plane with
at most three sets at any point.  Faces and edges are actual nonempty
three- and two-fold intersections, rather than assumed combinatorial data. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation

open scoped BigOperators
noncomputable section

def cellsAt {α : Type*} [Fintype α] (V : α → Set Point) (p : Point) : Finset α := by
  classical
  exact Finset.univ.filter (fun i => p ∈ V i)

theorem mem_cellsAt {α : Type*} [Fintype α] (V : α → Set Point) (p : Point) (i : α) :
    i ∈ cellsAt V p ↔ p ∈ V i := by
  classical
  simp [cellsAt]

/-- Intersect with the common compact ambient set even for the empty index
set; this makes compactness uniform. -/
def cellIntersection {α : Type*} (D : Set Point) (V : α → Set Point)
    (s : Finset α) : Set Point :=
  {p | p ∈ D ∧ ∀ i ∈ s, p ∈ V i}

theorem cellIntersection_compact {α : Type*} (D : Set Point) (V : α → Set Point)
    (s : Finset α) (hD : IsCompact D) (hV : ∀ i, IsClosed (V i)) :
    IsCompact (cellIntersection D V s) := by
  have heq : cellIntersection D V s = D ∩ ⋂ i ∈ s, V i := by
    ext p
    simp [cellIntersection]
  rw [heq]
  exact hD.inter_right (isClosed_iInter fun i => isClosed_iInter fun _ => hV i)

theorem cellIntersection_convex {α : Type*} (D : Set Point) (V : α → Set Point)
    (s : Finset α) (hD : Convex ℝ D) (hV : ∀ i, Convex ℝ (V i)) :
    Convex ℝ (cellIntersection D V s) := by
  have heq : cellIntersection D V s = D ∩ ⋂ i ∈ s, V i := by
    ext p
    simp [cellIntersection]
  rw [heq]
  exact hD.inter (convex_iInter fun i => convex_iInter fun _ => hV i)

theorem indicator_cellIntersection {α : Type*} [Fintype α] [DecidableEq α]
    (D : Set Point) (V : α → Set Point) (p : Point) (hp : p ∈ D)
    (s : Finset α) :
    indicatorZ (cellIntersection D V s) p =
      if s ⊆ cellsAt V p then 1 else 0 := by
  classical
  have heq : p ∈ cellIntersection D V s ↔ s ⊆ cellsAt V p := by
    simp [cellIntersection, hp, Finset.subset_iff, mem_cellsAt]
  simp [indicatorZ, heq]

/-- Count the k-subsets that lie in one fixed finite set. -/
theorem sum_subset_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : ℕ) :
    (∑ s ∈ Finset.univ.powersetCard k, (if s ⊆ S then (1 : ℤ) else 0)) =
      (Nat.choose S.card k : ℤ) := by
  classical
  have hfilter : (Finset.univ.powersetCard k).filter (fun s => s ⊆ S) =
      S.powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard, and_comm]
  calc
    (∑ s ∈ Finset.univ.powersetCard k, (if s ⊆ S then (1 : ℤ) else 0)) =
        (((Finset.univ.powersetCard k).filter (fun s => s ⊆ S)).card : ℤ) := by
          simp
    _ = (Nat.choose S.card k : ℤ) := by rw [hfilter, Finset.card_powersetCard]

/-- The inclusion-exclusion contribution of a point belonging to at most
three sets. -/
theorem subset_count_euler3 {α : Type*} [Fintype α]
    (S : Finset α) (hcard : S.card ≤ 3) :
    (S.card : ℤ) - (Nat.choose S.card 2 : ℤ) + (Nat.choose S.card 3 : ℤ) =
      if S.card = 0 then 0 else 1 := by
  interval_cases h : S.card <;> norm_num [h, Nat.choose] at *

/-- Pointwise inclusion-exclusion when the ambient set is covered and no
point belongs to four members. -/
theorem pointwise_cell_count_three {α : Type*} [Fintype α] [DecidableEq α]
    (D : Set Point) (V : α → Set Point)
    (hcover : ∀ p, p ∈ D ↔ ∃ i, p ∈ V i)
    (hcard : ∀ p, (cellsAt V p).card ≤ 3) (p : Point) :
    (∑ i, indicatorZ (V i) p) -
      (∑ s ∈ Finset.univ.powersetCard 2, indicatorZ (cellIntersection D V s) p) +
      (∑ s ∈ Finset.univ.powersetCard 3, indicatorZ (cellIntersection D V s) p) -
      indicatorZ D p = 0 := by
  classical
  by_cases hp : p ∈ D
  · have hsingle : (∑ i, indicatorZ (V i) p) = ((cellsAt V p).card : ℤ) := by
      simp [indicatorZ, cellsAt]
    have hcount (k : ℕ) :
        (∑ s ∈ Finset.univ.powersetCard k, indicatorZ (cellIntersection D V s) p) =
          (Nat.choose (cellsAt V p).card k : ℤ) := by
      simp_rw [indicator_cellIntersection D V p hp]
      exact sum_subset_indicator (cellsAt V p) k
    have hpos : 0 < (cellsAt V p).card := by
      obtain ⟨i, hi⟩ := (hcover p).mp hp
      exact Finset.card_pos.mpr ⟨i, (mem_cellsAt V p i).mpr hi⟩
    have heuler := subset_count_euler3 (cellsAt V p) (hcard p)
    simp only [Nat.ne_of_gt hpos, ite_false] at heuler
    rw [hsingle, hcount 2, hcount 3]
    simp only [indicatorZ, hp, ite_true]
    linarith
  · have hi : ∀ i, p ∉ V i := by
      intro i h
      exact hp ((hcover p).mpr ⟨i, h⟩)
    simp [indicatorZ, hi, cellIntersection, hp]

/-- Replace a sum over all finite subsets, gated by cardinality, with a sum
over the actual k-subsets. -/
theorem sum_card_gate {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : Finset α → ℤ) :
    (∑ s : Finset α, (if s.card = k then 1 else 0) * f s) =
      ∑ s ∈ Finset.univ.powersetCard k, f s := by
  classical
  have hset : (Finset.univ : Finset (Finset α)).filter (fun s => s.card = k) =
      Finset.univ.powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [← hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp_all

theorem sum_neg_card_gate {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : Finset α → ℤ) :
    (∑ s : Finset α, (if s.card = k then -1 else 0) * f s) =
      -(∑ s ∈ Finset.univ.powersetCard k, f s) := by
  classical
  calc
    (∑ s : Finset α, (if s.card = k then -1 else 0) * f s) =
        -(∑ s : Finset α, (if s.card = k then 1 else 0) * f s) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s _
          split_ifs <;> simp_all
    _ = _ := by rw [sum_card_gate]

abbrev EulerIndex (α : Type*) := α ⊕ (Finset α ⊕ (Finset α ⊕ Unit))

def eulerSet {α : Type*} (D : Set Point) (V : α → Set Point) : EulerIndex α → Set Point
  | .inl i => V i
  | .inr (.inl s) => cellIntersection D V s
  | .inr (.inr (.inl s)) => cellIntersection D V s
  | .inr (.inr (.inr _)) => D

def eulerWeight {α : Type*} : EulerIndex α → ℤ
  | .inl _ => 1
  | .inr (.inl s) => if s.card = 2 then -1 else 0
  | .inr (.inr (.inl s)) => if s.card = 3 then 1 else 0
  | .inr (.inr (.inr _)) => -1

theorem euler_sum_identity {α : Type*} [Fintype α] [DecidableEq α]
    (D : Set Point) (V : α → Set Point) (f : Set Point → ℤ) :
    (∑ a : EulerIndex α, eulerWeight a * f (eulerSet D V a)) =
      (∑ i, f (V i)) -
        (∑ s ∈ Finset.univ.powersetCard 2, f (cellIntersection D V s)) +
        (∑ s ∈ Finset.univ.powersetCard 3, f (cellIntersection D V s)) - f D := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, eulerSet, eulerWeight,
    one_mul, neg_one_mul]
  rw [sum_neg_card_gate, sum_card_gate]
  ring

/-- Unordered k-tuples with a nonempty intersection of the actual sets. -/
def nonemptyIntersections {α : Type*} [Fintype α]
    (D : Set Point) (V : α → Set Point) (k : ℕ) : Finset (Finset α) := by
  classical
  exact (Finset.univ.powersetCard k).filter (fun s => (cellIntersection D V s).Nonempty)

theorem sum_nonempty_intersections {α : Type*} [Fintype α] [DecidableEq α]
    (D : Set Point) (V : α → Set Point) (k : ℕ) :
    (∑ s ∈ Finset.univ.powersetCard k, nonemptyIndicator (cellIntersection D V s)) =
      ((nonemptyIntersections D V k).card : ℤ) := by
  classical
  simp [nonemptyIntersections, nonemptyIndicator]

/-- The Euler relation for a nonempty compact convex set covered by finitely
many nonempty compact convex sets, with no fourfold intersection.  The two
and three terms count nonempty unordered intersections themselves. -/
theorem finite_compact_convex_cover_euler3 {α : Type*} [Fintype α] [DecidableEq α]
    (D : Set Point) (V : α → Set Point)
    (hDc : Convex ℝ D) (hDk : IsCompact D) (hDne : D.Nonempty)
    (hVc : ∀ i, Convex ℝ (V i)) (hVk : ∀ i, IsCompact (V i))
    (hVne : ∀ i, (V i).Nonempty)
    (hcover : ∀ p, p ∈ D ↔ ∃ i, p ∈ V i)
    (hcard : ∀ p, (cellsAt V p).card ≤ 3) :
    (Fintype.card α : ℤ) - ((nonemptyIntersections D V 2).card : ℤ) +
      ((nonemptyIntersections D V 3).card : ℤ) = 1 := by
  classical
  have hconv (a : EulerIndex α) : Convex ℝ (eulerSet D V a) := by
    rcases a with i | a
    · exact hVc i
    · rcases a with s | a
      · exact cellIntersection_convex D V s hDc hVc
      · rcases a with s | u
        · exact cellIntersection_convex D V s hDc hVc
        · exact hDc
  have hcompact (a : EulerIndex α) : IsCompact (eulerSet D V a) := by
    rcases a with i | a
    · exact hVk i
    · rcases a with s | a
      · exact cellIntersection_compact D V s hDk (fun i => (hVk i).isClosed)
      · rcases a with s | u
        · exact cellIntersection_compact D V s hDk (fun i => (hVk i).isClosed)
        · exact hDk
  have hpointwise (p : Point) :
      (∑ a : EulerIndex α, eulerWeight a * indicatorZ (eulerSet D V a) p) = 0 := by
    rw [euler_sum_identity D V (fun s => indicatorZ s p)]
    exact pointwise_cell_count_three D V hcover hcard p
  have h := finite_compact_convex_indicator_relation_plane
    (eulerSet D V) eulerWeight hconv hcompact hpointwise
  rw [euler_sum_identity] at h
  have hsingle : (∑ i, nonemptyIndicator (V i)) = (Fintype.card α : ℤ) := by
    simp [nonemptyIndicator, hVne]
  rw [hsingle, sum_nonempty_intersections D V 2, sum_nonempty_intersections D V 3] at h
  simp only [nonemptyIndicator, hDne, ite_true] at h
  linarith

end
end DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
