module

public import DiskCovering.N17.Lower.Classification.OuterEars
meta import DiskCovering.N17.Lower.Classification.OuterEars

@[expose] public section

/-! The actual active outer ring after removing the proved B12 ears.

The finite gate examines every subset of twelve labelled positions and
every active choice of cut.  It verifies the skip permutation, its single
cycle, the full active range, and the exact reconstruction formula
`u(t) = t + #{ear edges before t}`.  Its semantic adapter uses the actual
ear-middle predicate proved in `OuterEars`; no additional geometric data
or completeness premise enters the gate.
-/

namespace DiskCovering.N17.Lower.Classification

namespace ActiveRingIndices

def next (i : Fin 12) : Fin 12 := ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

def NoAdjacent (middle : Finset (Fin 12)) : Prop :=
  ∀ i ∈ middle, next i ∉ middle

instance (middle : Finset (Fin 12)) : Decidable (NoAdjacent middle) := by
  unfold NoAdjacent
  infer_instance

def size (middle : Finset (Fin 12)) : ℕ := 12 - middle.card

def skip (middle : Finset (Fin 12)) (i : Fin 12) : Fin 12 :=
  if next i ∈ middle then next (next i) else next i

def entryN (middle : Finset (Fin 12)) (start : Fin 12) (t : ℕ) : Fin 12 :=
  (skip middle)^[t] start

def entry (middle : Finset (Fin 12)) (start : Fin 12) (t : Fin (size middle)) : Fin 12 :=
  entryN middle start t.val

def earEdges (middle : Finset (Fin 12)) (start : Fin 12) : Finset (Fin (size middle)) :=
  Finset.univ.filter (fun i => next (entry middle start i) ∈ middle)

/-- The checked proposition is entirely finite.  In particular the
coordinate formula is checked against the same skip iteration used for
the vertex enumeration, not against a separately proposed ordering. -/
def check (middle : Finset (Fin 12)) (start : Fin 12) : Bool := decide
  (6 ≤ size middle ∧
    Function.Injective (entry middle start) ∧
    (∀ a : Fin 12, a ∉ middle ↔ ∃ t : Fin (size middle), entry middle start t = a) ∧
    (∀ t : Fin (size middle),
      entry middle start (finRotate (size middle) t) = skip middle (entry middle start t)) ∧
    (earEdges middle start).card = middle.card ∧
    (∀ t : Fin (size middle), (entry middle start t).val =
      (start.val + t.val + ((earEdges middle start).filter (fun e => e.val < t.val)).card) % 12) ∧
    entryN middle start (size middle) = start)

theorem all_checks : ∀ middle : Finset (Fin 12), NoAdjacent middle →
    ∀ start : Fin 12, start ∉ middle → check middle start = true := by
  native_decide

theorem check_sound {middle : Finset (Fin 12)} {start : Fin 12}
    (h : check middle start = true) :
    6 ≤ size middle ∧
    Function.Injective (entry middle start) ∧
    (∀ a : Fin 12, a ∉ middle ↔ ∃ t : Fin (size middle), entry middle start t = a) ∧
    (∀ t : Fin (size middle),
      entry middle start (finRotate (size middle) t) = skip middle (entry middle start t)) ∧
    (earEdges middle start).card = middle.card ∧
    (∀ t : Fin (size middle), (entry middle start t).val =
      (start.val + t.val + ((earEdges middle start).filter (fun e => e.val < t.val)).card) % 12) ∧
    entryN middle start (size middle) = start := of_decide_eq_true h

end ActiveRingIndices

namespace PreparedCover

open Geometry.UnitDiskVoronoi
open scoped BigOperators Classical

noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

/-- Actual outer owners, with one arbitrary active owner chosen as the
first.  The final formula records the correspondence to the original
twelve labelled owners and to the ear positions consumed by the census. -/
structure ActiveOuterRing where
  count : ℕ
  count_ge_six : 6 ≤ count
  count_eq : count = G.boundary.count - G.earMiddles.card
  start : Fin G.boundary.count
  outer : Fin count → Fin G.boundary.count
  outer_injective : Function.Injective outer
  outer_range : ∀ a, G.ActiveOwner a ↔ ∃ t, outer t = a
  first : outer ⟨0, by omega⟩ = start
  successor : ∀ t, outer (finRotate count t) = G.activeNext (outer t)
  earEdges : Finset (Fin count)
  earEdges_iff : ∀ t, t ∈ earEdges ↔ G.IsEar (outer t)
  earEdges_card : earEdges.card = G.earMiddles.card
  owner_formula : ∀ t, (outer t).val =
    (start.val + t.val + (earEdges.filter (fun e => e.val < t.val)).card) % G.boundary.count

def ownerOfTwelve (hB : G.boundary.count = 12) (i : Fin 12) : Fin G.boundary.count :=
  ⟨i.val, by simpa only [hB] using i.isLt⟩

def ownerToTwelve (hB : G.boundary.count = 12) (i : Fin G.boundary.count) : Fin 12 :=
  ⟨i.val, by simpa only [hB] using i.isLt⟩

@[simp] theorem ownerOfToTwelve (hB : G.boundary.count = 12) (i : Fin G.boundary.count) :
    G.ownerOfTwelve hB (G.ownerToTwelve hB i) = i := Fin.ext rfl

@[simp] theorem ownerToOfTwelve (hB : G.boundary.count = 12) (i : Fin 12) :
    G.ownerToTwelve hB (G.ownerOfTwelve hB i) = i := Fin.ext rfl

theorem ownerOfTwelve_injective (hB : G.boundary.count = 12) :
    Function.Injective (G.ownerOfTwelve hB) := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin G.boundary.count => i.val) h)

theorem ownerOfTwelve_next (hB : G.boundary.count = 12) (i : Fin 12) :
    G.ownerOfTwelve hB (DiskCovering.N17.Lower.Classification.ActiveRingIndices.next i) = G.next (G.ownerOfTwelve hB i) := by
  apply Fin.ext
  change (i.val + 1) % 12 = (i.val + 1) % G.boundary.count
  rw [hB]

def twelveEarMiddles (hB : G.boundary.count = 12) : Finset (Fin 12) :=
  Finset.univ.filter (fun i => G.EarMiddle (G.ownerOfTwelve hB i))

@[simp] theorem mem_twelveEarMiddles (hB : G.boundary.count = 12) (i : Fin 12) :
    i ∈ G.twelveEarMiddles hB ↔ G.EarMiddle (G.ownerOfTwelve hB i) := by
  simp only [twelveEarMiddles, Finset.mem_filter, Finset.mem_univ, true_and]

theorem twelveEarMiddles_noAdjacent (hB : G.boundary.count = 12) :
    DiskCovering.N17.Lower.Classification.ActiveRingIndices.NoAdjacent (G.twelveEarMiddles hB) := by
  intro i hi hn
  have hm := (G.mem_twelveEarMiddles hB i).mp hi
  have hmnext := (G.mem_twelveEarMiddles hB (DiskCovering.N17.Lower.Classification.ActiveRingIndices.next i)).mp hn
  rw [G.ownerOfTwelve_next] at hmnext
  exact G.earMiddles_not_adjacent hB _ hm hmnext

theorem twelveEarMiddles_card (hB : G.boundary.count = 12) :
    (G.twelveEarMiddles hB).card = G.earMiddles.card := by
  have himage : (G.twelveEarMiddles hB).image (G.ownerOfTwelve hB) = G.earMiddles := by
    ext a
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_twelveEarMiddles hB i).mp hi⟩
    · intro ha
      refine Finset.mem_image.mpr ⟨G.ownerToTwelve hB a, ?_, G.ownerOfToTwelve hB a⟩
      rw [G.mem_twelveEarMiddles, G.ownerOfToTwelve]
      exact (Finset.mem_filter.mp ha).2
  have hc := Finset.card_image_of_injective (G.twelveEarMiddles hB) (G.ownerOfTwelve_injective hB)
  rw [himage] at hc
  exact hc.symm

theorem twelve_skip_semantics (hB : G.boundary.count = 12) (i : Fin 12) :
    G.ownerOfTwelve hB (DiskCovering.N17.Lower.Classification.ActiveRingIndices.skip (G.twelveEarMiddles hB) i) =
      G.activeNext (G.ownerOfTwelve hB i) := by
  have he : DiskCovering.N17.Lower.Classification.ActiveRingIndices.next i ∈ G.twelveEarMiddles hB ↔ G.IsEar (G.ownerOfTwelve hB i) := by
    rw [G.mem_twelveEarMiddles, G.ownerOfTwelve_next, G.earMiddle_next_iff]
  by_cases hi : G.IsEar (G.ownerOfTwelve hB i)
  · simp only [DiskCovering.N17.Lower.Classification.ActiveRingIndices.skip, he.mpr hi, ite_true, activeNext, hi,
      G.ownerOfTwelve_next]
  · have hn : DiskCovering.N17.Lower.Classification.ActiveRingIndices.next i ∉ G.twelveEarMiddles hB := fun h => hi (he.mp h)
    simp only [DiskCovering.N17.Lower.Classification.ActiveRingIndices.skip, hn, ite_false, activeNext, hi,
      G.ownerOfTwelve_next]

/-- Construct the actual active ring with any specified active owner as
cut.  No rotation symmetry of the competitor is invoked: all original
owner labels are retained by `owner_formula`. -/
def activeOuterRing (hB : G.boundary.count = 12)
    (start : Fin G.boundary.count) (hstart : G.ActiveOwner start) : G.ActiveOuterRing := by
  let middle := G.twelveEarMiddles hB
  let start12 := G.ownerToTwelve hB start
  have hactive : start12 ∉ middle := by
    intro h
    have hm := (G.mem_twelveEarMiddles hB start12).mp h
    rw [G.ownerOfToTwelve] at hm
    exact hstart hm
  have hcheck := DiskCovering.N17.Lower.Classification.ActiveRingIndices.all_checks middle (G.twelveEarMiddles_noAdjacent hB) start12 hactive
  have hs := DiskCovering.N17.Lower.Classification.ActiveRingIndices.check_sound hcheck
  have hsize := hs.1
  have hinj := hs.2.1
  have hrange := hs.2.2.1
  have hnext := hs.2.2.2.1
  have hearCard := hs.2.2.2.2.1
  have hformula := hs.2.2.2.2.2.1
  refine {
    count := DiskCovering.N17.Lower.Classification.ActiveRingIndices.size middle
    count_ge_six := hsize
    count_eq := ?_
    start := start
    outer := fun i => G.ownerOfTwelve hB (DiskCovering.N17.Lower.Classification.ActiveRingIndices.entry middle start12 i)
    outer_injective := (G.ownerOfTwelve_injective hB).comp hinj
    outer_range := ?_
    first := ?_
    successor := ?_
    earEdges := DiskCovering.N17.Lower.Classification.ActiveRingIndices.earEdges middle start12
    earEdges_iff := ?_
    earEdges_card := ?_
    owner_formula := ?_ }
  · dsimp only [DiskCovering.N17.Lower.Classification.ActiveRingIndices.size]
    rw [G.twelveEarMiddles_card]
    exact congrArg (fun n => n - G.earMiddles.card) hB.symm
  · intro a
    constructor
    · intro ha
      have hn : G.ownerToTwelve hB a ∉ middle := by
        intro h
        have hm := (G.mem_twelveEarMiddles hB _).mp h
        rw [G.ownerOfToTwelve] at hm
        exact ha hm
      obtain ⟨t, ht⟩ := (hrange _).mp hn
      exact ⟨t, by rw [ht, G.ownerOfToTwelve]⟩
    · rintro ⟨t, rfl⟩ hm
      have hnot : DiskCovering.N17.Lower.Classification.ActiveRingIndices.entry middle start12 t ∉ middle :=
        (hrange _).mpr ⟨t, rfl⟩
      exact hnot ((G.mem_twelveEarMiddles hB _).mpr hm)
  · change G.ownerOfTwelve hB (DiskCovering.N17.Lower.Classification.ActiveRingIndices.entryN middle start12 0) = start
    simpa only [DiskCovering.N17.Lower.Classification.ActiveRingIndices.entryN, Function.iterate_zero, id_eq] using G.ownerOfToTwelve hB start
  · intro t
    rw [hnext, G.twelve_skip_semantics]
  · intro t
    simp only [DiskCovering.N17.Lower.Classification.ActiveRingIndices.earEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [G.mem_twelveEarMiddles, G.ownerOfTwelve_next, G.earMiddle_next_iff]
  · exact hearCard.trans (G.twelveEarMiddles_card hB)
  · intro t
    change (DiskCovering.N17.Lower.Classification.ActiveRingIndices.entry middle start12 t).val =
      (start.val + t.val + ((DiskCovering.N17.Lower.Classification.ActiveRingIndices.earEdges middle start12).filter
        (fun e => e.val < t.val)).card) % G.boundary.count
    simpa only [hB, start12, ownerToTwelve, Fin.val_mk] using hformula t

namespace ActiveOuterRing

variable {G} (R : G.ActiveOuterRing)

theorem count_pos : 0 < R.count := by have := R.count_ge_six; omega

theorem outer_active (i : Fin R.count) : G.ActiveOwner (R.outer i) :=
  (R.outer_range _).mpr ⟨i, rfl⟩

theorem owner_injective : Function.Injective (G.boundary.owner ∘ R.outer) :=
  G.boundary.owner_injective.comp R.outer_injective

theorem edge_adj (i : Fin R.count) :
    VoronoiAdjacent G.centers (G.boundary.owner (R.outer i))
      (G.boundary.owner (R.outer (finRotate R.count i))) := by
  rw [R.successor]
  exact G.activeNext_adj _

theorem edge_unique_mixed_face (hB : G.boundary.count = 12) (i : Fin R.count) :
    ∃! f : G.Face, G.boundary.owner (R.outer i) ∈ f.val ∧
      G.boundary.owner (R.outer (finRotate R.count i)) ∈ f.val ∧
      ∃ v ∈ f.val, G.InnerSite v := by
  rw [R.successor]
  exact G.active_edge_unique_mixed_face hB (R.outer i) (R.outer_active i)

theorem mixed_face_outer_in_range (hB : G.boundary.count = 12)
    (f : G.Face) (hf : ∃ v ∈ f.val, G.InnerSite v)
    (a : Fin G.boundary.count) (ha : G.boundary.owner a ∈ f.val) :
    ∃ i : Fin R.count, R.outer i = a :=
  (R.outer_range a).mp (G.inner_incident_face_outer_active hB f hf a ha)

theorem mixed_BB_are_neighbors (hB : G.boundary.count = 12)
    (f : G.Face) (hf : ∃ v ∈ f.val, G.InnerSite v)
    (i j : Fin R.count) (hne : i ≠ j)
    (hi : G.boundary.owner (R.outer i) ∈ f.val)
    (hj : G.boundary.owner (R.outer j) ∈ f.val) :
    finRotate R.count i = j ∨ finRotate R.count j = i := by
  have h := G.mixed_BB_edge_active hB f hf (R.outer i) (R.outer j)
    (R.outer_injective.ne hne) hi hj
  rcases h.2.2 with h | h
  · exact Or.inl (R.outer_injective (by rw [R.successor]; exact h))
  · exact Or.inr (R.outer_injective (by rw [R.successor]; exact h))

theorem count_add_earEdges : R.count + R.earEdges.card = G.boundary.count := by
  have hcard : G.earMiddles.card ≤ G.boundary.count := by
    simpa only [Finset.card_fin] using Finset.card_le_card (Finset.subset_univ G.earMiddles)
  have hc := R.count_eq
  have he := R.earEdges_card
  omega

end ActiveOuterRing

end
end PreparedCover
end DiskCovering.N17.Lower.Classification
