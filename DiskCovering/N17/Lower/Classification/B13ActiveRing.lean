module

public import DiskCovering.N17.Lower.Classification.MixedCoordinates
meta import DiskCovering.N17.Lower.Classification.MixedCoordinates
public import DiskCovering.N17.Lower.Classification.B13ActiveGeometry
meta import DiskCovering.N17.Lower.Classification.B13ActiveGeometry

@[expose] public section

/-! The complete actual B13 active owner ring.  The finite check enumerates
all thirteen labelled ear-middle subsets and all active cuts.  Its only
geometric input is the already proved true-ear and short-chord geometry.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

namespace B13ActiveRingIndices

def next (i : Fin 13) : Fin 13 := ⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩

def NoAdjacent (middle : Finset (Fin 13)) : Prop :=
  ∀ i ∈ middle, next i ∉ middle

instance (middle : Finset (Fin 13)) : Decidable (NoAdjacent middle) := by
  unfold NoAdjacent
  infer_instance

def size (middle : Finset (Fin 13)) : ℕ := 13 - middle.card

def skip (middle : Finset (Fin 13)) (i : Fin 13) : Fin 13 :=
  if next i ∈ middle then next (next i) else next i

def entryN (middle : Finset (Fin 13)) (start : Fin 13) (t : ℕ) : Fin 13 :=
  (skip middle)^[t] start

def entry (middle : Finset (Fin 13)) (start : Fin 13) (t : Fin (size middle)) : Fin 13 :=
  entryN middle start t.val

def earEdges (middle : Finset (Fin 13)) (start : Fin 13) : Finset (Fin (size middle)) :=
  Finset.univ.filter (fun i => next (entry middle start i) ∈ middle)

/-- The checked proposition is entirely finite.  In particular the
coordinate formula is checked against the same skip iteration used for
the vertex enumeration, not against a separately proposed ordering. -/
def check (middle : Finset (Fin 13)) (start : Fin 13) : Bool := decide
  (6 ≤ size middle ∧
    Function.Injective (entry middle start) ∧
    (∀ a : Fin 13, a ∉ middle ↔ ∃ t : Fin (size middle), entry middle start t = a) ∧
    (∀ t : Fin (size middle),
      entry middle start (finRotate (size middle) t) = skip middle (entry middle start t)) ∧
    (earEdges middle start).card = middle.card ∧
    (∀ t : Fin (size middle), (entry middle start t).val =
      (start.val + t.val + ((earEdges middle start).filter (fun e => e.val < t.val)).card) % 13) ∧
    entryN middle start (size middle) = start)

theorem all_checks : ∀ middle : Finset (Fin 13), NoAdjacent middle →
    ∀ start : Fin 13, start ∉ middle → check middle start = true := by
  native_decide

theorem check_sound {middle : Finset (Fin 13)} {start : Fin 13}
    (h : check middle start = true) :
    6 ≤ size middle ∧
    Function.Injective (entry middle start) ∧
    (∀ a : Fin 13, a ∉ middle ↔ ∃ t : Fin (size middle), entry middle start t = a) ∧
    (∀ t : Fin (size middle),
      entry middle start (finRotate (size middle) t) = skip middle (entry middle start t)) ∧
    (earEdges middle start).card = middle.card ∧
    (∀ t : Fin (size middle), (entry middle start t).val =
      (start.val + t.val + ((earEdges middle start).filter (fun e => e.val < t.val)).card) % 13) ∧
    entryN middle start (size middle) = start := of_decide_eq_true h

end B13ActiveRingIndices

namespace PreparedCover
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical

noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

def ownerOfThirteen (hB : G.boundary.count = 13) (i : Fin 13) : Fin G.boundary.count :=
  ⟨i.val, by simpa only [hB] using i.isLt⟩

def ownerToThirteen (hB : G.boundary.count = 13) (i : Fin G.boundary.count) : Fin 13 :=
  ⟨i.val, by simpa only [hB] using i.isLt⟩

@[simp] theorem ownerOfToThirteen (hB : G.boundary.count = 13) (i : Fin G.boundary.count) :
    G.ownerOfThirteen hB (G.ownerToThirteen hB i) = i := Fin.ext rfl

@[simp] theorem ownerToOfThirteen (hB : G.boundary.count = 13) (i : Fin 13) :
    G.ownerToThirteen hB (G.ownerOfThirteen hB i) = i := Fin.ext rfl

theorem ownerOfThirteen_injective (hB : G.boundary.count = 13) :
    Function.Injective (G.ownerOfThirteen hB) := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin G.boundary.count => i.val) h)

theorem ownerOfThirteen_next (hB : G.boundary.count = 13) (i : Fin 13) :
    G.ownerOfThirteen hB (DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.next i) = G.next (G.ownerOfThirteen hB i) := by
  apply Fin.ext
  change (i.val + 1) % 13 = (i.val + 1) % G.boundary.count
  rw [hB]

def thirteenEarMiddles (hB : G.boundary.count = 13) : Finset (Fin 13) :=
  Finset.univ.filter (fun i => G.EarMiddle (G.ownerOfThirteen hB i))

@[simp] theorem mem_thirteenEarMiddles (hB : G.boundary.count = 13) (i : Fin 13) :
    i ∈ G.thirteenEarMiddles hB ↔ G.EarMiddle (G.ownerOfThirteen hB i) := by
  simp only [thirteenEarMiddles, Finset.mem_filter, Finset.mem_univ, true_and]

theorem thirteenEarMiddles_noAdjacent (hB : G.boundary.count = 13) :
    DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.NoAdjacent (G.thirteenEarMiddles hB) := by
  intro i hi hn
  have hm := (G.mem_thirteenEarMiddles hB i).mp hi
  have hmnext := (G.mem_thirteenEarMiddles hB (DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.next i)).mp hn
  rw [G.ownerOfThirteen_next] at hmnext
  exact G.thirteen_earMiddles_not_adjacent hB _ hm hmnext

theorem thirteenEarMiddles_card (hB : G.boundary.count = 13) :
    (G.thirteenEarMiddles hB).card = G.earMiddles.card := by
  have himage : (G.thirteenEarMiddles hB).image (G.ownerOfThirteen hB) = G.earMiddles := by
    ext a
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_thirteenEarMiddles hB i).mp hi⟩
    · intro ha
      refine Finset.mem_image.mpr ⟨G.ownerToThirteen hB a, ?_, G.ownerOfToThirteen hB a⟩
      rw [G.mem_thirteenEarMiddles, G.ownerOfToThirteen]
      exact (Finset.mem_filter.mp ha).2
  have hc := Finset.card_image_of_injective (G.thirteenEarMiddles hB) (G.ownerOfThirteen_injective hB)
  rw [himage] at hc
  exact hc.symm

theorem thirteen_skip_semantics (hB : G.boundary.count = 13) (i : Fin 13) :
    G.ownerOfThirteen hB (DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.skip (G.thirteenEarMiddles hB) i) =
      G.activeNext (G.ownerOfThirteen hB i) := by
  have he : DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.next i ∈ G.thirteenEarMiddles hB ↔ G.IsEar (G.ownerOfThirteen hB i) := by
    rw [G.mem_thirteenEarMiddles, G.ownerOfThirteen_next, G.earMiddle_next_iff]
  by_cases hi : G.IsEar (G.ownerOfThirteen hB i)
  · simp only [DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.skip, he.mpr hi, ite_true, activeNext, hi,
      G.ownerOfThirteen_next]
  · have hn : DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.next i ∉ G.thirteenEarMiddles hB := fun h => hi (he.mp h)
    simp only [DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.skip, hn, ite_false, activeNext, hi,
      G.ownerOfThirteen_next]

/-- Construct the actual active ring with any specified active owner as
cut.  No rotation symmetry of the competitor is invoked: all original
owner labels are retained by `owner_formula`. -/
def activeOuterRingThirteen (hB : G.boundary.count = 13)
    (start : Fin G.boundary.count) (hstart : G.ActiveOwner start) : G.ActiveOuterRing := by
  let middle := G.thirteenEarMiddles hB
  let start13 := G.ownerToThirteen hB start
  have hactive : start13 ∉ middle := by
    intro h
    have hm := (G.mem_thirteenEarMiddles hB start13).mp h
    rw [G.ownerOfToThirteen] at hm
    exact hstart hm
  have hcheck := DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.all_checks middle (G.thirteenEarMiddles_noAdjacent hB) start13 hactive
  obtain ⟨hsize, hinj, hrange, hnext, hearCard, hformula, hperiod⟩ :=
    DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.check_sound hcheck
  refine {
    count := DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.size middle
    count_ge_six := hsize
    count_eq := ?_
    start := start
    outer := fun i => G.ownerOfThirteen hB (DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.entry middle start13 i)
    outer_injective := (G.ownerOfThirteen_injective hB).comp hinj
    outer_range := ?_
    first := ?_
    successor := ?_
    earEdges := DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.earEdges middle start13
    earEdges_iff := ?_
    earEdges_card := ?_
    owner_formula := ?_ }
  · dsimp only [DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.size]
    rw [G.thirteenEarMiddles_card]
    exact congrArg (fun n => n - G.earMiddles.card) hB.symm
  · intro a
    constructor
    · intro ha
      have hn : G.ownerToThirteen hB a ∉ middle := by
        intro h
        have hm := (G.mem_thirteenEarMiddles hB _).mp h
        rw [G.ownerOfToThirteen] at hm
        exact ha hm
      obtain ⟨t, ht⟩ := (hrange _).mp hn
      exact ⟨t, by rw [ht, G.ownerOfToThirteen]⟩
    · rintro ⟨t, rfl⟩ hm
      have hnot : DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.entry middle start13 t ∉ middle :=
        (hrange _).mpr ⟨t, rfl⟩
      exact hnot ((G.mem_thirteenEarMiddles hB _).mpr hm)
  · change G.ownerOfThirteen hB (DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.entryN middle start13 0) = start
    simpa only [DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.entryN, Function.iterate_zero, id_eq] using G.ownerOfToThirteen hB start
  · intro t
    rw [hnext, G.thirteen_skip_semantics]
  · intro t
    simp only [DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.earEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [G.mem_thirteenEarMiddles, G.ownerOfThirteen_next, G.earMiddle_next_iff]
  · exact hearCard.trans (G.thirteenEarMiddles_card hB)
  · intro t
    change (DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.entry middle start13 t).val =
      (start.val + t.val + ((DiskCovering.N17.Lower.Classification.B13ActiveRingIndices.earEdges middle start13).filter
        (fun e => e.val < t.val)).card) % G.boundary.count
    simpa only [hB, start13, ownerToThirteen, Fin.val_mk] using hformula t

namespace ActiveOuterRing
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {G} (R : G.ActiveOuterRing)

/-- The thirteen-owner counterpart of the B12 geometric ring adapter;
all edge and face statements concern the original arbitrary cover. -/
def toRingDataThirteen (hB : G.boundary.count=13) : G.OuterRingData where
  count := R.count
  count_ge_three := by have := R.count_ge_six; omega
  site := G.boundary.owner ∘ R.outer
  site_injective := R.owner_injective
  outer := fun i => G.outer_owner_not_inner (R.outer i)
  range := by
    intro f b hb hout
    have hboundary : b∈unitBoundaryCells G.centers := by
      simpa only [InnerSite,not_not] using hout
    obtain ⟨a,ha⟩ := (G.boundary.owner_range b).mp hboundary
    have hactive := G.thirteen_inner_incident_face_outer_active hB f.val f.property.1 a
      (by simpa only [ha] using hb)
    obtain ⟨i,hi⟩ := (R.outer_range a).mp hactive
    exact ⟨i,by simp only [Function.comp_apply,hi,ha]⟩
  pair_adjacent := by
    intro f i j hij hi hj
    have h := G.thirteen_mixed_BB_edge_active hB f.val f.property.1 (R.outer i) (R.outer j)
      (R.outer_injective.ne hij) hi hj
    rcases h.2.2 with h | h
    · exact Or.inl (R.outer_injective (by rw [R.successor]; exact h))
    · exact Or.inr (R.outer_injective (by rw [R.successor]; exact h))
  edge_unique := by
    intro i
    obtain ⟨f,⟨hi,hj,v,hv,hvin⟩,hu⟩ :=
      G.thirteen_active_edge_unique_mixed_face hB (R.outer i) (R.outer_active i)
    let mf : G.MixedFace := ⟨f,⟨v,hv,hvin⟩,
      ⟨G.boundary.owner (R.outer i),hi,G.outer_owner_not_inner (R.outer i)⟩⟩
    have hj' : G.boundary.owner (R.outer (finRotate R.count i)) ∈ f.val := by
      rw [R.successor]
      exact hj
    refine ⟨mf,⟨hi,hj'⟩,?_⟩
    intro g hg
    apply Subtype.ext
    have hg' : G.boundary.owner (G.activeNext (R.outer i)) ∈ g.val.val := by
      rw [← R.successor]
      exact hg.2
    exact hu g.val ⟨hg.1,hg',g.property.1⟩

end ActiveOuterRing

end
end PreparedCover
end DiskCovering.N17.Lower.Classification
