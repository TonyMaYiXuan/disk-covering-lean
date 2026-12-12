module

public import DiskCovering.N29.Lower.B15.K11.CensusVertexBounds
public import DiskCovering.N29.Lower.Classification.CensusBits
meta import DiskCovering.N29.Lower.B15.K11.CensusVertexBounds
meta import DiskCovering.N29.Lower.B15.K11.CensusExhaust
meta import DiskCovering.N29.Lower.Classification.CensusBits

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits

set_option maxHeartbeats 100000
set_option maxRecDepth 4096

abbrev EdgeIndex := Fin 69

def edgeAt (i : EdgeIndex) : Face := two[i.val]?.getD ∅

theorem edgeOrder : (List.finRange 69).map edgeAt = two := by native_decide

attribute [local irreducible] two pool

private theorem edgeAt_mem (i : EdgeIndex) : edgeAt i ∈ two :=
  edgeOrder ▸ List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem edgeAt_exists {e : Face} (h : e ∈ two) : ∃ i : EdgeIndex, edgeAt i = e := by
  rw [← edgeOrder] at h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  exact ⟨i,eq⟩

theorem edgeTwo : ∀ i : EdgeIndex, (edgeAt i).card = 2 := by native_decide

private theorem pool_has_edges :
    pool.all (fun f => decide (f.powersetCard 2 ⊆ two.toFinset)) = true := by native_decide

theorem pool_edge {f e : Face} (hf : f ∈ pool) (he : e ∈ f.powersetCard 2) : e ∈ two :=
  List.mem_toFinset.mp (of_decide_eq_true (List.all_eq_true.mp pool_has_edges f hf) he)

def indices (E : Complex) : EdgeIndex → Bool := fun i => decide (edgeAt i ∈ E)
def exceeds (s : Complex) : EdgeIndex → Bool := fun i => decide (quota (edgeAt i) ≤ atEdge s (edgeAt i))
def seen (s : Complex) := pack (indices (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s))
def spent (s : Complex) := pack (exceeds s)
def shape (f : Face) := pack (indices (f.powersetCard 2))
def boundaryBits := pack (indices DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary)

private theorem incidence (s : Complex) (i : EdgeIndex) :
    edgeAt i ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s ↔ 0 < atEdge s (edgeAt i) := by
  rw [DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton,Finset.mem_biUnion,atEdge,Finset.card_pos]
  change (∃ f∈s,edgeAt i∈f.powersetCard 2) ↔ ∃ f,f ∈ s.filter (fun t => edgeAt i ⊆ t)
  simp only [Finset.mem_powersetCard,edgeTwo,and_true,Finset.mem_filter]

private theorem edgeCount_insert (s : Complex) (f e : Face) (fresh : f ∉ s) :
    atEdge (insert f s) e = atEdge s e + if e ⊆ f then 1 else 0 := by
  unfold atEdge
  rw [Finset.filter_insert]
  by_cases sub : e ⊆ f
  · have missing : f ∉ s.filter (fun t => e ⊆ t) := fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left sub, Finset.card_insert_of_notMem missing, ite_eq_left sub]
  · rw [ite_eq_right sub, ite_eq_right sub, Nat.add_zero]

theorem advance_skeleton (s : Complex) (f : Face) :
    f.powersetCard 2 ∪ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s = DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton (insert f s) := by
  simp only [DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton, Finset.biUnion_insert]

theorem advance_seen (s : Complex) (f : Face) :
    seen s ||| shape f = seen (insert f s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold seen shape
  simp only [Nat.testBit_or, bit_pack]
  by_cases bound : j < 69
  · simp only [dite_eq_left bound, indices]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    simp only [←advance_skeleton, Finset.mem_union, or_comm]
  · simp only [dite_eq_right bound, Bool.false_or]

private theorem advanceLogic (k : Nat) (rim edge : Prop) [Decidable rim] [Decidable edge] :
    ((if rim then 1 else 2) ≤ k ∨ (edge ∧ (0 < k ∨ rim))) ↔
      (if rim then 1 else 2) ≤ k+(if edge then 1 else 0) := by
  by_cases r : rim <;> by_cases e : edge <;> simp [r,e]; omega

theorem advance_spent (s : Complex) (f : Face) (fresh : f ∉ s) :
    spent s ||| (shape f &&& (seen s ||| boundaryBits)) = spent (insert f s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold spent shape seen boundaryBits
  simp only [Nat.testBit_and, Nat.testBit_or, bit_pack]
  by_cases bound : j < 69
  · simp only [dite_eq_left bound, indices, exceeds]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [incidence, Finset.mem_powersetCard, edgeCount_insert _ _ _ fresh]
    simp only [edgeTwo, and_true, quota]
    exact advanceLogic _ _ _
  · simp only [dite_eq_right bound, Bool.false_and, Bool.false_or]

abbrev FaceMask := Face × Nat
def encoded (f : Face) : FaceMask := (f,shape f)
def poolShapes := pool.map encoded

def canUse (s : Complex) (filled : Nat) (p : FaceMask) : Bool :=
  decide (p.2 &&& filled = 0) && decide (p.1 ∉ s)

def isForced (s : Complex) (visible : Nat) (p : FaceMask) : Bool :=
  decide (p.2 &&& visible = p.2) && decide (p.1 ∉ s)

private theorem canUse_eq (s : Complex) {f : Face} (hf : f ∈ pool) :
    canUse s (spent s) (encoded f) = available s f := by
  apply Bool.eq_iff_iff.mpr
  unfold available
  simp only [canUse, Bool.and_eq_true, decide_eq_true_eq, encoded, shape, spent, disjoint_iff]
  have atEdges : (∀ i : EdgeIndex, indices (f.powersetCard 2) i = true → exceeds s i = false) ↔
      ∀ e ∈ f.powersetCard 2, atEdge s e < quota e := by
    simp only [indices, exceeds, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
    exact ⟨fun h e he => by
        obtain ⟨i,eq⟩ := edgeAt_exists (pool_edge hf he)
        rw [←eq] at he ⊢
        exact h i he,
      fun h i => h (edgeAt i)⟩
  exact (and_congr atEdges (Iff.of_eq decide_eq_true_eq)).trans and_comm

theorem canUse_available (s : Complex) {f : Face} (hf : f ∈ pool) :
    canUse s (spent s) (encoded f) = available s f := canUse_eq s hf

private theorem isForced_eq (s : Complex) {f : Face} (hf : f ∈ pool) :
    isForced s (seen s) (encoded f) = join s f := by
  apply Bool.eq_iff_iff.mpr
  simp only [isForced, join, Bool.and_eq_true, decide_eq_true_eq, encoded, shape, seen, subset_iff, indices]
  have atEdges : (∀ i : EdgeIndex, edgeAt i ∈ f.powersetCard 2 → edgeAt i ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) ↔
      f.powersetCard 2 ⊆ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s := by
    exact ⟨fun e a ha => by
        obtain ⟨i,eq⟩ := edgeAt_exists (pool_edge hf ha)
        rw [←eq] at ha ⊢
        exact e i ha,
      fun h _ hi => h hi⟩
  exact (and_congr atEdges (Iff.of_eq decide_eq_true_eq)).trans and_comm

private theorem filter_encoded (p : FaceMask → Bool) (q : Face → Bool)
    (eq : ∀ f ∈ pool, p (encoded f) = q f) :
    poolShapes.filter p = (pool.filter q).map encoded := by
  unfold poolShapes
  rw [List.filter_map]
  exact congrArg (List.map encoded) (List.filter_congr eq)

def availableMasks (s : Complex) (filled : Nat) := poolShapes.filter (canUse s filled)
def forcedMasks (s : Complex) (visible : Nat) := poolShapes.filter (isForced s visible)

theorem availableMasks_eq (s : Complex) :
    availableMasks s (spent s) = (choices s).map encoded :=
  filter_encoded _ _ (fun _ hf => canUse_eq s hf)

theorem forcedMasks_eq (s : Complex) :
    forcedMasks s (seen s) = (forced s).map encoded :=
  filter_encoded _ _ (fun _ hf => isForced_eq s hf)

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
