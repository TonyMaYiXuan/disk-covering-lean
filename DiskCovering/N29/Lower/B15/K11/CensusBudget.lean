module

public import DiskCovering.N29.Lower.B15.K11.CensusCountCache
meta import DiskCovering.N29.Lower.B15.K11.CensusCountCache
meta import DiskCovering.N29.Lower.B15.K11.CensusSearch

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits

set_option maxRecDepth 4096
set_option maxHeartbeats 50000

attribute [local irreducible] pool two

theorem branch_entry (s : Complex) {f : Face} (h : f ∈ branches s) : f ∈ pool ∧ f ∉ s := by
  unfold branches branchesFromHead at h
  dsimp only at h
  cases head : (forced s).head? with
  | some g =>
    simp only [head] at h
    split at h
    · have same : f = g := List.mem_singleton.mp h
      subst g
      have selected : f ∈ forced s := List.mem_of_mem_head? (head ▸ rfl)
      exact ⟨(List.mem_filter.mp selected).1, (of_decide_eq_true (List.mem_filter.mp selected).2).1⟩
    · simp at h
  | none =>
    simp only [head] at h
    have belong : f ∈ choices s := by
      generalize he : shortfalls s = es at h
      have keep (l : List Face) (hl : l ⊆ choices s) :
          ∀ es : List Face, minimumBranch l
            (es.map fun e => (choices s).filter (fun t => decide (e ⊆ t))) ⊆ choices s := by
        intro es
        induction es generalizing l with
        | nil => exact hl
        | cons e es ih =>
          simp only [minimumBranch, List.map_cons, List.foldl_cons]
          split
          · exact ih _ List.filter_sublist.subset
          · exact ih _ hl
      exact keep _ (fun _ hi => hi) es h
    have pass := (List.mem_filter.mp belong).2
    exact ⟨(List.mem_filter.mp belong).1, of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1⟩

def innerFace : Face := {11,12,13}

private theorem innerIndex : (encodedAt (165 : FaceIndex)).1 = innerFace := by native_decide

def innerBonus (picked : Nat) : Nat := if picked.testBit 165 then 0 else 1

theorem innerBonus_eq (s : Complex) :
    innerBonus (selected s) = if innerFace ∈ s then 0 else 1 := by
  change (if (selected s).testBit (165 : FaceIndex).val then _ else _) = _
  simp only [selected,bit_pack_fin,innerIndex,decide_eq_true_eq]

def degreeDeficit (d : Vector Nat 3) : Nat :=
  (5-d.get 0)+(5-d.get 1)+(5-d.get 2)

def degreeIncidence (f : Face) : Nat :=
  (if interiorSite 0 ∈ f then 1 else 0) +
  (if interiorSite 1 ∈ f then 1 else 0) +
  (if interiorSite 2 ∈ f then 1 else 0)

private theorem degreeDrop (s : Complex) (f : Face) (fresh : f ∉ s) :
    degreeDeficit (vertexCounts s) ≤
      degreeDeficit (vertexCounts (insert f s)) + degreeIncidence f := by
  rw [←vertexCounts_insert s f fresh]
  have countAt (d : Vector Nat 3) (i : Fin 3) :
      (addVertexCounts d f).get i = d.get i + if interiorSite i ∈ f then 1 else 0 := by
    simp only [addVertexCounts,Vector.get,Vector.ofFn,Array.getElem_ofFn]
    rfl
  simp only [degreeDeficit,degreeIncidence,countAt]
  omega

def rimMissing (s : Complex) := (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary \ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card

def rimIncidence (f : Face) := (f.powersetCard 2 ∩ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary).card

def addedRimEdges (s : Complex) (f : Face) :=
  (f.powersetCard 2 ∩ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary) \ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s

theorem remainingRim (s : Complex) (f : Face) :
    rimMissing s = rimMissing (insert f s) + (addedRimEdges s f).card := by
  have subset : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary \ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton (insert f s) ⊆
      DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary \ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s := by
    intro e h
    rw [←advance_skeleton] at h
    simp only [Finset.mem_sdiff,Finset.mem_union] at h ⊢
    exact ⟨h.1,fun old => h.2 (Or.inr old)⟩
  have removed : (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary \ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) \
      (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary \ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton (insert f s)) = addedRimEdges s f := by
    ext e
    simp only [Finset.mem_sdiff,addedRimEdges,Finset.mem_inter,←advance_skeleton,Finset.mem_union]
    tauto
  have totals := Finset.card_sdiff_add_card_eq_card subset
  rw [removed] at totals
  exact totals.symm.trans (Nat.add_comm _ _)

def freshRimCount (visible marks : Nat) : Nat :=
  countBits (remainingBits marks visible &&& boundaryBits)

theorem advanceRimMissing (s : Complex) (f : Face) (hf : f ∈ pool) :
    rimMissing s - freshRimCount (seen s) (shape f) = rimMissing (insert f s) := by
  have high (j : Nat) (large : 69 ≤ j) :
      (remainingBits (shape f) (seen s) &&& boundaryBits).testBit j = false := by
    simp only [Nat.testBit_and,boundaryBits,bit_pack,dite_eq_right (not_lt_of_ge large),Bool.and_false]
  have count : freshRimCount (seen s) (shape f) = (addedRimEdges s f).card := by
    unfold freshRimCount
    rw [countBits_eq_fin 69 _ high]
    apply countEdges_eq
    · intro e hit
      exact pool_edge hf (Finset.mem_inter.mp (Finset.mem_sdiff.mp hit).1).1
    · intro i
      simp only [Nat.testBit_and,remainingBits_test,shape,seen,boundaryBits,bit_pack_fin,indices,
        Bool.and_eq_true,←decide_not,decide_eq_true_eq,addedRimEdges,Finset.mem_sdiff,Finset.mem_inter]
      tauto
  rw [count,remainingRim s f]
  omega

private theorem incidenceBound : pool.all (fun f =>
    decide (degreeIncidence f + rimIncidence f ≤ 2 + (if f = innerFace then 1 else 0))) = true := by
  native_decide

def withinBudget (degree : Vector Nat 3) (missing picked remaining : Nat) : Prop :=
  degreeDeficit degree + missing ≤ 2*remaining + innerBonus picked

instance (degree : Vector Nat 3) (missing picked remaining : Nat) :
    Decidable (withinBudget degree missing picked remaining) := by
  unfold withinBudget
  infer_instance

private theorem budgetStep (s : Complex) (f : Face) (hf : f ∈ pool) (fresh : f ∉ s)
    (n : Nat) (next : withinBudget (vertexCounts (insert f s)) (rimMissing (insert f s))
      (selected (insert f s)) n) :
    withinBudget (vertexCounts s) (rimMissing s) (selected s) (n+1) := by
  have faces := of_decide_eq_true (List.all_eq_true.mp incidenceBound f hf)
  have edgeLimit : (addedRimEdges s f).card ≤ rimIncidence f := Finset.card_le_card Finset.sdiff_subset
  have drops := degreeDrop s f fresh
  have remaining := remainingRim s f
  unfold withinBudget at next ⊢
  rw [innerBonus_eq] at next ⊢
  by_cases allInner : f = innerFace
  · subst f
    simp only [Finset.mem_insert_self,ite_true,ite_eq_right fresh] at next faces ⊢
    omega
  · have other : innerFace ≠ f := Ne.symm allInner
    simp only [Finset.mem_insert,other,false_or,ite_eq_right allInner] at next faces
    omega

private theorem budgetOfRequired (s : Complex) (good : required s) :
    withinBudget (vertexCounts s) (rimMissing s) (selected s) 0 := by
  have boundary : rimMissing s = 0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr good.2.2.2.1)
  have lower (i : Fin 3) : 5 ≤ atVertex s (interiorSite i) :=
    (good.2.2.2.2.2.2 (interiorSite i) (by change 11 ≤ 11+i.val; omega)).1
  simp only [withinBudget,degreeDeficit,vertexCounts,Vector.get,Vector.ofFn,Array.getElem_ofFn]
  change (5-atVertex s (interiorSite 0)) + (5-atVertex s (interiorSite 1)) +
    (5-atVertex s (interiorSite 2)) + rimMissing s ≤ _
  have zeroes (i : Fin 3) : 5-atVertex s (interiorSite i) = 0 := Nat.sub_eq_zero_of_le (lower i)
  simp [zeroes,boundary]

theorem search_of_budget_shortfall (s : Complex) (remaining : Nat)
    (short : ¬withinBudget (vertexCounts s) (rimMissing s) (selected s) remaining) :
    search s remaining = true := by
  induction remaining generalizing s with
  | zero =>
    have invalid : ¬required s := fun good => short (budgetOfRequired s good)
    simp [search,invalid]
  | succ n ih =>
    rw [search]
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro f member
    have entry := branch_entry s member
    exact ih (insert f s) (fun next => short (budgetStep s f entry.1 entry.2 n next))

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
