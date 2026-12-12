module

public import DiskCovering.N29.Lower.B15.K11.CensusDense
meta import DiskCovering.N29.Lower.B15.K11.CensusDense
meta import DiskCovering.N29.Lower.B15.K11.CensusSearch

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits

private theorem distinctEdges : ∀ i j : EdgeIndex, edgeAt i = edgeAt j → i = j := by
  native_decide

private theorem poolNodup : pool.Nodup := by native_decide

theorem forcedCount (s : Complex) : (forced s).length = (forced s).toFinset.card :=
  (List.toFinset_card_of_nodup (poolNodup.filter (join s))).symm

theorem countEdges_eq (bits : Nat) (edges : Complex)
    (catalogued : ∀ e ∈ edges, e ∈ two)
    (matchBit : ∀ i : EdgeIndex, bits.testBit i.val = true ↔ edgeAt i ∈ edges) :
    (addressesFin 69 bits).length = edges.card := by
  have read : ((addressesFin 69 bits).toFinset.image edgeAt) = edges := by
    ext e
    simp only [Finset.mem_image,List.mem_toFinset,mem_addressesFin,matchBit]
    constructor
    · rintro ⟨i,hit,rfl⟩
      exact hit
    · intro hit
      obtain ⟨i,same⟩ := edgeAt_exists (catalogued e hit)
      exact ⟨i, same.symm ▸ hit,same⟩
  have noDup := (addressesFin_sorted 69 bits).imp (fun h => ne_of_lt h)
  rw [←read,Finset.card_image_of_injective _ distinctEdges,List.toFinset_card_of_nodup noDup]

theorem advanceSkeletonCount (s : Complex) (f : Face) (hf : f ∈ pool) :
    (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card + (addressesFin 69 (remainingBits (shape f) (seen s))).length =
      (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton (insert f s)).card := by
  have added := countEdges_eq (remainingBits (shape f) (seen s))
    (f.powersetCard 2 \ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) (fun _ h => pool_edge hf (Finset.mem_sdiff.mp h).1)
    (by
      intro i
      simp only [remainingBits_test,shape,seen,bit_pack_fin,indices,Bool.and_eq_true,
        ←decide_not,decide_eq_true_eq,Finset.mem_sdiff])
  rw [added,Nat.add_comm,Finset.card_sdiff_add_card,advance_skeleton]

def pushNewDepth (depth : IncidenceDepth) (fresh : List EdgeIndex) : IncidenceDepth :=
  fresh.foldl (fun current e => grow current (neighborBook.get e)) depth

theorem pushNewDepth_eq (seen : Nat) (f : Face) :
    pushNewDepth (incidenceDepth edgesFor seen) (addressesFin 69 (remainingBits (shape f) seen)) =
      incidenceDepth edgesFor (seen ||| shape f) := by
  let marks := remainingBits (shape f) seen
  have distinct := (addressesFin_sorted 69 marks).imp (fun h => ne_of_lt h)
  have fresh : ∀ e ∈ addressesFin 69 marks, seen.testBit e.val = false := by
    intro e hit
    have presentBit : (remainingBits (shape f) seen).testBit e.val = true := mem_addressesFin.mp hit
    rw [remainingBits_test, Bool.and_eq_true] at presentBit
    cases found : seen.testBit e.val with
    | false => rfl
    | true => simp [found] at presentBit
  have tail (j : Nat) (high : 69 ≤ j) : marks.testBit j = false := by
    simp only [marks,remainingBits_test,shape_tail f j high,Bool.false_and]
  have merge : seen ||| marks = seen ||| shape f := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or,Nat.testBit_or,remainingBits_test]
    cases seen.testBit j <;> cases (shape f).testBit j <;> rfl
  unfold pushNewDepth
  rw [fold_grow_eq edgesFor neighborBook neighborBook_get seen _ distinct fresh,
    addMarks_addresses seen marks 69 tail,merge]

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
