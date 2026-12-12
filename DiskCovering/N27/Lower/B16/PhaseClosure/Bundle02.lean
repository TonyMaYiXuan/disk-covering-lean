module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle03
public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle02

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16FirstExclusion

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi Posterior.Product Residual.Posterior.Product

noncomputable section

private theorem word_original (shells : Nat) (i : Fin (Classification.SupportWordData.table 16 shells).size) :
    Posterior.Product.B16Context.word shells i.val = List.ofFn (Classification.SupportWordCensus.sourceWord 16 shells i) := by
  simp only [Posterior.Product.B16Context.word, dite_eq_left i.isLt]

private theorem closeFromFrontier (frontier : Array Nat) (t : Fin frontier.size)
    (wordOf : Nat → List Nat) (contextAt : Nat → Residual.PhaseClosure.ProductContext.Context)
    (contextFor : List Nat → Residual.PhaseClosure.ProductContext.Context) (paidWords : List (List Nat))
    (originalKey frameKey : Nat) (actualWord representedWord : List Nat)
    (frontierEq : frontier[t.val] = frameKey) (keyEq : originalKey = frameKey)
    (wordEq : wordOf originalKey = representedWord) (actualEq : actualWord = representedWord)
    (contextEq : ∀ k, contextAt k = contextFor (wordOf k)) (unpaid : actualWord ∉ paidWords)
    (close : ∀ i : Fin frontier.size, wordOf frontier[i.val] ∉ paidWords →
      AtDomain 15 (contextAt frontier[i.val]).domain) :
    AtDomain 15 (contextFor actualWord).domain := by
  have sameWord : wordOf frontier[t.val] = actualWord := by
    rw [frontierEq, ← keyEq, wordEq, actualEq]
  have unpaidAt : wordOf frontier[t.val] ∉ paidWords := by
    rwa [sameWord]
  have sameContext : contextAt frontier[t.val] = contextFor actualWord := by
    rw [contextEq, sameWord]
  exact (congrArg (fun c : Residual.PhaseClosure.ProductContext.Context => AtDomain 15 c.domain) sameContext).mp
    (close t unpaidAt)

theorem excluded : Residual.PhaseClosure.Goals.Excluded Residual.PhaseClosure.Goals.first := by
  intro R C hcounts
  have h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.first := (Residual.PhaseClosure.Goals.inParent_iff_counts C Residual.PhaseClosure.Goals.first).mpr hcounts
  obtain ⟨P⟩ := Residual.PhaseClosure.ActualCanonicalParent.actual_data C (Or.inl h)
  have hc : C.ownerCycle.count=16 := C.ownerCycle_count.trans h.1
  have hk : P.D.size=9 := P.D.size_eq_shell_card.trans h.2.1
  obtain ⟨t, ht⟩ := (ActualCanonicalParent.Data.first_word_frontier P) h
  by_cases inArea : P.word ∈ Posterior.Product.B16FirstArea.paid.val
  · exact Posterior.Product.B16FirstArea.paid.property P.word inArea P h.1 rfl
  have closed := closeFromFrontier DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family.remaining t
    (Posterior.Product.B16Context.word 9) Posterior.Product.B16Context.firstContext (Residual.PhaseClosure.ProductNetwork.context Posterior.Product.B16Context.hs Posterior.Product.B16Context.first)
    Posterior.Product.B16FirstArea.paid.val (Residual.PhaseClosure.ActualFiniteNetwork.originalIndex P hc hk).val P.A.f.index.val P.word _
    ht (Residual.PhaseClosure.ActualFiniteNetwork.originalIndex_value P hc hk)
    (word_original 9 (Residual.PhaseClosure.ActualFiniteNetwork.originalIndex P hc hk))
    (Residual.PhaseClosure.ActualFiniteNetwork.original_word P hc hk) Posterior.Product.B16Context.first_eq inArea Posterior.Product.B16First.closed
  have hall := Posterior.Product.B16Context.all_cores Posterior.Product.B16Context.first Posterior.Product.CoreB16First.each
  obtain ⟨core,hflip,hcore⟩ := Residual.PhaseClosure.ActualFiniteNetwork.first_core P h
  obtain ⟨qs,hq,houter⟩ := Residual.PhaseClosure.ActualFiniteNetwork.actual_pure_outer P hc core.flip hflip
  by_cases paid : Posterior.Product.B16Sparse.Paid Posterior.Product.B16SparseRings.entries
      (Posterior.Product.B16Sparse.chosen Posterior.Product.B16Context.hs Posterior.Product.B16Context.first P.word core.original qs hq)
  · exact Posterior.Product.B16Sparse.chosen_excludes P hc Posterior.Product.B16Context.hs core.flip Posterior.Product.B16Context.first hall core.original qs hq hcore
      (by simpa only [hc] using houter) Posterior.Product.B16SparseRings.entries paid
  exact Residual.Posterior.Product.excludes P hc Posterior.Product.B16Context.hs core.flip Posterior.Product.B16Context.first hall core.original qs hq hcore
    (by simpa only [hc] using houter) closed

end

end DiskCovering.N27.Lower.B16.PhaseClosure.B16FirstExclusion
end

section
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16SecondExclusion

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi Posterior.Product Residual.Posterior.Product

noncomputable section

private theorem word_original (shells : Nat) (i : Fin (Classification.SupportWordData.table 16 shells).size) :
    Posterior.Product.B16Context.word shells i.val = List.ofFn (Classification.SupportWordCensus.sourceWord 16 shells i) := by
  simp only [Posterior.Product.B16Context.word, dite_eq_left i.isLt]

private theorem closeFromFrontier (frontier : Array Nat) (t : Fin frontier.size)
    (wordOf : Nat → List Nat) (contextAt : Nat → Residual.PhaseClosure.ProductContext.Context)
    (contextFor : List Nat → Residual.PhaseClosure.ProductContext.Context) (paidWords : List (List Nat))
    (originalKey frameKey : Nat) (actualWord representedWord : List Nat)
    (frontierEq : frontier[t.val] = frameKey) (keyEq : originalKey = frameKey)
    (wordEq : wordOf originalKey = representedWord) (actualEq : actualWord = representedWord)
    (contextEq : ∀ k, contextAt k = contextFor (wordOf k)) (unpaid : actualWord ∉ paidWords)
    (close : ∀ i : Fin frontier.size, wordOf frontier[i.val] ∉ paidWords →
      AtDomain 15 (contextAt frontier[i.val]).domain) :
    AtDomain 15 (contextFor actualWord).domain := by
  have sameWord : wordOf frontier[t.val] = actualWord := by
    rw [frontierEq, ← keyEq, wordEq, actualEq]
  have unpaidAt : wordOf frontier[t.val] ∉ paidWords := by
    rwa [sameWord]
  have sameContext : contextAt frontier[t.val] = contextFor actualWord := by
    rw [contextEq, sameWord]
  exact (congrArg (fun c : Residual.PhaseClosure.ProductContext.Context => AtDomain 15 c.domain) sameContext).mp
    (close t unpaidAt)

theorem excluded : Residual.PhaseClosure.Goals.Excluded Residual.PhaseClosure.Goals.second := by
  intro R C hcounts
  have h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.second := (Residual.PhaseClosure.Goals.inParent_iff_counts C Residual.PhaseClosure.Goals.second).mpr hcounts
  obtain ⟨P⟩ := Residual.PhaseClosure.ActualCanonicalParent.actual_data C (Or.inr (Or.inl h))
  have hc : C.ownerCycle.count=16 := C.ownerCycle_count.trans h.1
  have hk : P.D.size=10 := P.D.size_eq_shell_card.trans h.2.1
  obtain ⟨t, ht⟩ := (ActualCanonicalParent.Data.second_word_frontier P) h
  by_cases inArea : P.word ∈ Posterior.Product.B16SecondArea.paid.val
  · exact Posterior.Product.B16SecondArea.paid.property P.word inArea P h.1 rfl
  have closed := closeFromFrontier DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family.remaining t
    (Posterior.Product.B16Context.word 10) Posterior.Product.B16Context.secondContext (Residual.PhaseClosure.ProductNetwork.context Posterior.Product.B16Context.hs Posterior.Product.B16Context.second)
    Posterior.Product.B16SecondArea.paid.val (Residual.PhaseClosure.ActualFiniteNetwork.originalIndex P hc hk).val P.A.f.index.val P.word _
    ht (Residual.PhaseClosure.ActualFiniteNetwork.originalIndex_value P hc hk)
    (word_original 10 (Residual.PhaseClosure.ActualFiniteNetwork.originalIndex P hc hk))
    (Residual.PhaseClosure.ActualFiniteNetwork.original_word P hc hk) Posterior.Product.B16Context.second_eq inArea Posterior.Product.B16Second.closed
  have hall := Posterior.Product.B16Context.all_cores Posterior.Product.B16Context.second Posterior.Product.CoreB16Second.each
  obtain ⟨core,hcore⟩ := Residual.PhaseClosure.ActualFiniteNetwork.second_core P h
  obtain ⟨qs,hq,houter⟩ := Residual.PhaseClosure.ActualFiniteNetwork.actual_pure_outer P hc false (Or.inl rfl)
  by_cases paid : Posterior.Product.B16Sparse.Paid Posterior.Product.B16SparseRings.entries
      (Posterior.Product.B16Sparse.chosen Posterior.Product.B16Context.hs Posterior.Product.B16Context.second P.word core qs hq)
  · exact Posterior.Product.B16Sparse.chosen_excludes P hc Posterior.Product.B16Context.hs false Posterior.Product.B16Context.second hall core qs hq hcore
      (by simpa only [hc] using houter) Posterior.Product.B16SparseRings.entries paid
  exact Residual.Posterior.Product.excludes P hc Posterior.Product.B16Context.hs false Posterior.Product.B16Context.second hall core qs hq hcore
    (by simpa only [hc] using houter) closed

end

end DiskCovering.N27.Lower.B16.PhaseClosure.B16SecondExclusion
end
