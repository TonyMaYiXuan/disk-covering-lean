module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SparseRings
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.B16FirstExclusion

open Classification UnitDiskVoronoi Posterior.Product

noncomputable section

private theorem word_original (shells : Nat) (i : Fin (SupportWordData.table 16 shells).size) :
    B16Context.word shells i.val = List.ofFn (SupportWordCensus.sourceWord 16 shells i) := by
  simp only [B16Context.word, dite_eq_left i.isLt]

private theorem closeFromFrontier (frontier : Array Nat) (t : Fin frontier.size)
    (wordOf : Nat → List Nat) (contextAt : Nat → ProductContext.Context)
    (contextFor : List Nat → ProductContext.Context) (paidWords : List (List Nat))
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
  exact (congrArg (fun c : ProductContext.Context => AtDomain 15 c.domain) sameContext).mp
    (close t unpaidAt)

theorem excluded : Goals.Excluded Goals.first := by
  intro R C hcounts
  have h : Goals.InParent C Goals.first := (Goals.inParent_iff_counts C Goals.first).mpr hcounts
  obtain ⟨P⟩ := ActualCanonicalParent.actual_data C (Or.inl h)
  have hc : C.ownerCycle.count=16 := C.ownerCycle_count.trans h.1
  have hk : P.D.size=9 := P.D.size_eq_shell_card.trans h.2.1
  obtain ⟨t, ht⟩ := P.first_word_frontier h
  by_cases inArea : P.word ∈ B16FirstArea.paid.val
  · exact B16FirstArea.paid.property P.word inArea P h.1 rfl
  have closed := closeFromFrontier B16WordFarkasNine.family.remaining t
    (B16Context.word 9) B16Context.firstContext (ProductNetwork.context B16Context.hs B16Context.first)
    B16FirstArea.paid.val (ActualFiniteNetwork.originalIndex P hc hk).val P.A.f.index.val P.word _
    ht (ActualFiniteNetwork.originalIndex_value P hc hk)
    (word_original 9 (ActualFiniteNetwork.originalIndex P hc hk))
    (ActualFiniteNetwork.original_word P hc hk) B16Context.first_eq inArea B16First.closed
  have hall := B16Context.all_cores B16Context.first CoreB16First.each
  obtain ⟨core,hflip,hcore⟩ := ActualFiniteNetwork.first_core P h
  obtain ⟨qs,hq,houter⟩ := ActualFiniteNetwork.actual_pure_outer P hc core.flip hflip
  by_cases paid : B16Sparse.Paid B16SparseRings.entries
      (B16Sparse.chosen B16Context.hs B16Context.first P.word core.original qs hq)
  · exact B16Sparse.chosen_excludes P hc B16Context.hs core.flip B16Context.first hall core.original qs hq hcore
      (by simpa only [hc] using houter) B16SparseRings.entries paid
  exact Posterior.Product.excludes P hc B16Context.hs core.flip B16Context.first hall core.original qs hq hcore
    (by simpa only [hc] using houter) closed

end

end DiskCovering.N27.PhaseClosure.B16FirstExclusion
