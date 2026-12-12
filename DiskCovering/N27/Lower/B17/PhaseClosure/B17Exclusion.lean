module

public import DiskCovering.N27.Lower.B17.PhaseClosure.B17ProductFinite
public import DiskCovering.N27.Lower.B17.RingArea.Bundle02
public import DiskCovering.N27.Lower.B17.RingArea.ChoiceCover
public import DiskCovering.N27.Lower.B17.RingArea.BalancedAll

@[expose] public section

namespace DiskCovering.N27.Lower.B17.PhaseClosure.B17Exclusion
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.B17.PhaseClosure.B17ProductFinite Posterior.Product.PhaseClosure.B17ProductFinite Residual.PhaseClosure.ActualFiniteNetwork
noncomputable section

private theorem closeAtIndex {tableSize indexCount : Nat} (sizeEq : tableSize = indexCount)
    (index : Fin tableSize) (wordOf : Nat → List Nat) (contextAt : Nat → Residual.PhaseClosure.ProductContext.Context)
    (contextFor : List Nat → Residual.PhaseClosure.ProductContext.Context) (omitted : List (List Nat))
    (actualWord representedWord : List Nat) (wordEq : wordOf index.val = representedWord)
    (actualEq : actualWord = representedWord)
    (contextEq : ∀ k, contextAt k = contextFor (wordOf k)) (unpaid : actualWord ∉ omitted)
    (close : ∀ i : Fin indexCount, wordOf i.val ∉ omitted →
      Residual.Posterior.Product.AtDomain 16 (contextAt i.val).domain) :
    Residual.Posterior.Product.AtDomain 16 (contextFor actualWord).domain := by
  let slot := Fin.cast sizeEq index
  have keyEq : slot.val = index.val := Fin.val_cast sizeEq index
  have sameWord : wordOf slot.val = actualWord := by
    rw [keyEq, wordEq, actualEq]
  have unpaidAt : wordOf slot.val ∉ omitted := by
    rwa [sameWord]
  have sameContext : contextAt slot.val = contextFor actualWord := by
    rw [contextEq, sameWord]
  exact (congrArg (fun c : Residual.PhaseClosure.ProductContext.Context => Residual.Posterior.Product.AtDomain 16 c.domain) sameContext).mp
    (close slot unpaidAt)

theorem third : Residual.PhaseClosure.Goals.Excluded Residual.PhaseClosure.Goals.third := by
  classical
  intro R C counts
  have h := (Residual.PhaseClosure.Goals.inParent_iff_counts C Residual.PhaseClosure.Goals.third).mpr counts
  obtain ⟨P⟩ := Residual.PhaseClosure.ActualCanonicalParent.actual_data C (Or.inr (Or.inr (Or.inl h)))
  by_cases choice : P.word ∈ RingArea.Classification.Area17.Choice.closed
  · exact RingArea.Classification.Area17.Choice.excluded P (C.ownerCycle_count.trans h.1) choice
  by_cases sector : P.word ∈ RingArea.Classification.Area17.sectorWords false
  · exact RingArea.Classification.Area17.excluded_sector_word P (C.ownerCycle_count.trans h.1) sector
  by_cases fan : P.word ∈ RingArea.Classification.Area17.sectorWords true ∧
      (∀ j<P.word.length, ∀ t<P.word.getD j 0, 1<P.word.getD j 0 →
        ∃ f : C.Face, ∀ v∈RingArea.Classification.Area17.sooLabels P j t, v∈f.val)
  · exact RingArea.Classification.Area17.excluded_pure_sector_word P (C.ownerCycle_count.trans h.1) fan.1 fan.2
  by_cases thin : P.word ∈ RingArea.Classification.Area17.ThinMounted.bank.val
  · exact RingArea.Classification.Area17.excluded P (C.ownerCycle_count.trans h.1) thin
  have hc : C.ownerCycle.count = 17 := C.ownerCycle_count.trans h.1
  have hk : P.D.size = 8 := P.D.size_eq_shell_card.trans h.2.1
  obtain ⟨core, hflip, hcore⟩ := third_core P h
  obtain ⟨qs, hq, houter⟩ := actual_pure_outer P hc core.flip hflip
  have discharged : P.word ∉ Posterior.Product.omittedWords 8 := by
    simp [Posterior.Product.omittedWords, thin, sector, choice]
  have hit := closeAtIndex eight_word_count (originalIndex P hc hk) (word 8) contextEight
    (Residual.PhaseClosure.ProductNetwork.context hs coresEight) (Posterior.Product.omittedWords 8) P.word _
    (word_original 8 (originalIndex P hc hk)) (original_word P hc hk) context_eight_eq discharged
    Posterior.Product.B17Eight.closed
  exact Residual.Posterior.Product.excludes P hc hs core.flip coresEight core_eight_checked
    core.original qs hq hcore (by simpa only [hc] using houter) hit

theorem fourth : Residual.PhaseClosure.Goals.Excluded Residual.PhaseClosure.Goals.fourth := by
  classical
  intro R C counts
  have h := (Residual.PhaseClosure.Goals.inParent_iff_counts C Residual.PhaseClosure.Goals.fourth).mpr counts
  obtain ⟨P⟩ := Residual.PhaseClosure.ActualCanonicalParent.actual_data C (Or.inr (Or.inr (Or.inr h)))
  by_cases star : P.word = RingArea.Classification.Area17.Star.word
  · exact RingArea.Classification.Area17.BalancedAll.excluded P h star
  by_cases choice : P.word ∈ RingArea.Classification.Area17.Choice.closed
  · exact RingArea.Classification.Area17.Choice.excluded P (C.ownerCycle_count.trans h.1) choice
  by_cases sector : P.word ∈ RingArea.Classification.Area17.sectorWords false
  · exact RingArea.Classification.Area17.excluded_sector_word P (C.ownerCycle_count.trans h.1) sector
  by_cases fan : P.word ∈ RingArea.Classification.Area17.sectorWords true ∧
      (∀ j<P.word.length, ∀ t<P.word.getD j 0, 1<P.word.getD j 0 →
        ∃ f : C.Face, ∀ v∈RingArea.Classification.Area17.sooLabels P j t, v∈f.val)
  · exact RingArea.Classification.Area17.excluded_pure_sector_word P (C.ownerCycle_count.trans h.1) fan.1 fan.2
  by_cases thin : P.word ∈ RingArea.Classification.Area17.ThinMounted.bank.val
  · exact RingArea.Classification.Area17.excluded P (C.ownerCycle_count.trans h.1) thin
  have hc : C.ownerCycle.count = 17 := C.ownerCycle_count.trans h.1
  have hk : P.D.size = 9 := P.D.size_eq_shell_card.trans h.2.1
  obtain ⟨core, hcore⟩ := fourth_core P h
  obtain ⟨qs, hq, houter⟩ := actual_pure_outer P hc false (Or.inl rfl)
  have discharged : P.word ∉ Posterior.Product.omittedWords 9 := by
    simp [Posterior.Product.omittedWords, thin, sector, choice, star]
  have hit := closeAtIndex nine_word_count (originalIndex P hc hk) (word 9) contextNine
    (Residual.PhaseClosure.ProductNetwork.context hs coresNine) (Posterior.Product.omittedWords 9) P.word _
    (word_original 9 (originalIndex P hc hk)) (original_word P hc hk) context_nine_eq discharged
    Posterior.Product.B17Nine.closed
  exact Residual.Posterior.Product.excludes P hc hs false coresNine core_nine_checked
    core qs hq hcore (by simpa only [hc] using houter) hit

end
end DiskCovering.N27.Lower.B17.PhaseClosure.B17Exclusion
