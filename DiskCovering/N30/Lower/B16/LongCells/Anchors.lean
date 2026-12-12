module

public import DiskCovering.N30.Lower.B16.LongCells.CollapsedRuns
public import DiskCovering.N30.Lower.Classification.OwnerOpening.Labels

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open B15.PositiveCells
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

theorem distinct_pins (hb : M.diagram.B=16) (hn : M.count≤30) : Function.Injective (scaled M).q := by
  intro i j eq
  rcases LimitPins.neighbors_only M hb eq with same|⟨_,ic⟩|⟨_,jc⟩
  · exact same
  · exact (Classification.OwnerOpening.separated M hb hn i (Finset.mem_filter.mp ic).2).elim
  · exact (Classification.OwnerOpening.separated M hb hn j (Finset.mem_filter.mp jc).2).elim

structure Anchors (w : Leg (original M).val→ℝ) : Prop where
  injective : Function.Injective (scaled M).q
  runs : RunBudget M w
  ten : 10≤(tightPins M).card
  outside : ∀ j,j∉(originalRuns M w).biUnion (runInterior M) → j∈tightPins M
  short_only : originalRuns M w=∅ → tightPins M=Finset.univ

/-- At the original minimum all sixteen switches are distinct. Every switch
outside the at most two long intervals has two rods at exactly the same radius. -/
theorem minimum_anchors (hb : M.diagram.B=16) (hn : M.count≤30) :
    ∃ w,ReactionSum.Gaps M w ∧ Anchors M w := by
  obtain ⟨w,S,B,out⟩:=original_cases M hb
  have inj:=distinct_pins M hb hn
  have ten : 10≤(tightPins M).card:=by
    rcases out with yes|⟨_,j,collapse,_,_⟩
    · exact yes
    · exact (Classification.OwnerOpening.separated M hb hn j (Finset.mem_filter.mp collapse).2).elim
  have subset:=unpaid_subset M S (fun i _=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h=>inj h⟩)
  have full (j) (miss : j∉(originalRuns M w).biUnion (runInterior M)) : j∈tightPins M:=by
    by_contra no
    exact miss (subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩))
  refine ⟨w,S,inj,B,ten,full,?_⟩
  intro empty
  exact Finset.eq_univ_of_forall (fun i=>full i (by simp [empty]))

end
end DiskCovering.N30.Lower.B16.LongCells
