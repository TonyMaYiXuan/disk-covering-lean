module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.B16WordFarkas
public import DiskCovering.N27.Lower.B16.PhaseClosure.ActualSupportReduction

@[expose] public section

/-! A complete route from every original inherited-source survivor either
to an original actual path-cycle contradiction or to an original frontier
word. The actual canonical choice and its whole physical map are kept. -/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasReduction

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N27.Lower.Residual Elimination.Residual Residual.PhaseClosure.SourceGraphTransport
open Residual.PhaseClosure.B16WordFarkas
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Family (k : ℕ) where
  count : ℕ
  row : Fin count → Residual.PhaseClosure.B16WordFarkas.Row
  remaining : Array ℕ
  route : Array ℕ

def Family.routeCheck {k : ℕ} (f : Family k)
    (j : Fin (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k).size) : Bool :=
  let original := (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k)[j.val]
  if ho : original < (Classification.SupportWordData.table 16 k).size then
    if hj : j.val < f.route.size then
      let answer := f.route[j.val]
      if hr : answer < f.count then
        decide ((f.row ⟨answer,hr⟩).word =
          List.ofFn (Classification.SupportWordCensus.sourceWord 16 k ⟨original,ho⟩))
      else if ht : answer-f.count < f.remaining.size then
        decide (f.remaining[answer-f.count] = original)
      else false
    else false
  else false

def Family.check {k : ℕ} (f : Family k) : Bool :=
  (List.finRange f.count).all (fun i => (f.row i).check) &&
    (List.finRange (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k).size).all f.routeCheck

theorem Family.rows_checked {k : ℕ} (f : Family k) (hc : f.check = true)
    (i : Fin f.count) : (f.row i).check = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 i (List.mem_finRange i)

theorem Family.route_sound {k : ℕ} (f : Family k) (hc : f.check = true)
    (j : Fin (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k).size)
    (i : Fin (Classification.SupportWordData.table 16 k).size)
    (hi : (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k)[j.val] = i.val) :
    (∃ t : Fin f.remaining.size, f.remaining[t.val] = i.val) ∨
      ∃ r : Fin f.count, (f.row r).word = List.ofFn (Classification.SupportWordCensus.sourceWord 16 k i) := by
  have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 j (List.mem_finRange j)
  have ho : (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k)[j.val] <
      (Classification.SupportWordData.table 16 k).size := by rw [hi]; exact i.isLt
  unfold Family.routeCheck at hrow
  rw [dite_eq_left ho] at hrow
  by_cases hj : j.val < f.route.size
  · rw [dite_eq_left hj] at hrow
    let answer := f.route[j.val]'hj
    change (if hr : answer < f.count then
      decide ((f.row ⟨answer,hr⟩).word = List.ofFn (Classification.SupportWordCensus.sourceWord 16 k
        ⟨(DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k)[j.val],ho⟩))
      else if ht : answer-f.count < f.remaining.size then
        decide (f.remaining[answer-f.count] = (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k)[j.val])
      else false) = true at hrow
    by_cases hr : answer < f.count
    · rw [dite_eq_left hr] at hrow
      have he : (⟨(DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining k)[j.val],ho⟩ :
          Fin (Classification.SupportWordData.table 16 k).size) = i := Fin.ext hi
      exact Or.inr ⟨⟨answer,hr⟩,by simpa only [he] using of_decide_eq_true hrow⟩
    · rw [dite_eq_right hr] at hrow
      by_cases ht : answer-f.count < f.remaining.size
      · rw [dite_eq_left ht] at hrow
        exact Or.inl ⟨⟨answer-f.count,ht⟩,(of_decide_eq_true hrow).trans hi⟩
      · simp [ht] at hrow
  · simp [hj] at hrow

noncomputable section

/-- The finite family gate is consumed after the whole inherited-source
family. Thus the remaining index is a conclusion for the arbitrary real
cover, not an added hypothesis on its support word. -/
theorem Family.actual_remaining {k : ℕ} (f : Family k) (hc : f.check = true)
    {R : ℝ} (C : ActualCompetitor R) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size = k) (hcount : C.ownerCycle.count = 16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) :
    ∃ w : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size,
      ∃ base : Fin C.ownerCycle.count, ∃ reverse : Bool,
        Nonempty (Residual.PhaseClosure.FrameGraphTransport.Relabel
          (Residual.PhaseClosure.CanonicalOII.graph 16 (Residual.PhaseClosure.ActualCanonicalTarget.word C D w))
          (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse) ∧
        ∃ t : Fin f.remaining.size, f.remaining[t.val] = w.index.val := by
  subst k
  obtain ⟨w,base,reverse,⟨mapping⟩,j,hj⟩ :=
    DiskCovering.N27.Lower.B16.PhaseClosure.B16ActualSupportReduction.actual_in_original_remaining C D hcount hsize ha hp hdeep
  let index : Fin (Classification.SupportWordData.table 16 D.size).size :=
    Fin.cast (congrArg (fun B => (Classification.SupportWordData.table B D.size).size) hcount) w.index
  have hw : Residual.PhaseClosure.ActualCanonicalTarget.word C D w =
      List.ofFn (Classification.SupportWordCensus.sourceWord 16 D.size index) :=
    DiskCovering.N27.Lower.B16.PhaseClosure.B16ActualSupportReduction.source_word_cast hcount w.index
  rcases f.route_sound hc j index hj with ⟨t,ht⟩ | ⟨r,hr⟩
  · exact ⟨w,base,reverse,⟨mapping⟩,t,ht⟩
  · have hm : Residual.PhaseClosure.FrameGraphTransport.Relabel (Residual.PhaseClosure.CanonicalOII.graph 16 (f.row r).word)
        (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse := by
      rw [hr,← hw]
      exact mapping
    exact ((f.row r).actual_excluded (f.rows_checked hc r) (Fin.cast hcount base) reverse
      (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) hm
      (Residual.PhaseClosure.ActualPhaseTarget.realization C D hcount hsize)).elim



end
end DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasReduction
