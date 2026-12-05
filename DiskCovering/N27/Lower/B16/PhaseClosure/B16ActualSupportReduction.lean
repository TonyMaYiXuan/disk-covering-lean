module

public import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalTarget
meta import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalTarget
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMaps
meta import DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMaps
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData
meta import DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData

@[expose] public section


/-! Actual removal of the complete inherited B16 support-source family.
This uses all 194 original whole-domain source exclusions and all 5636
original positive maps, after the arbitrary actual cover has selected one
canonical word and one physical 27-label realization. No central graph
or outer-fan classification is a premise. -/
namespace DiskCovering.N27.PhaseClosure.B16ActualSupportReduction

open Classification UnitDiskVoronoi CentralPatchBoundary CentralBarrier
open Residual Residual.SourceGraphTransport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A route is checked against an original inherited map word, or against
one literal entry in the original remaining-index list. -/
def routeCheck (k : ℕ) (index : Fin (SupportWordData.table 16 k).size) : Bool :=
  if hi : index.val < (B16SupportRemainingData.route k).size then
    let answer := (B16SupportRemainingData.route k)[index.val]
    if hr : answer < 5636 then
      decide ((B16SupportPhaseBatchMaps.row ⟨answer,hr⟩).word =
        List.ofFn (SupportWordCensus.sourceWord 16 k index))
    else if hj : answer-5636 < (B16SupportRemainingData.remaining k).size then
      decide ((B16SupportRemainingData.remaining k)[answer-5636] = index.val)
    else false
  else false

def Routed (k : ℕ) (index : Fin (SupportWordData.table 16 k).size) : Prop :=
  (∃ j : Fin (B16SupportRemainingData.remaining k).size,
    (B16SupportRemainingData.remaining k)[j.val] = index.val) ∨
  ∃ r : Fin 5636, (B16SupportPhaseBatchMaps.row r).word =
    List.ofFn (SupportWordCensus.sourceWord 16 k index)

theorem routeCheck_sound (k : ℕ) (index : Fin (SupportWordData.table 16 k).size)
    (hc : routeCheck k index = true) : Routed k index := by
  by_cases hi : index.val < (B16SupportRemainingData.route k).size
  · unfold routeCheck at hc
    rw [dite_eq_left hi] at hc
    let answer := (B16SupportRemainingData.route k)[index.val]'hi
    change (if hr : answer < 5636 then
      decide ((B16SupportPhaseBatchMaps.row ⟨answer,hr⟩).word =
        List.ofFn (SupportWordCensus.sourceWord 16 k index))
      else if hj : answer-5636 < (B16SupportRemainingData.remaining k).size then
        decide ((B16SupportRemainingData.remaining k)[answer-5636] = index.val)
      else false) = true at hc
    by_cases hr : answer < 5636
    · rw [dite_eq_left hr] at hc
      exact Or.inr ⟨⟨answer,hr⟩,of_decide_eq_true hc⟩
    · rw [dite_eq_right hr] at hc
      by_cases hj : answer-5636 < (B16SupportRemainingData.remaining k).size
      · rw [dite_eq_left hj] at hc
        exact Or.inl ⟨⟨answer-5636,hj⟩,of_decide_eq_true hc⟩
      · simp [hj] at hc
  · simp [routeCheck,hi] at hc

def routesCheck (k : ℕ) : Bool :=
  (List.finRange (SupportWordData.table 16 k).size).all (routeCheck k)

theorem routes9_checked : routesCheck 9 = true := by native_decide
theorem routes10_checked : routesCheck 10 = true := by native_decide

theorem routes_complete {k : ℕ} (hk : k = 9 ∨ k = 10)
    (index : Fin (SupportWordData.table 16 k).size) : Routed k index := by
  have hc : routesCheck k = true := by
    rcases hk with rfl | rfl
    · exact routes9_checked
    · exact routes10_checked
  exact routeCheck_sound k index
    (List.all_eq_true.mp hc index (List.mem_finRange index))

theorem remaining9_size : (B16SupportRemainingData.remaining 9).size = 2169 := by native_decide
theorem remaining10_size : (B16SupportRemainingData.remaining 10).size = 12378 := by native_decide

theorem source_word_cast {b b' k : ℕ} (h : b = b')
    (i : Fin (SupportWordData.table b k).size) :
    List.ofFn (SupportWordCensus.sourceWord b k i) =
      List.ofFn (SupportWordCensus.sourceWord b' k
        (Fin.cast (congrArg (fun B => (SupportWordData.table B k).size) h) i)) := by
  subst b'
  rfl

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : CentralPatchBoundary.Data C.centers C.block)

/-- The SAME actual canonical choice avoids every original inherited
map row. Equality with any listed row would realize its original source
on the original physical centers and hence contradict its strict bound. -/
theorem actual_avoids_inherited
    (hcount : C.ownerCycle.count = 16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0)
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) :
    ∃ f : SupportWordCensus.Frame C.ownerCycle.count D.size,
      ∃ base : Fin C.ownerCycle.count, ∃ reverse : Bool,
        Nonempty (FrameGraphTransport.Relabel
          (CanonicalOII.graph 16 (ActualCanonicalTarget.word C D f))
          (ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse) ∧
        ∀ i : Fin 5636,
          (B16SupportPhaseBatchMaps.row i).word ≠ ActualCanonicalTarget.word C D f := by
  obtain ⟨f,base,reverse,⟨r⟩⟩ :=
    ActualCanonicalTarget.actual_relabel C D hcount hsize ha hp hdeep
  refine ⟨f,base,reverse,⟨r⟩,?_⟩
  intro i hword
  have r' : FrameGraphTransport.Relabel (B16SupportPhaseBatchMaps.row i).target
      (ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse := by
    change FrameGraphTransport.Relabel
      (CanonicalOII.graph 16 (B16SupportPhaseBatchMaps.row i).word) _ _ _
    rw [hword]
    exact r
  exact B16SupportPhaseBatchMaps.actual_excluded i (Fin.cast hcount base) reverse
    (ActualPhaseTarget.target C D hcount hsize) r'
    (ActualPhaseTarget.realization C D hcount hsize)

/-- The actual canonical choice lies in the ORIGINAL 2169/12378
remaining lists, and keeps exactly the same physical OII relabel. -/
theorem actual_in_original_remaining
    (hcount : C.ownerCycle.count = 16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0)
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) :
    ∃ f : SupportWordCensus.Frame C.ownerCycle.count D.size,
      ∃ base : Fin C.ownerCycle.count, ∃ reverse : Bool,
        Nonempty (FrameGraphTransport.Relabel
          (CanonicalOII.graph 16 (ActualCanonicalTarget.word C D f))
          (ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse) ∧
        ∃ j : Fin (B16SupportRemainingData.remaining D.size).size,
          (B16SupportRemainingData.remaining D.size)[j.val] = f.index.val := by
  have howners : C.owners.card = 16 := C.ownerCycle_count.symm.trans hcount
  have hk : D.size = 9 ∨ D.size = 10 := by
    rcases hp with h | h | h | h <;> omega
  obtain ⟨f,base,reverse,hr,havoid⟩ :=
    actual_avoids_inherited C D hcount hsize ha hp hdeep
  let index : Fin (SupportWordData.table 16 D.size).size :=
    Fin.cast (congrArg (fun B => (SupportWordData.table B D.size).size) hcount) f.index
  have hw : ActualCanonicalTarget.word C D f =
      List.ofFn (SupportWordCensus.sourceWord 16 D.size index) :=
    source_word_cast hcount f.index
  rcases routes_complete hk index with ⟨j,hj⟩ | ⟨i,hi⟩
  · exact ⟨f,base,reverse,hr,j,hj⟩
  · exact (havoid i (hi.trans hw.symm)).elim







end
end DiskCovering.N27.PhaseClosure.B16ActualSupportReduction
