module

public import DiskCovering.N27.Lower.B17.RingArea.SectorMount
meta import DiskCovering.N27.Lower.B17.RingArea.SectorMount

import DiskCovering.N27.Lower.B17.RingArea.Bundle01
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)



abbrev Selector := Nat × Bool × List Nat

def sectorSources := SectorPrices.certified.val.toArray

def sectorValid (a : Selector) : Bool := match sectorSources[a.1]? with
  | none => false
  | some s => decide (s.word=a.2.2 ∧ (sectorMount s.word a.2.1).Binds s s.word (extra s.word a.2.1))

@[noinline] private def checkSectorSelectors (sources : Array Shape) (xs : List Selector) : Bool :=
  xs.all fun a => match sources[a.1]? with
    | none => false
    | some s => decide (s.word = a.2.2) &&
        (sectorMount s.word a.2.1).checkBinding s s.word (extra s.word a.2.1) []

private theorem checkSectorSelectors_eq (xs : List Selector) :
    checkSectorSelectors sectorSources xs = xs.all sectorValid := by
  unfold checkSectorSelectors
  apply congrArg (fun test : Selector → Bool => xs.all test)
  funext a
  cases h : sectorSources[a.1]? <;>
    apply Bool.eq_iff_iff.mpr <;> simp [sectorValid, h, Mount.checkBinding_eq_true]

private theorem checked : SectorData.selectors.all sectorValid = true := by
  rw [← checkSectorSelectors_eq]
  native_decide

def sectorWords (pure : Bool) : List (List Nat) :=
  (SectorData.selectors.filter (fun a => a.2.1==pure)).map (fun a => a.2.2)

theorem excludes_sectors {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (pure : Bool) (hw : P.word∈sectorWords pure)
    (hp : LongSpokes P P.word pure) : False := by
  obtain ⟨a,ha,hword⟩ := List.mem_map.mp hw
  obtain ⟨hmem,eqp⟩ := List.mem_filter.mp ha
  have he : a.2.1=pure := by simpa using eqp
  have valid := List.all_eq_true.mp checked a hmem
  cases h : sectorSources[a.1]? with
  | none => simp [sectorValid,h] at valid
  | some s =>
    have v : s.word=a.2.2 ∧ (sectorMount s.word a.2.1).Binds s s.word (extra s.word a.2.1) :=
      of_decide_eq_true (by simpa [sectorValid,h] using valid)
    have member : s∈SectorPrices.certified.val := by simpa [sectorSources] using Array.mem_of_getElem? h
    have ew : s.word=P.word := v.1.trans hword
    exact sector_excluded P hc s a.2.1 member ew v.2 (by simpa only [ew,he] using hp)

theorem excluded_sector_word {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hw : P.word∈sectorWords false) : False := by
  apply excludes_sectors P hc false hw
  intro _ _ _ _ h
  cases h

theorem excluded_pure_sector_word {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hw : P.word∈sectorWords true)
    (faces : ∀ j<P.word.length, ∀ t<P.word.getD j 0, 1<P.word.getD j 0 →
      ∃ f : C.Face, ∀ v∈sooLabels P j t, v∈f.val) : False := by
  apply excludes_sectors P hc true hw
  intro j hj t ht _ hd
  obtain ⟨f,hf⟩ := faces j hj t ht hd
  exact spoke_of_actual_face P j t f hf

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
