module

public import DiskCovering.N29.Lower.B17.MarkedBisectorData
meta import DiskCovering.N29.Lower.B17.MarkedBisectorData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
def sourceRows (w : List Int) (a : Fin 2) := (List.finRange 26).flatMap fun j=>
  if kind j=1 ∧ (sourceState w j).1∈markedSites a (if a=0 then 1 else 0) ∧
      (targetState w j).1∈markedSites a (if a=0 then 1 else 0) then
    ((List.finRange 39).filter (fun k=>decide ((sourceState w j).1.val∈fs w k.val ∧ (targetState w j).1.val∈fs w k.val ∧
      (deep a).val∈fs w k.val))).map (fun k=>(j.val,k.val))
    else []
theorem inputs : bands.length=2 ∧ bands.all (fun u=> reject u && !infeasible u.box && !phaseImpossible u && !check u)=true ∧
    incidences.length=8 ∧ Fan.B17Unit22.FanFine.radialWords.all (fun row=>decide (∀ a : Fin 2,
      (row.index,27+a.val,sourceRows row.word a)∈incidences ∧ (sourceRows row.word a).length=3))=true := by native_decide

noncomputable section
def required {n : Nat} (w : List Int) (d : Fin n→Point) (l : Fin 29 ↪ Fin n) (i : Nat) := censusResidual w d l i ∧
  ∀ a b : Fin 2,a≠b → length (pairAt d l a)≤E → ∀ j : Slot,ChartDomain w (scaledSite d l) a b j →
    let p := coordinates w (scaledSite d l) j
    let ma := decide ((sourceState w j).1∈markedSites a b)
    let mb := decide ((targetState w j).1∈markedSites a b)
    ((i,27+a.val,sourceRows w a)∈incidences ∧ (sourceRows w a).length=3) ∧
      lenses p (kind j) ma mb ∧ (∀ u∈bands,u.role=kind j → u.oldMark=ma → u.newMark=mb → ¬encloses u.box p)

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {i : Nat}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (sp : Fan.B17Unit22.FanFine.isRadial T.word i=true)
    (old : censusResidual T.word d T.label i) : required T.word d T.label i := by
  refine ⟨old,?_⟩
  intro a b ne near j dom
  have real := original_lenses T L cap sp ne near j dom
  have F : feasible T.word (scaledSite d T.label) j := ⟨all_positive T L sp j,radius_inequality T L cap sp j⟩
  obtain ⟨row,mem,valid⟩ := List.any_eq_true.mp sp
  obtain ⟨index,word,_⟩ := of_decide_eq_true valid
  have data := of_decide_eq_true (List.all_eq_true.mp inputs.2.2.2 row mem) a
  refine ⟨by simpa only [index,word] using data,real,?_⟩
  intro u m tag ma mb holds
  have checks := List.all_eq_true.mp inputs.2.1 u m
  obtain ⟨abc,_⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨ab,_⟩ := Bool.and_eq_true_iff.mp abc
  apply forbid (Bool.and_eq_true_iff.mp ab).1 holds _ (actual_cartesian dom F)
  simpa only [tag,ma,mb] using real
end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
