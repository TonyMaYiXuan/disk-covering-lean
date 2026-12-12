module

public import DiskCovering.N29.Lower.B17.FrontierLedgerData
public import DiskCovering.N29.Lower.B17.VariableExit
meta import DiskCovering.N29.Lower.B17.FrontierLedgerData
meta import DiskCovering.N29.Lower.B17.VariableExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.FrontierLedger
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle

def covered (i : Nat) := routed.any (fun x=>decide (x.1=i))
def remaining (w : List Int) (i : Nat) :=
  DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.remaining w i && !covered i && !DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier.selectedGate i

theorem tariffs_ok : tariffs.all DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Ledger.good=true := by native_decide
theorem cycles : families.toList.all (DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Ledger.cycle tariffs)=true := by native_decide
theorem original_inputs :
    (routed.map Prod.fst).Nodup ∧ (byGate.map Prod.snd).sum=routed.length ∧
    (byGate.all fun g=>decide ((routed.filter (fun x=>decide (codeAt x.1=g.1))).length=g.2))=true ∧
    (routed.all fun ent=> match words[ent.1]?,families[ent.2]? with
      | some w,some f => DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces w && DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.remaining w ent.1 && supports w f
      | _,_ => false)=true ∧
    (families.toList.all fun f=>decide (f.original∈routed.map Prod.fst))=true := by native_decide

theorem frontier : (DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier.selected.all fun i=>DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.covered i || covered i)=true := by native_decide
theorem counts : families.size=33 ∧ routed.length=672 ∧ byGate=[(5,308),(7,261),(8,37),(9,44),(10,22)] := by native_decide

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (atWord : words[i]?=some T.word) (was : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.remaining T.word i=true) : remaining T.word i=true := by
  have other : covered i=false := by
    apply Bool.eq_false_iff.mpr
    intro cut
    obtain ⟨k,mem,index⟩ := List.any_eq_true.mp cut
    have row := List.all_eq_true.mp original_inputs.2.2.2.1 k mem
    have matchWord : words[k.1]?=some T.word := (of_decide_eq_true index) ▸ atWord
    rw [matchWord] at row
    cases h : families[k.2]? with
    | none => simp [h] at row
    | some f =>
      simp only [h] at row
      obtain ⟨parents,topology⟩ := Bool.and_eq_true_iff.mp row
      have valid := (Bool.and_eq_true_iff.mp parents).1
      have present := Array.mem_of_getElem? h
      have pass := List.all_eq_true.mp cycles f (by simpa using present)
      exact whole_word T L cap valid topology (DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Ledger.cycle_sound tariffs_ok pass)
  have previous := Bool.and_eq_true_iff.mp was
  have old : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.covered i=false := by simpa only [Bool.not_eq_true'] using previous.2
  have gate : DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier.selectedGate i=false := by
    apply Bool.eq_false_iff.mpr
    intro g
    have input := of_decide_eq_true (List.all_eq_true.mp DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier.original_inputs.2.2.2.1
      (T.word,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atWord))
    have inList := input.mpr (Bool.and_eq_true_iff.mpr ⟨previous.1,g⟩)
    have coveredBoth := List.all_eq_true.mp frontier i inList
    simp [old,other] at coveredBoth
  simp [remaining,was,other,gate]
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.FrontierLedger
