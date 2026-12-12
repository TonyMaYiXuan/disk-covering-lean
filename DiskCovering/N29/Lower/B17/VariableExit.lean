module

public import DiskCovering.N29.Lower.B17.VariableData
public import DiskCovering.N29.Lower.B17.SecondCycleExample
meta import DiskCovering.N29.Lower.B17.VariableData
meta import DiskCovering.N29.Lower.B17.SecondCycleExample

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
def covered (i : Nat) := routed.any (fun x=>decide (x.1=i))
def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.remaining w i && !covered i

theorem cycles : families.toList.all (fun f=>cycleTest f.legs f.cycle)=true := by native_decide
theorem counts : routed.length=279 ∧ byGate=[(5,106),(7,155),(8,18)] ∧
    families.toList.map Family.original=[10718,6511] := by native_decide

theorem original_inputs :
    (routed.map Prod.fst).Nodup ∧ (byGate.map Prod.snd).sum=routed.length ∧
    (byGate.all fun g=>decide ((routed.filter (fun x=>decide (codeAt x.1=g.1))).length=g.2))=true ∧
    (routed.all fun ent=> match words[ent.1]?,families[ent.2]? with
      | some w,some f => DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces w && DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.remaining w ent.1 && supports w f
      | _,_ => false)=true ∧
    (families.toList.all fun f=>decide (f.original∈routed.map Prod.fst))=true := by native_decide

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (atWord : words[i]?=some T.word) (was : DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.remaining T.word i=true) : remaining T.word i=true := by
  apply Bool.and_eq_true_iff.mpr ⟨was,?_⟩
  simp only [Bool.not_eq_true']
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
    exact whole_word T L cap valid topology pass
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
