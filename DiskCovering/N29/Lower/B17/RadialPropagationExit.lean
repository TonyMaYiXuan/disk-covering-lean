module

public import DiskCovering.N29.Lower.B17.RadialPropagationData
public import DiskCovering.N29.Lower.B17.StarBalanceExit
meta import DiskCovering.N29.Lower.B17.RadialPropagationData
meta import DiskCovering.N29.Lower.B17.StarBalanceExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.Propagation
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification

theorem certified : tariffs.all good=true ∧ bank.toList.all (verified tariffs)=true := by native_decide
theorem inputs : routes.length=62 ∧ (routes.map Prod.fst).Nodup ∧ byGate=[(5,39),(8,23)] ∧
    (byGate.all fun g=>decide ((routes.filter (fun x=>decide (codeAt x.1=g.1))).length=g.2))=true ∧
    (routes.all fun row=> match words[row.1]?,programs[row.2]? with
      | some w,some cmds=>DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining w row.1 && DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces w && run w bank [] cmds
      | _,_=>false)=true := by native_decide

def paid (i : Nat) := routes.any fun entry=>decide (entry.1=i)
def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining w i && !paid i

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (was : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true) : remaining T.word i=true := by
  apply Bool.and_eq_true_iff.mpr ⟨was,?_⟩
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro used
  obtain ⟨entry,mem,index⟩ := List.any_eq_true.mp used
  have b := List.all_eq_true.mp inputs.2.2.2.2 entry mem
  have present : words[entry.1]?=some T.word := (of_decide_eq_true index) ▸ hit
  rw [present] at b
  cases which : programs[entry.2]? with
  | none => simp [which] at b
  | some cmds =>
    simp only [which] at b
    obtain ⟨geo,checked⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨M⟩ := DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.actual T L cap (Bool.and_eq_true_iff.mp geo).2
    exact impossible M tariffs certified.1 bank certified.2 [] (by simp [Assumed]) cmds checked
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.Propagation
