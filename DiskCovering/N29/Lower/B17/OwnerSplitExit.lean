module

public import DiskCovering.N29.Lower.B17.OwnerSplitData
public import DiskCovering.N29.Lower.B17.RodSweepExit
meta import DiskCovering.N29.Lower.B17.OwnerSplitData
meta import DiskCovering.N29.Lower.B17.RodSweepExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit
open Geometry.Basic (length length_nonneg)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric

def below : List Cut := [⟨key,⟨0,cutoff⟩⟩]
def above : List Cut := [⟨key,⟨cutoff,outerRadius⟩⟩]
theorem costs : book.all good=true ∧ check below book lower=true ∧ check above book upper=true := by native_decide
theorem bindings : wordsPaid=[12351] ∧
    (wordsPaid.all fun i=> match words[i]? with
      | some w=> DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RodSweep.remaining w i && DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces w && supports w lower && supports w upper
      | none=> false)=true := by native_decide

theorem both {w : List Int} (M : Model (rods faces w)) (lo : supports w lower=true) (hi : supports w upper=true) : False := by
  by_cases first : length (place M.toOriginal key)≤(cutoff:ℝ)
  · refine exclude M lo below ?_ book costs.1 costs.2.1
    intro c mem
    have h : c=⟨key,⟨0,cutoff⟩⟩ := by simpa [below] using mem
    subst c;exact ⟨by simpa using length_nonneg (place M.toOriginal key),first⟩
  · refine exclude M hi above ?_ book costs.1 costs.2.2
    intro c mem
    have h : c=⟨key,⟨cutoff,outerRadius⟩⟩ := by simpa [above] using mem
    subst c;exact ⟨le_of_lt (lt_of_not_ge first),by simpa only [show (outerRadius:ℝ)=Q by norm_num [outerRadius,Q]] using M.wall key⟩

def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RodSweep.remaining w i && !wordsPaid.contains i
theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (was : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RodSweep.remaining T.word i=true) : remaining T.word i=true := by
  apply Bool.and_eq_true_iff.mpr ⟨was,?_⟩
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro got
  have checkList := List.all_eq_true.mp bindings.2 i (List.contains_iff_mem.mp got)
  simp only [hit] at checkList
  obtain ⟨data,hi⟩ := Bool.and_eq_true_iff.mp checkList
  obtain ⟨base,lo⟩ := Bool.and_eq_true_iff.mp data
  obtain ⟨M⟩ := DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.actual T L cap (Bool.and_eq_true_iff.mp base).2
  exact both M lo hi
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit
