module

public import DiskCovering.N29.Lower.B17.FarCycleData
public import DiskCovering.N29.Lower.B17.MarkedBisectorExit
meta import DiskCovering.N29.Lower.B17.FarCycleData
meta import DiskCovering.N29.Lower.B17.MarkedBisectorExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.FarCycle
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
theorem inputs : (Fan.B17Unit22.FanFine.radialWords.map Fan.B17Unit22.FanFine.Mark.index)=[6787,12387,45511,57859] ∧
    (Fan.B17Unit22.FanFine.radialWords.all fun row=>DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces row.word &&
      decide (∀ j : Fin 2,supports row.word (fixed j)=true))=true := by native_decide

theorem two (j : Fin 2) : (fixed j).original=44+j.val ∧ certified (fixed j).legs (fixed j).original (fixed j).cycle=true := by
  revert j; native_decide

theorem exclude_far {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (j : Fin 2)
    (far : A≤length (pairAt d T.label j)) (valid : DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces T.word=true) (graph : supports T.word (fixed j)=true) : False := by
  obtain ⟨M⟩ := FarCycle.actual T L cap valid j far
  have align : Nonempty (Model (rods faces T.word) (fixed j).original) := by rw [(two j).1];exact ⟨M⟩
  obtain ⟨M'⟩ := align
  obtain ⟨S⟩ := FarCycle.restrict M' graph
  exact FarCycle.impossible S (fixed j).cycle (two j).2

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (face : MarkedLedger.Chart.Bisector.required T.word d T.label i) : False := by
  obtain ⟨_,j,_,_,far,_⟩ := face.1.1
  obtain ⟨row,m,match_⟩ := List.any_eq_true.mp special
  obtain ⟨_,e,_⟩ := of_decide_eq_true match_
  have read := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inputs.2 row m)
  exact exclude_far T L cap j far.le (e ▸ read.1) (e ▸ of_decide_eq_true read.2 j)
end DiskCovering.N29.Lower.B17.B17Unit22.FarCycle
