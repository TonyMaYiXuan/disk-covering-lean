module

public import DiskCovering.N29.Lower.Classification.Unit22Branch
public import DiskCovering.N29.Lower.B17.Fan.TightExit

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open B17.B17Unit22

theorem Unit22Placement.fan_remainder {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {D : PhysicalDiagram d mark r} (T : Unit22Placement D)
    (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) :
    ∃ i, words[i]?=some T.word ∧ (B17.Fan.B17Unit22.FanTight.remaining T.word i=true ∨
      (B17.Fan.B17Unit22.FanFine.isRadial T.word i=true ∧ B17.B17Unit22.DeepCircle.outlier d T.label)) :=
  B17.Fan.B17Unit22.FanTight.original_word L D.incidences.recurs coarse cap T.belongs T.order T.arcs T.faces_mem

end DiskCovering.N29.Lower.Classification
