module

public import DiskCovering.N29.Lower.B17.MidpointExit
public import DiskCovering.N29.Lower.Classification.PhysicalDiagram

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open B17.B17Unit22 B17.B17Unit22.SwitchMatrix B17.B17Unit22.Sector

/-- Data extracted by the K=10,d=2, central-pattern-8, ear-0 labeling.
Every index is in the same diagram as the subsequent exclusion. -/
structure Unit22Placement {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) where
  label : Fin 29 ↪ Fin n
  word : List Int
  belongs : word ∈ words
  turns : TurnBox 17
  order : Listed (positiveOwners d) D.labels.2 (rimOrder label)
  arcs : StrictArcFamily (rimOrder label) d turns
  faces_mem : ∀ j : Fin 39,
    labelledTriangle label ((faceSites faces word).getD j.val []) ∈ D.labels.1
theorem Unit22Placement.remainder {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {D : PhysicalDiagram d mark r} (T : Unit22Placement D)
    (hn : n ≤ 29) (hc : covers n d r) (hu : r ≤ (Root.cap:ℝ)) :
    ∃ i, words[i]? = some T.word ∧ (B17.B17Unit22.Sector.Mixed.RemainingAffine.remaining T.word i = true ∨
      (B17.B17Unit22.MidpointTransport.special i=true ∧ B17.B17Unit22.DeepCircle.outlier d T.label)) :=
  B17.B17Unit22.MidpointTransport.refined_original_word D.incidences.recurs hn hc hu T.belongs T.order T.arcs T.faces_mem

end DiskCovering.N29.Lower.Classification
