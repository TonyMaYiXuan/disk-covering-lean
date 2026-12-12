module

public import DiskCovering.N29.Lower.B17.Fan.FineProbe
public import DiskCovering.N29.Lower.B17.MidpointExit
meta import DiskCovering.N29.Lower.B17.Fan.FineProbe
meta import DiskCovering.N29.Lower.B17.MidpointExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample

def remaining (w : List Int) (i : Nat) :=
  DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed.RemainingAffine.remaining w i && decide (i≠wordIndex)

theorem original_counts : words.length=179256 ∧
    (words.zipIdx.filter (fun p => remaining p.1 p.2)).length=3009 ∧
    (words.zipIdx.filter (fun p => remaining p.1 p.2 || DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport.special p.2)).length=3013 ∧
    DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport.special wordIndex=false := by native_decide

theorem original_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (mem : w∈words)
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) :
    ∃ i,words[i]?=some w ∧ (remaining w i=true ∨ (DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport.special i=true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,live | rare⟩ := DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport.refined_original_word freq L.count_le L.covering cap mem order H real
  · have skip : i≠wordIndex := by
      intro eq
      subst i
      have same : w=word := Option.some.inj (hit.symm.trans source_checked.1)
      subst w
      exact exclude6516 L freq coarse cap order H real
    exact ⟨i,hit,Or.inl (by simp [remaining,live,skip])⟩
  · exact ⟨i,hit,Or.inr rare⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
