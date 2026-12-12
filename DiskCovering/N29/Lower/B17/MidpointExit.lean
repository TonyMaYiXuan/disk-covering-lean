module

public import DiskCovering.N29.Lower.B17.MidpointData
public import DiskCovering.N29.Lower.B17.RemainingAffineExit
meta import DiskCovering.N29.Lower.B17.MidpointData
meta import DiskCovering.N29.Lower.B17.RemainingAffineExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

theorem record_checked : (match words.toArray[record.index]? with
    | none => false
    | some w => check w record)=true := by native_decide

def special (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath.special i && decide (i≠record.index)

theorem count : (words.zipIdx.filter (fun a => special a.2)).length=4 ∧
    (words.zipIdx.filter (fun a => Sector.Mixed.RemainingAffine.remaining a.1 a.2 || special a.2)).length=3014 := by
  native_decide

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (Sector.Mixed.RemainingAffine.remaining w i=true ∨ (special i=true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,live | ⟨sw,out⟩⟩ := Sector.Mixed.RemainingAffine.refined_original_word freq hn cover cap hw order H real
  · exact ⟨i,hit,Or.inl live⟩
  have different : i≠record.index := by
    intro equal
    have h := record_checked
    simp only [List.getElem?_toArray,←equal,hit] at h
    exact exclude freq cover cap h H real
  exact ⟨i,hit,Or.inr ⟨by simp [special,sw,different],out⟩⟩

end DiskCovering.N29.Lower.B17.B17Unit22.MidpointTransport
