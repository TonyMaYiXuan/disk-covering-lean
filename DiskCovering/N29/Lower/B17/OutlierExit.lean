module

public import DiskCovering.N29.Lower.B17.OutlierData
meta import DiskCovering.N29.Lower.B17.OutlierData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi

def checkAll := let domain := words.toArray
  (records.all (fun r => match domain[r.index]? with
    | none => false
    | some w => fits w r)) &&
  (loans.all (fun q => match domain[q.index]? with
    | none => false
    | some w => DiskCovering.N29.Lower.B17.B17Unit22.Reprice.check w q))

theorem checked : checkAll=true := by native_decide

def special (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex i &&
  !(records.any fun v => decide (v.index=i)) && !(loans.any fun q => decide (q.index=i))

theorem count : (words.zipIdx.filter (fun a => special a.2)).length=5 ∧
    (words.zipIdx.filter (fun a => DiskCovering.N29.Lower.B17.B17Unit22.Pentagon.remaining a.1 a.2 || special a.2)).length=3177 := by native_decide

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (DiskCovering.N29.Lower.B17.B17Unit22.Pentagon.remaining w i=true ∨ (special i=true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,live | ⟨sw,out⟩⟩ := DiskCovering.N29.Lower.B17.B17Unit22.Pentagon.refined_original_word freq hn cover cap hw order H real
  · exact ⟨i,hit,Or.inl live⟩
  have all := checked
  unfold checkAll at all
  obtain ⟨ps,ls⟩ := Bool.and_eq_true_iff.mp all
  have a : (records.any fun v => decide (v.index=i))=false := by
    by_contra bad
    have yes : (records.any fun v => decide (v.index=i))=true := by
      cases e : records.any (fun v => decide (v.index=i)) <;> simp_all
    obtain ⟨v,m,eq⟩ := List.any_eq_true.mp yes
    have h := List.all_eq_true.mp ps v m
    simp only [List.getElem?_toArray,of_decide_eq_true eq,hit] at h
    exact exclusion freq cover cap h out H real
  have b : (loans.any fun q => decide (q.index=i))=false := by
    by_contra bad
    have yes : (loans.any fun v => decide (v.index=i))=true := by
      cases e : loans.any (fun v => decide (v.index=i)) <;> simp_all
    obtain ⟨q,m,eq⟩ := List.any_eq_true.mp yes
    have h := List.all_eq_true.mp ls q m
    simp only [List.getElem?_toArray,of_decide_eq_true eq,hit] at h
    exact DiskCovering.N29.Lower.B17.B17Unit22.Reprice.no_original_realization freq cover cap h H real
  exact ⟨i,hit,Or.inr ⟨by simp [special,sw,a,b],out⟩⟩

end DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath
