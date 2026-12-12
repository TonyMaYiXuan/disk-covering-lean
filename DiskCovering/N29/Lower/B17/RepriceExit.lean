module

public import DiskCovering.N29.Lower.B17.RepriceData
public import DiskCovering.N29.Lower.B17.DeepCircle
public import DiskCovering.N29.Lower.B17.WordIndices
meta import DiskCovering.N29.Lower.B17.RepriceData
meta import DiskCovering.N29.Lower.B17.DeepCircle
meta import DiskCovering.N29.Lower.B17.WordIndices

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.Reprice
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def checkAll : Bool := records.toList.all fun row =>
  match words[row.index]? with
  | none => false
  | some word => Sector.Reversed.remaining word row.index && check word row

theorem all_checked : checkAll = true := by native_decide

def named (i : Nat) : Bool := records.toList.any fun q => decide (q.index=i)

def namedIndices : Std.HashSet Nat := Std.HashSet.ofList (records.toList.map fun q => q.index)
def namedByIndex (i : Nat) : Bool := namedIndices.contains i

@[csimp] theorem named_eq_index : named=namedByIndex := by
  funext i
  exact (contains_index _ _ i).symm
def remaining (w : List Int) (i : Nat) : Bool := Sector.Reversed.remaining w i && !named i

theorem remaining_count :
    (words.zipIdx.filter (fun v => remaining v.1 v.2)).length=5848 ∧
    (words.zipIdx.filter (fun v => remaining v.1 v.2 || DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex v.2)).length=5856 ∧
    records.size=428 := by native_decide

private theorem no_record {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hit : words[i]? = some w) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    named i=false := by
  by_contra bad
  have yes : named i = true := by cases h : named i <;> simp_all
  obtain ⟨q,mem,num⟩ := List.any_eq_true.mp yes
  have one := List.all_eq_true.mp (show records.toList.all (fun row =>
    match words[row.index]? with
    | none => false
    | some word => Sector.Reversed.remaining word row.index && check word row) = true from all_checked) q mem
  have atIndex : q.index=i := of_decide_eq_true num
  have hitQ : words[q.index]?=some w := by rw [atIndex]; exact hit
  rw [hitQ] at one
  exact no_original_realization (w:=w) (q:=q) freq cover cap (Bool.and_eq_true_iff.mp one).2 H actualFaces

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (remaining w i = true ∨
      (DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex i = true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,analytic | switchCase⟩ := DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.refined_original_word freq hn cover cap hw order H actualFaces
  · have no := no_record freq cover cap hit H actualFaces
    exact ⟨i,hit,Or.inl (by simp [remaining,analytic,no])⟩
  · exact ⟨i,hit,Or.inr switchCase⟩

theorem remaining_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ remaining w i = true := by
  obtain ⟨i,hit,live⟩ := Sector.Reversed.remaining_original_word freq hn cover cap hw order H actualFaces far total
  have no := no_record freq cover cap hit H actualFaces
  exact ⟨i,hit,by simp [remaining,live,no]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.Reprice
