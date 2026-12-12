module

public import DiskCovering.N29.Lower.B17.StarPatchData
meta import DiskCovering.N29.Lower.B17.StarPatchData

@[expose] public section

/-! The actual 747 additional exclusions use 92 distinct connected patch
layouts, aligned to labelled faces of each word and the same owner ring. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.StarPatch
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def checkAll : Bool :=
  let domain := words.toArray
  records.toList.all fun (v : Nat × Nat) =>
    match domain[v.1]?, packets[v.2]? with
    | some w, some P => validFaces w && P.valid w
    | _,_ => false

theorem checked : checkAll=true := by native_decide

theorem exclude_record {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {v : Nat × Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (mem : v∈records.toList) (hit : words[v.1]?=some w) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  have verified := checked
  unfold checkAll at verified
  dsimp only at verified
  have h := List.all_eq_true.mp verified v mem
  simp only [List.getElem?_toArray,hit] at h
  cases e : packets[v.2]? with
  | none => simp [e] at h
  | some P =>
    simp only [e] at h
    obtain ⟨vf,ok⟩ := Bool.and_eq_true_iff.mp h
    exact P.contradiction (DiskCovering.N29.Lower.B17.B17Unit22.TipChain.from_original w freq cover cap H vf real) ok

def named (i : Nat) := records.toList.any fun q => decide (q.1=i)

def namedIndices : Std.HashSet Nat := Std.HashSet.ofList (records.toList.map fun q => q.1)
def namedByIndex (i : Nat) : Bool := namedIndices.contains i

@[csimp] theorem named_eq_index : named=namedByIndex := by
  funext i
  exact (contains_index _ _ i).symm
def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.remaining w i && !named i

theorem counts : (words.zipIdx.filter (fun v => remaining v.1 v.2)).length=3581 ∧
    (words.zipIdx.filter (fun v => remaining v.1 v.2 || DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex v.2)).length=3589 ∧
    records.size=747 := by native_decide

private theorem not_named {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hit : words[i]? = some w) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : named i=false := by
  by_contra bad
  have yes : named i=true := by cases e : named i <;> simp_all
  obtain ⟨q,mem,num⟩ := List.any_eq_true.mp yes
  have atIndex : q.1=i := of_decide_eq_true num
  have hitQ : words[q.1]?=some w := by rw [atIndex]; exact hit
  exact exclude_record (w:=w) (v:=q) freq cover cap mem hitQ H actualFaces

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (remaining w i = true ∨
      (DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex i = true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,analytic | special⟩ := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.refined_original_word freq hn cover cap hw order H actualFaces
  · exact ⟨i,hit,Or.inl (by simp [remaining,analytic,not_named freq cover cap hit H actualFaces])⟩
  · exact ⟨i,hit,Or.inr special⟩

theorem remaining_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ remaining w i = true := by
  obtain ⟨i,hit,live⟩ := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.remaining_original_word freq hn cover cap hw order H actualFaces far total
  exact ⟨i,hit,by simp [remaining,live,not_named freq cover cap hit H actualFaces]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.StarPatch
