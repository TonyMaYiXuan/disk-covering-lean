module

public import DiskCovering.N29.Lower.B17.EarSectorReplay
meta import DiskCovering.N29.Lower.B17.EarSectorReplay

@[expose] public section

/-! Restored-ear tariff 230 has two successive closed slices, both charged
against the same local seam/ear witnesses and the same centered endpoint
angles. The 79 winding programs here are distinct from all former labels. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector.Ear
open Geometry.Basic (length sqNorm vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

attribute [local irreducible] recipes tickets paths records words

theorem exclude_record {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {rev : Bool} {q : Witness}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (mem : (rev,q) ∈ records.toList) (hit : words[q.index]? = some w)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  have one := checked_record mem hit
  unfold valid at one
  obtain ⟨form,steps⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨facesOK,time⟩ := Bool.and_eq_true_iff.mp form
  obtain ⟨p,g,hg,physical,_,_,disk⟩ := realize_original_word_bounded freq cover facesOK H actualFaces
  obtain ⟨u,h⟩ := lift_of_gaps hg
  have bounds (e) (he : e ∈ rods faces w) : length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ) :=
    (physical e he).trans cap
  cases rev
  · exact DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.excludes h disk recipes tickets paths _ bounds valid_recipes q.start q.steps steps
      (of_decide_eq_true time)
  · have disk' (j) : sqNorm (reversePoints 0 p j) ≤ 1 := by rw [reversePoints,Geometry.Basic.OrthogonalPhase.reflect_norm]; exact disk _
    exact DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.excludes (reversed_lift h 0) disk' recipes tickets paths _ (reversed_edges 0 _ bounds)
      valid_recipes q.start q.steps steps (of_decide_eq_true time)

def named (i : Nat) := records.toList.any fun q => decide (q.2.index=i)

def namedIndices : Std.HashSet Nat := Std.HashSet.ofList (records.toList.map fun q => q.2.index)
def namedByIndex (i : Nat) : Bool := namedIndices.contains i

@[csimp] theorem named_eq_index : named=namedByIndex := by
  funext i
  exact (contains_index _ _ i).symm
def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.Reprice.remaining w i && !named i

theorem counts : (words.zipIdx.filter (fun v => remaining v.1 v.2)).length=5769 ∧
    (words.zipIdx.filter (fun v => remaining v.1 v.2 || DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex v.2)).length=5777 ∧
    records.size=79 := by native_decide

private theorem not_named {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hit : words[i]? = some w) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : named i=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨⟨rev,q⟩,mem,num⟩ := List.any_eq_true.mp yes
  have atIndex : q.index=i := of_decide_eq_true num
  have hitQ : words[q.index]?=some w := by rw [atIndex]; exact hit
  exact exclude_record (w:=w) (rev:=rev) (q:=q) freq cover cap mem hitQ H actualFaces

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (remaining w i = true ∨
      (DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex i = true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,analytic | special⟩ := DiskCovering.N29.Lower.B17.B17Unit22.Reprice.refined_original_word freq hn cover cap hw order H actualFaces
  · have no := not_named freq cover cap hit H actualFaces
    exact ⟨i,hit,Or.inl (by simp only [remaining,analytic,no,Bool.not_false,Bool.and_self])⟩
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
  obtain ⟨i,hit,live⟩ := DiskCovering.N29.Lower.B17.B17Unit22.Reprice.remaining_original_word freq hn cover cap hw order H actualFaces far total
  have no := not_named freq cover cap hit H actualFaces
  exact ⟨i,hit,by simp only [remaining,live,no,Bool.not_false,Bool.and_self]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.Sector.Ear
