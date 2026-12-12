module

public import DiskCovering.N29.Lower.B17.RemainingAffineData
public import DiskCovering.N29.Lower.B17.OutlierExit
meta import DiskCovering.N29.Lower.B17.RemainingAffineData
meta import DiskCovering.N29.Lower.B17.OutlierExit

@[expose] public section

/-! All local fits are reconstructed on the actual 151 rods. The original affine sources and their reflected placements give 162 more
winding contradictions. This includes every surviving original strip and local-arc label. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed.RemainingAffine
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

def actualData : DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed.Data := ⟨recipes,tickets,radiusPaths,chords⟩

theorem recipes_checked : ∀ j : Fin actualData.recipes.size, DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.checked actualData.recipes[j] = true := by
  native_decide

def valid (w : List Int) (q : Witness) : Bool :=
  validFaces w && decide ((segmentSpan q.steps=17 ∧ total actualData q.steps<1) ∨
    (segmentSpan q.steps=34 ∧ total actualData q.steps<2)) &&
    DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed.trace actualData (rods faces w) q.start q.steps

def checkAll : Bool :=
  let lookup := words.toArray
  records.toList.all fun q =>
    match lookup[q.index]? with
    | none => false
    | some w => valid w q

theorem checked : checkAll = true := by native_decide

theorem exclude_record {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {q : Witness}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (mem : q ∈ records.toList) (hit : words[q.index]? = some w)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  have one := List.all_eq_true.mp (show records.toList.all (fun q =>
    match words.toArray[q.index]? with
    | none => false
    | some v => valid v q) = true from checked) q mem
  simp only [List.getElem?_toArray,hit] at one
  obtain ⟨form,steps⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨facesOK,time⟩ := Bool.and_eq_true_iff.mp form
  obtain ⟨p,g,hg,physical,_,_,disk⟩ := realize_original_word_bounded freq cover facesOK H actualFaces
  obtain ⟨u,h⟩ := lift_of_gaps hg
  exact DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed.excludes h actualData (rods faces w) q.start q.steps (fun e he => (physical e he).trans cap)
    disk recipes_checked steps (of_decide_eq_true time)

def named (i : Nat) := records.toList.any fun q => decide (q.index=i)

def namedIndices : Std.HashSet Nat := Std.HashSet.ofList (records.toList.map fun q => q.index)
def namedByIndex (i : Nat) : Bool := namedIndices.contains i

@[csimp] theorem named_eq_index : named=namedByIndex := by
  funext i
  exact (contains_index _ _ i).symm
def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.Pentagon.remaining w i && !named i

theorem counts : (words.zipIdx.filter (fun v => remaining v.1 v.2)).length=3010 ∧
    (words.zipIdx.filter (fun v => remaining v.1 v.2 || DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath.special v.2)).length=3015 ∧
    records.size=162 := by native_decide

/-- Each surviving marked word lies beyond the four completely discharged original gates. -/
theorem gates_checked : words.zipIdx.all (fun v => !(remaining v.1 v.2) ||
    decide (codeAt v.2≠2 ∧ codeAt v.2≠3 ∧ codeAt v.2≠4 ∧ codeAt v.2≠6))=true := by native_decide

theorem remaining_gates {w : List Int} {i : Nat} (hit : words[i]?=some w) (h : remaining w i=true) :
    codeAt i≠2 ∧ codeAt i≠3 ∧ codeAt i≠4 ∧ codeAt i≠6 := by
  have p := List.all_eq_true.mp gates_checked (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  simpa [h] using p

private theorem not_named {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hit : words[i]? = some w) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : named i=false := by
  by_contra bad
  have yes : named i=true := by cases e : named i <;> simp_all
  obtain ⟨q,mem,num⟩ := List.any_eq_true.mp yes
  have atIndex : q.index=i := of_decide_eq_true num
  have hitQ : words[q.index]?=some w := by rw [atIndex]; exact hit
  exact exclude_record (w:=w) (q:=q) freq cover cap mem hitQ H actualFaces

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (remaining w i = true ∨
      (DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath.special i = true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,analytic | special⟩ := DiskCovering.N29.Lower.B17.B17Unit22.OutlierPath.refined_original_word freq hn cover cap hw order H actualFaces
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
  obtain ⟨i,hit,live⟩ := DiskCovering.N29.Lower.B17.B17Unit22.Pentagon.remaining_original_word freq hn cover cap hw order H actualFaces far total
  exact ⟨i,hit,by simp [remaining,live,not_named freq cover cap hit H actualFaces]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed.RemainingAffine
