module

public import DiskCovering.N29.Lower.Residual.Obstructions
public import DiskCovering.N29.Lower.Residual.Candidate
public import DiskCovering.N29.Lower.Classification.OriginalFilling
meta import DiskCovering.N29.Lower.Residual.Obstructions
meta import DiskCovering.N29.Lower.Residual.Candidate
meta import DiskCovering.N29.Lower.Classification.OriginalFilling

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

def shell (j : Fin 9) : Fin 29 := ⟨j.val,by omega⟩
def deep (k : ℕ) : Fin 29 := ⟨9 + k % 3,by omega⟩
def outer (k : ℕ) : Fin 29 := ownerSlot ⟨k % 17,Nat.mod_lt _ (by decide)⟩
def shellStart (m : Fin 9 → ℕ) (j : Fin 9) := ∑ s : Fin 9,if s < j then m s else 0

def centralTriangle : Finset (Fin 29) := {deep 0,deep 1,deep 2}
def portTriangle (k : Fin 3) : Finset (Fin 29) :=
  {deep (k.val+2),deep k.val,shell ⟨3*k.val,by omega⟩}
def fanTriangle (j : Fin 9) : Finset (Fin 29) :=
  {deep (j.val/3),shell j,shell (j+1)}
def sideTriangle (m : Fin 9 → ℕ) (j : Fin 9) (i : ℕ) : Finset (Fin 29) :=
  {shell j,outer (shellStart m j+i),outer (shellStart m j+i+1)}
def supportTriangle (m : Fin 9 → ℕ) (j : Fin 9) : Finset (Fin 29) :=
  {shell j,shell (j+1),outer (shellStart m j+m j)}

def slots (m : Mark) (f : Fin 39) : Finset (Fin 29) :=
  Finset.univ.image (faceVertex (table m) f)

theorem mapped_slots {n : ℕ} (m : Mark) (f : Fin 39) (label : Fin 29 ↪ Fin n) :
    mappedTableFace (table m) label f = (slots m f).image label := by
  simp [mappedTableFace,slots,Finset.image_image,Function.comp_def]

theorem source_faces : ∀ m f, slots m f = centralTriangle ∨
    (∃ k,slots m f = portTriangle k) ∨ (∃ j,slots m f = fanTriangle j) ∨
    (∃ j,slots m f = supportTriangle (assigned m) j) ∨
    (∃ j,∃ i : Fin 4,i.val < assigned m j ∧ slots m f = sideTriangle (assigned m) j i.val) := by
  native_decide

theorem candidate_markings : ∀ m,route.get m=none ↔
    markedPairs.get m=(0,3) ∨ markedPairs.get m=(0,6) ∨ markedPairs.get m=(3,6) := by
  native_decide

/-- The degree is measured on edges of the retained weak triangulation. -/
noncomputable def shellDegree {n : ℕ} (K : DiagramLabels n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ v ∧ ({v,w} : Finset (Fin n)) ∈ diskEdges K.1)).card

/-- Physical central and annular incidence in the original marked diagram.
The first owner is the starting vertex of shell zero's exterior link. -/
structure MarkedShellWord {n : ℕ} (K : DiagramLabels n) (label : Fin 29 ↪ Fin n) where
  count : Fin 9 → ℕ
  total : ∑ j,count j = 17
  degree_six : ∀ j,6 ≤ shellDegree K (label (shell j))
  degree_link : ∀ j,shellDegree K (label (shell j)) ≤
    (if j.val % 3 = 0 then 4 else 3) + 1 + count j
  rim : ∀ i,(label (ownerSlot i),label (ownerSlot (next i))) ∈ K.2
  central : centralTriangle.image label ∈ K.1
  ports : ∀ k,(portTriangle k).image label ∈ K.1
  fans : ∀ j,(fanTriangle j).image label ∈ K.1
  supports : ∀ j,(supportTriangle count j).image label ∈ K.1
  sides : ∀ j i,i < count j → (sideTriangle count j i).image label ∈ K.1

theorem MarkedShellWord.matching {n : ℕ} {K : DiagramLabels n} {label : Fin 29 ↪ Fin n}
    (W : MarkedShellWord K label) : ∃ m, MarkMatch m K label := by
  have hb (j) : baseline j ≤ W.count j := by
    have hd := (W.degree_six j).trans (W.degree_link j)
    by_cases hp : j.val % 3 = 0 <;> simp [hp,baseline] at hd ⊢ <;> omega
  obtain ⟨m,hm⟩ := exists_mark_of_two hb W.total
  have hfun : assigned m = W.count := funext (fun j => (hm j).symm)
  refine ⟨m,W.rim,?_⟩
  intro f
  rw [mapped_slots]
  rcases source_faces m f with he | ⟨k,he⟩ | ⟨j,he⟩ | ⟨j,he⟩ | ⟨j,i,hi,he⟩
  · rw [he]; exact W.central
  · rw [he]; exact W.ports k
  · rw [he]; exact W.fans j
  · rw [he,hfun]; exact W.supports j
  · rw [he,hfun]; exact W.sides j i.val (hfun ▸ hi)

/-- The nine contradictions and the positively oriented candidate use the
same real centers, directed owner cycle, and original face incidences. -/
theorem candidate_of_classified_mark {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r≤(Root.cap : ℝ)) {m : Mark} {label : Fin 29 ↪ Fin n} (hit : MarkMatch m K label) :
    Nonempty (CandidatePlacement d r) := by
  cases hrow : route.get m with
  | none => exact candidate_of_mark freq hc hU hrow hit
  | some s => exact False.elim (exclude_mark freq hc hU hrow hit)

theorem candidate_of_shell_word {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r≤(Root.cap : ℝ)) {label : Fin 29 ↪ Fin n} (W : MarkedShellWord K label) :
    Nonempty (CandidatePlacement d r) := by
  obtain ⟨m,hm⟩ := W.matching
  exact candidate_of_classified_mark freq hc hU hm

end DiskCovering.N29.Lower.Residual.Receiver
