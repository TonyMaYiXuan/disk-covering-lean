module

public import DiskCovering.N29.Lower.B17.SparseSound
public import DiskCovering.N29.Lower.B17.SparseMatrixRows
meta import DiskCovering.N29.Lower.B17.SparseSound
meta import DiskCovering.N29.Lower.B17.SparseMatrixRows

@[expose] public section

/-! Unit 22 only. Consume all retained sparse original matrices and the physical
paths inside every retained source rectangle. The five borrowed words use three
of these very same matrices, evaluated on their own labelled configurations. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SparseFull
open DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths DiskCovering.N29.Lower.B17.B17Unit22.SparseSound DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

theorem rectangle_rows : sourceRows.toList.all (fun row => retired.contains row.key || rectangleCheck row) = true := by
  native_decide

theorem donor_rows : donorPackets.toList.all donorBinding = true := by native_decide

theorem donor_surfaces :
    donorPackets.toList.all (fun pack => pack.cases.all (fun c => validFaces c.word && checkSurface c.word)) = true := by
  native_decide

/-- No extra metric premise for any retained row. The ordered original owner
family and the original triangle labels provide all 151 rods on shared points. -/
theorem exclude_original_rectangle {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {row : SparseRow}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (mem : row ∈ sourceRows.toList) (kept : row.key ∉ retired)
    (hw : w ∈ words) (hit : containsWord row w = true) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1) : False := by
  exact DiskCovering.N29.Lower.B17.B17Unit22.SparseSound.exclude_original_rectangle freq cover cap
    (word_of_rectangle (retained_check _ rectangle_rows mem kept) hw hit)
    (retained_check _ matrix_rows mem kept)
    (retained_check _ retained_budgets_checked mem kept) H actualFaces

theorem exclude_original_donor {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {pack : Packet} {c : PaidWord}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hp : pack ∈ donorPackets.toList) (hc : c ∈ pack.cases) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces c.word).getD i.val []) ∈ K.1) : False := by
  have binding := List.all_eq_true.mp donor_rows pack hp
  obtain ⟨mem,kept,_,_,_,_⟩ := of_decide_eq_true binding
  exact DiskCovering.N29.Lower.B17.B17Unit22.SparseSound.exclude_original_donor freq cover cap hp hc binding
    (retained_check _ matrix_rows mem kept)
    (List.all_eq_true.mp (List.all_eq_true.mp donor_surfaces pack hp) c hc) H actualFaces

end DiskCovering.N29.Lower.B17.B17Unit22.SparseFull
