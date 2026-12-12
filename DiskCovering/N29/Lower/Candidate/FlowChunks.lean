module

public import DiskCovering.N29.Lower.Candidate.FlowPacked

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

/-- Pass the materialized coefficient vector into the LDL checker. Each
matrix lookup then reads the same vector. -/
@[noinline] def checkRow (row : Vector Int 136) : Bool :=
  Exact.Matrix.RationalLDL.check (matrixOfRow row)

/-- A selectable half-open interval of original colex ranks. An index outside
the 74,613 symmetric coefficients is rejected before accessing its row. -/
def chunk (lo width : ℕ) : Bool := (List.range width).all fun d =>
  if h : lo+d<74613 then checkRow (decoded ⟨lo+d,h⟩) else false

/-- A checked interval also pays for every contained interval on the same rows. -/
theorem chunk_subrange {lo width start count : ℕ} (checked : chunk lo width = true)
    (left : lo ≤ start) (right : start + count ≤ lo + width) : chunk start count = true := by
  unfold chunk at checked ⊢
  apply List.all_eq_true.mpr
  intro d hd
  have bound := List.mem_range.mp hd
  have inside : start + d - lo < width := by omega
  have rank : lo + (start + d - lo) = start + d := by omega
  simpa only [rank] using List.all_eq_true.mp checked _ (List.mem_range.mpr inside)

/-- Adjacent checks cover their union with the same original colex ranks. -/
theorem chunk_append {lo left right : ℕ} (hleft : chunk lo left = true)
    (hright : chunk (lo + left) right = true) : chunk lo (left + right) = true := by
  unfold chunk at hleft hright ⊢
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases h : d < left
  · exact List.all_eq_true.mp hleft d (List.mem_range.mpr h)
  · have hrange : d - left < right := by omega
    have hrank : lo + left + (d - left) = lo + d := by omega
    have ok := List.all_eq_true.mp hright (d - left) (List.mem_range.mpr hrange)
    simpa only [hrank] using ok

theorem check_of_chunk {lo width : ℕ} (H : chunk lo width=true) (j : Slot)
    (lower : lo≤j.val) (upper : j.val<lo+width) :
    Exact.Matrix.RationalLDL.check (shiftedAt (index j))=true := by
  unfold chunk at H
  have sub : j.val-lo<width := by omega
  have eq : lo+(j.val-lo)=j.val := by omega
  have ok := List.all_eq_true.mp H (j.val-lo) (List.mem_range.mpr sub)
  have lt : lo+(j.val-lo)<74613 := by rw [eq]; exact j.isLt
  simp only [dite_eq_left lt] at ok
  have same : (⟨lo+(j.val-lo),lt⟩ : Slot)=j := Fin.ext eq
  rw [same] at ok
  change Exact.Matrix.RationalLDL.check (rationalMatrix j)=true at ok
  simpa only [rationalMatrix_eq] using ok

/-- Batches may be subdivided at any locally measured width. Only the selected
true matrices, with their original ranks and endpoints, enter this covering. -/
theorem remaining_of_chunks
    (cover : ∀ j : Slot, 7≤j.val → ∃ lo width, lo≤j.val ∧ j.val<lo+width ∧ chunk lo width=true) :
    RemainingChecks := by
  apply remaining_of_colex
  intro j lower v
  obtain ⟨lo,width,left,right,ok⟩ := cover j lower
  have pos := Exact.Matrix.RationalLDL.check_sound _ (check_of_chunk ok j left right)
  exact pos.posSemidef.dotProduct_mulVec_nonneg v

theorem remaining_of_full (H : chunk 7 74606=true) : RemainingChecks := by
  apply remaining_of_chunks
  intro j hj
  exact ⟨7,74606,hj,by have := j.isLt; omega,H⟩

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
