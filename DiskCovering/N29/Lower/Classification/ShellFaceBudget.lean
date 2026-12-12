module

public import DiskCovering.N29.Lower.Classification.OriginalFaceArea

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.BlockStokes
open Geometry.Basic (cross)

open scoped Classical BigOperators
noncomputable section

/-- Subtract the actual area of each selected block face once. The remaining
faces of this same block contribute at most their count times the face cap. -/
theorem remaining_area {n m : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v : Fin m → Fin n}
    (T : Orientation D.labels) (positive : ∀ f, 0 < tripleArea d (T.val f))
    (cover : covers n d r) (stokes : Identity T Q d v)
    {chosen : FaceSet n} (retained : chosen ⊆ onBlock D.labels.1 Q) :
    (∑ i, cross (d (v i)) (d (v (finRotate m i)))) / 2 -
      (∑ f ∈ chosen, DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f) ≤
      (((onBlock D.labels.1 Q).card - chosen.card : ℕ) : ℝ) *
        (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 := by
  classical
  let faces := onBlock D.labels.1 Q
  have polygon : (∑ i, cross (d (v i)) (d (v (finRotate m i)))) / 2 =
      ∑ f ∈ faces, DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
    unfold Identity at stokes
    rw [stokes, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have real := (Finset.mem_filter.mp hf).1
    rw [mass, dite_eq_left real, abs_of_pos (positive ⟨f,real⟩), DiskCovering.N29.Lower.Classification.OriginalArea.raw, dite_eq_left real]
  calc
    _ = ∑ f ∈ faces \ chosen, DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
      rw [polygon, ← Finset.sum_sdiff retained, add_sub_cancel_right]
    _ ≤ ∑ _f ∈ faces \ chosen, (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 :=
      Finset.sum_le_sum (fun _ hf => DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T cover
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_sdiff_of_subset retained, nsmul_eq_mul]
      ring

end
end DiskCovering.N29.Lower.Classification.BlockStokes
