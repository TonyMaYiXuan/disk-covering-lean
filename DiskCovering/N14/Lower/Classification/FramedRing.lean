module

public import DiskCovering.N14.Lower.Classification.ElevenOwnerFrame
public import DiskCovering.N14.Lower.Classification.B11Ring

@[expose] public section

/-! The one signed eleven-owner frame preserves every actual ring and
bridge face. Reversal swaps its two endpoint labels and does not change
which original owner is an isolated ear. -/
namespace DiskCovering.N14.Lower.Classification.ElevenOwnerFrame
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
noncomputable section
variable {ρ : ℝ} {D : ActualBoundaryData ρ} (F : ElevenOwnerFrame D)

theorem ringFace_endpoints (hρ : ρ<radiusMajorant) (i : Fin 11)
    (hni : ¬D.IsEar (F.index i)) (hnj : ¬D.IsEar (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i))) :
    D.cycle.owner (F.index i)∈(D.ringFace hρ F.boundary_eq (F.edgeIndex i)).val ∧
      D.cycle.owner (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i))∈
        (D.ringFace hρ F.boundary_eq (F.edgeIndex i)).val := by
  classical
  have hn := F.index_next i
  cases hr : F.reversed
  · simp only [hr,Bool.false_eq_true,ite_false] at hn
    simp only [edgeIndex,hr,Bool.false_eq_true,ite_false]
    refine ⟨D.ringFace_left hρ F.boundary_eq _ hni,?_⟩
    have h := D.ringFace_right hρ F.boundary_eq (F.index i)
      (by simpa only [← hn] using hnj)
    simpa only [← hn] using h
  · simp only [hr,ite_true] at hn
    simp only [edgeIndex,hr,ite_true]
    have he : D.cycle.next (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i))=F.index i := by
      rw [hn,D.next_previous]
    have h := D.ringFace_right hρ F.boundary_eq (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i))
      (by simpa only [he] using hni)
    exact ⟨by simpa only [he] using h,D.ringFace_left hρ F.boundary_eq _ hnj⟩

theorem ringFace_across_ear (hρ : ρ<radiusMajorant) (i : Fin 11)
    (hmid : D.IsEar (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i))) :
    D.ringFace hρ F.boundary_eq (F.edgeIndex i)=
      D.bridgeFace hρ F.boundary_eq (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i)) hmid := by
  classical
  have hn := F.index_next i
  cases hr : F.reversed
  · simp only [hr,Bool.false_eq_true,ite_false] at hn
    have he : F.edgeIndex i=D.previous (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i)) := by
      simp only [edgeIndex,hr,Bool.false_eq_true,ite_false,hn,D.previous_next]
    rw [he]
    exact (D.ringFace_at_ear hρ F.boundary_eq _ hmid).1
  · simp only [edgeIndex,hr,ite_true]
    exact (D.ringFace_at_ear hρ F.boundary_eq _ hmid).2

theorem bridgeFace_endpoints (hρ : ρ<radiusMajorant) (i : Fin 11)
    (hmid : D.IsEar (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i))) :
    D.cycle.owner (F.index i)∈
      (D.bridgeFace hρ F.boundary_eq (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i)) hmid).val ∧
    D.cycle.owner (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next (DiskCovering.N14.Lower.Classification.EarPatterns.next i)))∈
      (D.bridgeFace hρ F.boundary_eq (F.index (DiskCovering.N14.Lower.Classification.EarPatterns.next i)) hmid).val := by
  have hleft := (D.bridgeFace_spec hρ F.boundary_eq _ hmid).2.1
  have hright := (D.bridgeFace_spec hρ F.boundary_eq _ hmid).2.2
  have h1 := F.index_next i
  have h2 := F.index_next (DiskCovering.N14.Lower.Classification.EarPatterns.next i)
  cases hr : F.reversed
  · simp only [hr,Bool.false_eq_true,ite_false] at h1 h2
    exact ⟨by simpa only [h1,D.previous_next] using hleft,
      by simpa only [h2] using hright⟩
  · simp only [hr,ite_true] at h1 h2
    exact ⟨by simpa only [h1,D.next_previous] using hright,
      by simpa only [h2] using hleft⟩

end
end DiskCovering.N14.Lower.Classification.ElevenOwnerFrame
