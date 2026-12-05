module

public import DiskCovering.N19.Lower.Classification.InnerEuler
public import DiskCovering.N19.Lower.Classification.OwnerBlocks
public import DiskCovering.N19.Lower.Classification.OriginFace

@[expose] public section

/-! The G2 provider on the original `RawCircle`: numerical exhaustion,
actual III filling, exact face and edge incidence, original-owner cyclic
blocks, and a strict origin-containing original face.  `ScalarBase` remains
the public mathematical parameter specified by the interface. -/

namespace DiskCovering.N19.Classification.ActualCensus

open DiskCovering.N19.Model
noncomputable section

theorem filled (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ) : FilledCircle raw := by
  obtain ⟨hall, hnineteen, hfamilies⟩ := GeometryCensus.numerical_census base raw
  exact {
    uses_all := hall
    nineteen_sites := hnineteen
    families := hfamilies
    owner_blocks := OwnerBlocks.owner_blocks base raw hall
    inner_face_count := InnerEuler.inner_face_count raw hall
    inner_chain := InnerTopology.inner_chain raw hall
    inner_boundary_counts := InnerTopology.inner_boundary_counts raw
    inner_other_counts := InnerTopology.inner_other_counts raw hall
    origin_face := OriginFace.origin_face raw hall }

theorem census : CensusGoal := by
  intro base ρ raw
  exact ⟨filled base raw⟩

end
end DiskCovering.N19.Classification.ActualCensus
