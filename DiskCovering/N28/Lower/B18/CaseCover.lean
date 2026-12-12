module

public import DiskCovering.N28.Lower.Classification.CaseCover
public import DiskCovering.N28.Lower.B18.UniformPayment
public import DiskCovering.N28.Lower.B18.FourFanExclude

@[expose] public section

namespace DiskCovering.N28.Lower.B18
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.N28.Lower.Classification Classification.ActualCentral
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

/-- The actual 18-owner layer is reduced to an original all-owner face
or a three-step advance in the absence of such a face. -/
theorem exclude_of_nonuniform
    (ear : ∀ {c : Fin 28 → Point} {r : ℝ} (A : ActualCompetitor c r),
      PrivateWitnesses c r → A.diagram.cycle.count = 18 → Nonempty (OwnerFace c) → False)
    (fan : ∀ {c : Fin 28 → Point} {r : ℝ} (A : ActualCompetitor c r)
      (F : Frame c r A.diagram.cycle),
      PrivateWitnesses c r → A.diagram.cycle.count = 18 → IsEmpty (OwnerFace c) →
      (∀ i, F.advance i ≤ 3) → (∃ i, F.advance i = 3) → False) : Classification.CaseCover.OwnerExclusion 28 18 := by
  intro c r A hp h18
  obtain ⟨F⟩ := A.central le_rfl hp
  by_cases hface : Nonempty (OwnerFace c)
  · exact ear A hp h18 hface
  have he : IsEmpty (OwnerFace c) := ⟨fun f => hface ⟨f⟩⟩
  rcases F.eighteen_routes h18 rfl with h | h | ⟨h9, hd, htwo⟩
  · exact (hface h).elim
  · have hbound := FourFaceFan.advance_le_three F A.diagram.normalized h18 he
    obtain ⟨i,hi⟩ := h
    exact fan A F hp h18 he hbound ⟨i,le_antisymm (hbound i) hi⟩
  · exact UniformRim.exclude_uniform (A := F) h18 A.strict.le h9 hd htwo

end DiskCovering.N28.Lower.B18
