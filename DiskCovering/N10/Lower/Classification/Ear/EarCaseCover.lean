module

public import DiskCovering.N10.Lower.Classification.Inner.TwoInnerLower
public import DiskCovering.N10.Lower.Classification.ActualEarGeometry
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N10.Lower.Classification.Ear
open DiskCovering.N10.Lower.Classification.Inner (strict_cover_has_nine_boundary_owners)
open Root (radius)
open DiskCovering.Proof (StrictCaseCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.N10.Lower.Classification.ActualOuterFaces

inductive EarCase where
  | zero
  | positive

/-- The normalized cover and its original nine-owner boundary and
unique interior label used by both ear exclusions. -/
structure NineOwnerCover (σ : ℝ) where
  centers : Fin 10 → Point
  boundary : BoundaryCycle centers
  owner_count : boundary.count = 9
  covering : covers 10 centers σ
  normalized : NormalizedCover centers radius
  central : Fin 10
  boundary_labels : ∀ i, i ∈ unitBoundaryCells centers ↔ i ≠ central

def EarRealization (σ : ℝ) (k : EarCase) (model : NineOwnerCover σ) : Prop :=
  match k with
  | .zero => outerFaces model.boundary model.owner_count = ∅
  | .positive => outerFaces model.boundary model.owner_count ≠ ∅

theorem actual_case_cover : StrictCaseCover 10 radius EarRealization := by
  classical
  intro centers r hcover hr
  obtain ⟨σ, moved, C, hrσ, hσ, hcover, hnorm, hcount⟩ :=
    strict_cover_has_nine_boundary_owners hcover hr
  obtain ⟨central, hlabels⟩ := nine_boundary_unique_interior C hnorm hcount
  let model : NineOwnerCover σ := ⟨moved, C, hcount, hcover, hnorm, central, hlabels⟩
  by_cases hempty : outerFaces C hcount = ∅
  · exact ⟨σ, .zero, model, hrσ, hσ, hempty⟩
  · exact ⟨σ, .positive, model, hrσ, hσ, hempty⟩

end DiskCovering.N10.Lower.Classification.Ear
