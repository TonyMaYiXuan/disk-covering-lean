module

public import DiskCovering.N16.Lower.Classification.TwoCoreInnerWinding

@[expose] public section

/-! A zero-winding real side cannot contain all of the actual inner faces. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

/-- The true III boundary has nonzero angle weight, while each real face
touching an outer owner contributes zero. Thus an actual face subset whose
reduced boundary has zero weight cannot contain every internal face. -/
theorem twoCore_zero_boundary_side_omits_inner_face (ρ : ℝ) (s : TwoCoreInput ρ)
    (side : Finset (VoronoiFace s.centers))
    (hzero : (∑ e ∈ actualDirectedBoundary side, boundaryAngleWeight s.centers e) = 0) :
    ¬ innerVoronoiFaces s.centers ⊆ side := by
  classical
  intro hsub
  have hsmall : 3*ρ < 1 := by
    have hr := twoCore_radius_le_sharp ρ s
    nlinarith
  have hother (f : VoronoiFace s.centers) (hf : f ∈ side)
      (hn : f ∉ innerVoronoiFaces s.centers) :
      (∑ e ∈ f.positiveEdges, boundaryAngleWeight s.centers e) = 0 := by
    have hcontact : ¬ ∀ i ∈ f.val, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers i q := by
      intro h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    push Not at hcontact
    obtain ⟨i,hi,q,hq,hcell⟩ := hcontact
    exact f.boundary_angle_weight_zero_of_contact s.cover s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple hsmall hi hq hcell
  have hsum := actualDirectedBoundary_sum_filter s.general_position.distinct
    s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple
    side (fun f => f ∈ innerVoronoiFaces s.centers) (boundaryAngleWeight s.centers)
    (boundaryAngleWeight_swap s.centers) hother
  have hfilter : side.filter (fun f => f ∈ innerVoronoiFaces s.centers) =
      innerVoronoiFaces s.centers := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
  rw [hfilter] at hsum
  have hn := twoCore_inner_boundary_angle_nonzero ρ s
  apply hn
  rw [←hsum,hzero]

end
end DiskCovering.N16.Lower.Classification
