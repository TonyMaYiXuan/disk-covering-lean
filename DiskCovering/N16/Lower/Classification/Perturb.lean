module

public import DiskCovering.Geometry.Basic.GeneralPosition

@[expose] public section

/-! N16 compatibility names for the shared, candidate-independent theory. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (PerturbationCurve)

noncomputable abbrev SitePerturbationCurve := @Geometry.Basic.PerturbationCurve
noncomputable abbrev SitePerturbationCurve.line := @Geometry.Basic.PerturbationCurve.line
noncomputable abbrev SitePerturbationCurve.circle := @Geometry.Basic.PerturbationCurve.circle
noncomputable abbrev SitePerturbationCurve.orientation := @Geometry.Basic.PerturbationCurve.orientation
noncomputable abbrev SitePerturbationCurve.orientation_cyclic := @Geometry.Basic.PerturbationCurve.orientation_cyclic
noncomputable abbrev SitePerturbationCurve.circum_equidistant := @Geometry.Basic.PerturbationCurve.circum_equidistant
noncomputable abbrev SitePerturbationCurve.equidistant_center_unique := @Geometry.Basic.PerturbationCurve.equidistant_center_unique
noncomputable abbrev SitePerturbationCurve.contains := @Geometry.Basic.PerturbationCurve.contains
noncomputable abbrev SitePerturbationCurve.verticalKey := @Geometry.Basic.PerturbationCurve.verticalKey
noncomputable abbrev SitePerturbationCurve.yCandidates := @Geometry.Basic.PerturbationCurve.yCandidates
noncomputable abbrev SitePerturbationCurve.mem_yCandidates_of_contains := @Geometry.Basic.PerturbationCurve.mem_yCandidates_of_contains
noncomputable abbrev exists_point_avoiding_finite_perturbation_curves := @Geometry.Basic.exists_point_avoiding_finite_perturbation_curves
noncomputable abbrev exists_open_box_inside_disk_and_movement := @Geometry.Basic.exists_open_box_inside_disk_and_movement
noncomputable abbrev exists_point_avoiding_curves_within_disk_movement := @Geometry.Basic.exists_point_avoiding_curves_within_disk_movement
noncomputable abbrev pairLine := @Geometry.Basic.pairLine
noncomputable abbrev pairLine_contains_iff := @Geometry.Basic.pairLine_contains_iff
noncomputable abbrev circumCircle := @Geometry.Basic.circumCircle
noncomputable abbrev tripleCircle := @Geometry.Basic.tripleCircle
noncomputable abbrev FourPointCocircular := @Geometry.Basic.FourPointCocircular
noncomputable abbrev BoundaryCircumcenter := @Geometry.Basic.BoundaryCircumcenter
noncomputable abbrev BoundaryCircumcenter.rotate := @Geometry.Basic.BoundaryCircumcenter.rotate
noncomputable abbrev FourPointCocircular.rotate := @Geometry.Basic.FourPointCocircular.rotate
noncomputable abbrev no_bisector_tangent_to_unit_boundary := @Geometry.Basic.no_bisector_tangent_to_unit_boundary
noncomputable abbrev bisectorMidpoint := @Geometry.Basic.bisectorMidpoint
noncomputable abbrev perpendicularDirection := @Geometry.Basic.perpendicularDirection
noncomputable abbrev boundaryBisectorParameter := @Geometry.Basic.boundaryBisectorParameter
noncomputable abbrev boundaryBisectorPolynomial := @Geometry.Basic.boundaryBisectorPolynomial
noncomputable abbrev boundaryBisectorParameter_isRoot := @Geometry.Basic.boundaryBisectorParameter_isRoot
noncomputable abbrev boundaryBisectorSolutions_finite := @Geometry.Basic.boundaryBisectorSolutions_finite
noncomputable abbrev boundaryBisectorAvoidanceCurves := @Geometry.Basic.boundaryBisectorAvoidanceCurves
noncomputable abbrev boundaryCircumcircle_contains_point := @Geometry.Basic.boundaryCircumcircle_contains_point
noncomputable abbrev boundaryBisectorCircle_mem := @Geometry.Basic.boundaryBisectorCircle_mem
noncomputable abbrev fourPointCocircular_mem_circumCircle := @Geometry.Basic.fourPointCocircular_mem_circumCircle
noncomputable abbrev exists_point_avoiding_existing_centers_and_collinearities := @Geometry.Basic.exists_point_avoiding_existing_centers_and_collinearities
noncomputable abbrev exists_point_avoiding_existing_degeneracies := @Geometry.Basic.exists_point_avoiding_existing_degeneracies
noncomputable abbrev exists_general_position_extension_within_disk := @Geometry.Basic.exists_general_position_extension_within_disk
noncomputable abbrev exists_finite_general_position_perturbation := @Geometry.Basic.exists_finite_general_position_perturbation

end DiskCovering.N16.Lower.Classification
