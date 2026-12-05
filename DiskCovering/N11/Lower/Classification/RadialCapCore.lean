module

public import DiskCovering.Geometry.Radial.RadialCapCore

@[expose] public section

/-! Compatibility aliases for the shared radial cap provider. -/

namespace DiskCovering.N11.RadialCapCore

export _root_.DiskCovering.RadialCapCore (
  Point
  sqNorm
  sqDist
  dot
  addPoint
  scale
  blend
  sqNorm_nonneg
  sqDist_nonneg
  sqDist_eq_zero_iff
  sqDist_pos_of_ne
  sqNorm_scale
  dot_blend
  dot_scale_left
  sqDist_difference_blend
  sqNorm_blend
  unitDisk_blend
  radial_reflection_identity
  radialFactor
  radialReflect
  radialFactor_pos
  radialFactor_le_one
  radialFactor_spec
  radialReflect_sqNorm_le
  radialReflect_cover_margin
  finite_reflected_cover
  comparison_on_cap_of_section
  Cell
  cell_blend
  cap_cell_of_chord_section
  vertical_chord_section
  vertical_cap_cell
  vertical_cap_cell_signed
  frame
  frame_sqNorm
  frame_sqDist
  frame_injective
  cell_frame_iff
  cap_cell_in_frame
  cap_cell_of_normal_chord
  radial_cap_cell
)

abbrev Covers11 (centers : Fin 11 → Point) (r : ℝ) : Prop :=
  _root_.DiskCovering.RadialCapCore.Covers centers r

end DiskCovering.N11.RadialCapCore
