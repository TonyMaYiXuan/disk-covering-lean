module

public import DiskCovering.N20.Root.ActualBounds
public import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.N20.Root.ActualBounds
meta import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

/-! The source-frame link for the canonical 20-disk equilibrium root. -/

namespace DiskCovering.N20.Root
open Geometry.Basic (Rotation sqNorm vsmul)

noncomputable def sourceAnchors (i : Fin 13) : Point :=
  nodePos actualRoot ⟨i.val, by omega⟩

noncomputable def frameDirection : Point := vsmul (-1) (sourceCenters 8)

private theorem frame_coordinate_check :
    Data.midpoint 40 + Data.tinyRadius < -(4/5 : ℚ) := by native_decide

theorem frameDirection_pos : 0 < sqNorm frameDirection := by
  have hx := (actualRoot_bounds 40).2
  have hu : (Data.midpoint 40 : ℝ) + (Data.tinyRadius : ℝ) < -(4/5 : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr frame_coordinate_check
    push_cast at h
    exact h
  have hneg : actualRoot 40 < -(4/5 : ℝ) := hx.trans_lt hu
  change 0 < ((-1 : ℝ) * actualRoot 40)^2 + ((-1 : ℝ) * actualRoot 41)^2
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)

noncomputable def sourceToFormal : Rotation := Geometry.Basic.Rotation.align frameDirection frameDirection_pos
noncomputable def centers : Fin 20 → Point := fun i => sourceToFormal.apply (sourceCenters i)
noncomputable def anchors (i : Fin 13) : Point := sourceToFormal.apply (sourceAnchors i)

theorem formal_direction_axis :
    sourceToFormal.apply frameDirection = (Real.sqrt (sqNorm frameDirection), 0) :=
  Geometry.Basic.Rotation.align_axis frameDirection frameDirection_pos

theorem centers_source_link (i : Fin 20) :
    sourceToFormal.inverse.apply (centers i) = sourceCenters i :=
  sourceToFormal.inverse_apply _

theorem anchors_source_link (i : Fin 13) :
    sourceToFormal.inverse.apply (anchors i) = sourceAnchors i :=
  sourceToFormal.inverse_apply _

theorem formal_distance (i : Fin 13) (j : Fin 20) :
    sqDist (anchors i) (centers j) = sqDist (sourceAnchors i) (sourceCenters j) :=
  sourceToFormal.sqDist_apply _ _

theorem formal_cover_iff_source : covers 20 centers radius ↔ covers 20 sourceCenters radius :=
  sourceToFormal.covers_apply sourceCenters radius

end DiskCovering.N20.Root
