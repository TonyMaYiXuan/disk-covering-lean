module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
/-- All three incident centers have the same distance from this original
Voronoi vertex. Both the common radius and its location are retained. -/
def FaceRods (d : Fin n→Point) (r : ℝ) (face : Finset (Fin n)) (w : Point) : Prop :=
  inUnitDisk w ∧ (∀ i∈face,sqDist (d i) w≤r^2) ∧
    ∀ i∈face,∀ j∈face,sqDist (d i) w=sqDist (d j) w

theorem face_data {f : Finset (Fin n)} (hc : covers n d r) (hf : f∈A.labels.1) :
    ∃ w,FaceRods d r f w := by
  obtain ⟨w,inner,pay⟩ := A.face_rods hc hf
  refine ⟨w,inner,fun i hi => (pay i hi).1,fun i hi j hj => ?_⟩
  rw [sqDist_swap (d i) w,sqDist_swap (d j) w]
  exact le_antisymm ((pay i hi).2 j) ((pay j hj).2 i)

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
