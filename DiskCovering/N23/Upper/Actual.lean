module

public import DiskCovering.N23.Upper.MeshValidity
public import DiskCovering.N23.Upper.Regions
public import DiskCovering.N23.Upper.TerminalCoverage

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The fixed 59-triangle, 15-cap cover is assembled on the same exactRoot
as the radius and candidate contact graph. -/

namespace DiskCovering.N23.Upper
open Root (actualPoint boundary radius_pos)
open Geometry.Circle (CircularCap)

theorem covers_exactRoot : covers 23 centers radius := by
  apply Geometry.Rod.MeshCertificate.covers_of_regions
    (steps := Input.steps) (v := actualPoint) (faces := Input.initialFaces)
    (cap := fun i : Fin 15 => CircularCap (boundary i) (boundary (nextIndex i)))
    radius_pos.le disk_regions
    (mesh_steps_valid Root.exactRoot Root.exactRoot_isRoot.1)
  · intro f hf p hp
    rw [Input.mesh_replay] at hf
    exact terminal_face_covered f hf p hp
  · exact cap_covered

end DiskCovering.N23.Upper
