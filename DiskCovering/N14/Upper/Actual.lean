module

public import DiskCovering.N14.Configuration
public import DiskCovering.N14.Upper.Regions
public import DiskCovering.N14.Upper.Terminal
public import DiskCovering.Geometry.Rod.MeshRegionCoverage

@[expose] public section

/-! Same-root full closed-disk upper bound. The 42 checked local mesh rewrites
cover every original anchor fan; the ten short caps cover the rest, including
all boundaries. No global parity/Jordan theorem or mesh non-overlap premise
is needed. -/
namespace DiskCovering.N14.Upper
open Geometry.Circle (CircularCap)

theorem upperGoal : covers 14 centers radius := by
  refine ⟨Root.radius_pos.le, ?_⟩
  intro p hp
  exact Geometry.Rod.MeshCertificate.point_covered_of_regions
    (steps := Input.steps) (v := Root.Realization.actualPoint)
    (faces := Input.initialFaces)
    (cap := fun i : Fin 10 => CircularCap
      (Root.Realization.actualPoint i.val)
      (Root.Realization.actualPoint ((i.val + 1) % 10)))
    (regions p hp) steps_valid
    (fun f hf => terminal_covers f (by simpa only [run_eq_terminal] using hf) p)
    (fun i => cap_covered i p)

end DiskCovering.N14.Upper
