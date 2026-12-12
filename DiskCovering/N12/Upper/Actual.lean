module

public import DiskCovering.N12.Upper.MeshCover
public import DiskCovering.N12.Configuration
public import DiskCovering.N12.Root.SameRoot

@[expose] public section

/-! Unconditional actual twelve-center coverage at the certified KKT root.
Identification of this radius with the separately defined degree-37 root is
handled by the same-root bridge; it is not assumed in the coverage proof. -/

namespace DiskCovering.N12.Upper
open Root (kktRoot kktRoot_equations kktRoot_in_box kktRoot_radius)

theorem actual_kkt_cover : covers 12 centers (kktRoot 0) :=
  Upper.upper_cover_of_kkt_box kktRoot kktRoot_equations kktRoot_in_box

/-- The constructed twelve centers cover at the exact degree-37 root. -/
theorem actual_cover : covers 12 centers radius := by
  simpa only [kktRoot_radius] using actual_kkt_cover

/-- Feasibility is supplied by the same centers in `actual_cover`. -/
theorem actual_feasible : feasible 12 radius :=
  ⟨centers, actual_cover⟩

/-- The actual covering witnesses the unrestricted upper bound. -/
theorem optimalRadius_le_radius : optimalRadius 12 ≤ radius :=
  csInf_le (feasible_bddBelow 12) actual_feasible

end DiskCovering.N12.Upper
