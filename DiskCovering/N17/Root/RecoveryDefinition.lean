module

public import DiskCovering.N17.Root.RecoveryData

@[expose] public section

namespace DiskCovering.N17.Root

noncomputable def recovered (z : Fin 81 → ℝ) (i : Fin 157) : ℝ :=
  SparseQuadratic.eval (RecoveryData.rows i) z

end DiskCovering.N17.Root
