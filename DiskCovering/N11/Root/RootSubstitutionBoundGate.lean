module

public import DiskCovering.N11.Root.RootSubstitutionInput
meta import DiskCovering.N11.Root.RootSubstitutionInput

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.RootSubstitution11

theorem actualBase_positive : 0 < actualBase :=
  pow_pos (by decide : 0 < (2 : ℕ)) 6839

theorem actualBounds_all : ∀ kind : Fin 3, actualResidueBound kind := by
  native_decide


end DiskCovering.N11.RootSubstitution11
