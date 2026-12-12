module

public import DiskCovering.N25.Lower.B16.Roles.Model
public import DiskCovering.N25.Lower.B16.Roles.Data
meta import DiskCovering.N25.Lower.B16.Roles.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Roles.Block000

theorem actual_check : (fun f : Row → Fin 9 → Entry => decide (∀ r d,Good r d (f r d))) (lookup) = true := by
  native_decide

end DiskCovering.N25.Lower.B16.Roles.Block000
