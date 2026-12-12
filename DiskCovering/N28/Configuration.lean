module

public import DiskCovering.N28.Root.Frame

@[expose] public section

/-! Authoritative critical configuration for 28 congruent disks.

The exact stationary radius and 28 centers come from the D1-symmetric 52-variable
KKT root in `DiskCovering.N28.Root.Certificate`.
Both public values are projections of the isolated root in the original box. -/
namespace DiskCovering.N28

noncomputable section

abbrev radius : ℝ := Root.exactRadius

abbrev centers : Fin 28 → Point := Root.centerAt Root.exactRoot

end

end DiskCovering.N28
