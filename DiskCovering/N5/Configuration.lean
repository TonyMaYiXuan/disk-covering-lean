module

public import DiskCovering.N5.Root.Polynomial
public import DiskCovering.N5.Root.ContactGeometry

@[expose] public section

namespace DiskCovering.N5

/-- The five atlas centers in order, beginning with the upper-right disk. -/
noncomputable def centers : Fin 5 → Point := Construction.points radius halfChord

end DiskCovering.N5
