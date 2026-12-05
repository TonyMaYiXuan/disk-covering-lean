module

public import DiskCovering.N4.Root.ExactRoot

@[expose] public section

namespace DiskCovering.N4

noncomputable section

/-- The atlas order starts in the first quadrant and runs counterclockwise. -/
def centers : Fin 4 → Point :=
  ![(1 / 2, 1 / 2), (-1 / 2, 1 / 2), (-1 / 2, -1 / 2), (1 / 2, -1 / 2)]

end
end DiskCovering.N4
