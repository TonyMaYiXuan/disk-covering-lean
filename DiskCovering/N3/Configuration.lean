module

public import DiskCovering.N3.Root.ExactRoot

@[expose] public section

namespace DiskCovering.N3

noncomputable section

public abbrev radius : ℝ := Root.radius

/-- The atlas order starts at the positive horizontal axis and runs counterclockwise. -/
def centers : Fin 3 → Point :=
  ![(1 / 2, 0), (-1 / 4, Real.sqrt 3 / 4), (-1 / 4, -Real.sqrt 3 / 4)]

end
end DiskCovering.N3
