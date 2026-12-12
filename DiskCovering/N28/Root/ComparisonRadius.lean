module

public import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N28.Root

/-- The rational working radius from the exact certificate input. -/
def upperRadiusQ : ℚ := 11286249561 / 50000000000

noncomputable def upperRadius : ℝ := (upperRadiusQ : ℝ)

end DiskCovering.N28.Root
