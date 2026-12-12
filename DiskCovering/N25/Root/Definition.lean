module

public import DiskCovering.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The unique radius used by the 25-disk construction and lower bound. -/

namespace DiskCovering.N25.Root

/-- The positive radius of the exact 25-disk configuration. -/
noncomputable def radius : ℝ := (Real.sqrt 6 - Real.sqrt 3) / 3

end DiskCovering.N25.Root
