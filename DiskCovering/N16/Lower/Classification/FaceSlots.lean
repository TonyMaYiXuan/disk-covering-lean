module

public import Mathlib.Data.List.FinRange

@[expose] public section

namespace DiskCovering.N16.Lower.Classification

abbrev Face := ℕ × ℕ × ℕ

/-- The certificate uses the site order in the original face row. -/
def Face.sites (f : Face) : List ℕ := [f.1, f.2.1, f.2.2]

end DiskCovering.N16.Lower.Classification
