module

public import DiskCovering.N30.Lower.Classification.StrictCases

import DiskCovering.N30.Lower.B17.Unmarked
import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExit

@[expose] public section

namespace DiskCovering.N30.Lower.B17
open Root (radius)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification

/-- A strict thirty-site competitor with seventeen boundary owners is impossible. -/
theorem excluded (ρ : ℝ) (M : StrictModel ρ) (_hr : ρ < radius)
    (hm : M.diagram.m = 30) (hb : M.diagram.B = 17) : False := by
  obtain ⟨P, shape, whole, eleven, noEar⟩ := Unmarked.original M hm hb
  exact Unmarked.Eleven.ZeroElevenExit.excluded M P eleven hm hb whole shape noEar

end DiskCovering.N30.Lower.B17
