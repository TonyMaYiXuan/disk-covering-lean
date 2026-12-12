module

public import DiskCovering.N29.Lower.B16.Ear.QuietRows
meta import DiskCovering.N29.Lower.B16.Ear.QuietRows
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group00
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group01
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group02
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group03
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group04
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group05
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group06
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group07
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group08
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group09
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group10
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group11
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group12
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group13
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group14
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group15
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group16
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group17
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group18
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group19
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group45
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group47

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.QuietParts.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid (firstRow_of_quadrants firstRows rowCheck rowCheck_of_halves rowCheck_of_pairs rowPair_of_singles)
open QuietChecks.Classification.SixteenSingleEar.Ten.Quiet.Grid (checkedBlock001A checkedBlock001B checkedBlock001C checkedBlock001D checkedBlock001E checkedBlock002A checkedBlock002B checkedBlock003A checkedBlock003B checkedBlock004A checkedBlock004B checkedBlock005A checkedBlock005B checkedBlock005C checkedBlock005D checkedBlock006A checkedBlock006B checkedBlock006C1 checkedBlock006C2 checkedBlock006D1 checkedBlock006D2 checkedBlock007A1 checkedBlock007A2 checkedBlock007B1 checkedBlock007B2 checkedBlock007C checkedBlock007D checkedBlock008A checkedBlock008B checkedBlock008C checkedBlock008D checkedBlock009A checkedBlock009B checkedBlock009C checkedBlock009D checkedFirst001 checkedFirst002 checkedFirst003 checkedFirst004 checkedFirst005 checkedFirst006 checkedFirst007 checkedQuarter000 checkedQuarter001 checkedQuarter002 checkedQuarter003)
theorem rowsPart0 : ∀ b : Fin 10, rowCheck ⟨0 + b.val, by omega⟩ := by
  intro b
  fin_cases b
  · apply firstRows
    intro i
    fin_cases i
    · apply firstRow_of_quadrants
      intro part
      fin_cases part
      · exact checkedQuarter000
      · exact checkedQuarter001
      · exact checkedQuarter002
      · exact checkedQuarter003
    · exact checkedFirst001
    · exact checkedFirst002
    · exact checkedFirst003
    · exact checkedFirst004
    · exact checkedFirst005
    · exact checkedFirst006
    · exact checkedFirst007
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock001A
    · exact checkedBlock001B
    · exact checkedBlock001C
    · exact rowPair_of_singles checkedBlock001D checkedBlock001E
  · exact rowCheck_of_halves checkedBlock002A checkedBlock002B
  · exact rowCheck_of_halves checkedBlock003A checkedBlock003B
  · exact rowCheck_of_halves checkedBlock004A checkedBlock004B
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock005A
    · exact checkedBlock005B
    · exact checkedBlock005C
    · exact checkedBlock005D
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock006A
    · exact checkedBlock006B
    · exact rowPair_of_singles checkedBlock006C1 checkedBlock006C2
    · exact rowPair_of_singles checkedBlock006D1 checkedBlock006D2
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact rowPair_of_singles checkedBlock007A1 checkedBlock007A2
    · exact rowPair_of_singles checkedBlock007B1 checkedBlock007B2
    · exact checkedBlock007C
    · exact checkedBlock007D
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock008A
    · exact checkedBlock008B
    · exact checkedBlock008C
    · exact checkedBlock008D
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock009A
    · exact checkedBlock009B
    · exact checkedBlock009C
    · exact checkedBlock009D

end DiskCovering.N29.Lower.B16.Ear.QuietParts.Classification.SixteenSingleEar.Ten.Quiet.Grid
