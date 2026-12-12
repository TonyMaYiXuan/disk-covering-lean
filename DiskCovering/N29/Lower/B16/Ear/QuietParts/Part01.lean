module

public import DiskCovering.N29.Lower.B16.Ear.QuietRows
meta import DiskCovering.N29.Lower.B16.Ear.QuietRows
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group20
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group21
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group22
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group23
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group24
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group25
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group26
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group27
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group28
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group29
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group30
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group31
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group32
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group33
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group34
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group35
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group36
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group37
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group38
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group39
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group40
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group41
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group42
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group43
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group44
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group45
import DiskCovering.N29.Lower.B16.Ear.QuietChecks.Group46

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.QuietParts.Classification.SixteenSingleEar.Ten.Quiet.Grid
open DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid (rowCheck rowCheck_of_pairs rowPair_of_singles)
open QuietChecks.Classification.SixteenSingleEar.Ten.Quiet.Grid (checkedBlock010A checkedBlock010B checkedBlock010C checkedBlock010D checkedBlock011A checkedBlock011B checkedBlock011C checkedBlock011D checkedBlock012A checkedBlock012B checkedBlock012C checkedBlock012D checkedBlock013A checkedBlock013B1 checkedBlock013B2 checkedBlock013C1 checkedBlock013C2 checkedBlock013D1 checkedBlock013D2 checkedBlock014A1 checkedBlock014A2 checkedBlock014B1 checkedBlock014B2 checkedBlock014C1 checkedBlock014C2 checkedBlock014D1 checkedBlock014D2 checkedBlock015A checkedBlock015B checkedBlock015C checkedBlock015D1 checkedBlock015D2)
theorem rowsPart1 : ∀ b : Fin 6, rowCheck ⟨10 + b.val, by omega⟩ := by
  intro b
  fin_cases b
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock010A
    · exact checkedBlock010B
    · exact checkedBlock010C
    · exact checkedBlock010D
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock011A
    · exact checkedBlock011B
    · exact checkedBlock011C
    · exact checkedBlock011D
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock012A
    · exact checkedBlock012B
    · exact checkedBlock012C
    · exact checkedBlock012D
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock013A
    · exact rowPair_of_singles checkedBlock013B1 checkedBlock013B2
    · exact rowPair_of_singles checkedBlock013C1 checkedBlock013C2
    · exact rowPair_of_singles checkedBlock013D1 checkedBlock013D2
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact rowPair_of_singles checkedBlock014A1 checkedBlock014A2
    · exact rowPair_of_singles checkedBlock014B1 checkedBlock014B2
    · exact rowPair_of_singles checkedBlock014C1 checkedBlock014C2
    · exact rowPair_of_singles checkedBlock014D1 checkedBlock014D2
  · apply rowCheck_of_pairs
    intro part
    fin_cases part
    · exact checkedBlock015A
    · exact checkedBlock015B
    · exact checkedBlock015C
    · exact rowPair_of_singles checkedBlock015D1 checkedBlock015D2

end DiskCovering.N29.Lower.B16.Ear.QuietParts.Classification.SixteenSingleEar.Ten.Quiet.Grid
