module

public import DiskCovering.N27.Lower.B15.OneDeep.Bundle00
meta import DiskCovering.N27.Lower.B15.OneDeep.Bundle00
public import DiskCovering.N27.Lower.B15.OneDeep.Data.Part00
meta import DiskCovering.N27.Lower.B15.OneDeep.Data.Part00
public import DiskCovering.N27.Lower.B15.OneDeep.Data.Ten.Part00
meta import DiskCovering.N27.Lower.B15.OneDeep.Data.Ten.Part00
public import DiskCovering.N27.Lower.B15.OneDeep.Data.Ten.Part01
meta import DiskCovering.N27.Lower.B15.OneDeep.Data.Ten.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.OneDeep.Data.Classification.B15OneDeepData.Ten
def code : String := DiskCovering.N27.Lower.B15.OneDeep.Data.Ten.Classification.B15OneDeepData.Part0.code ++ DiskCovering.N27.Lower.B15.OneDeep.Data.Ten.Classification.B15OneDeepData.Part1.code
open DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepCoverage

def parsed := DiskCovering.N27.Lower.B15.OneDeep.Classification.CompactB15OneDeepTables.decode 10 3709 2967 DiskCovering.N27.Lower.B15.OneDeep.Data.Classification.B15OneDeepData.TenFarkas.indices code
def actual := parsed.getD (DiskCovering.N27.Lower.B15.OneDeep.Classification.CompactB15OneDeepTables.empty 10 3709 2967)
theorem format_checked : parsed.isSome=true := by native_decide
def clauses : Fin 3709 → Clause := actual.clauses
def domains : Fin 2967 → WordCover 10 3709 := actual.domains

end DiskCovering.N27.Lower.B15.OneDeep.Data.Classification.B15OneDeepData.Ten
end
