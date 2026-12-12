module

public import DiskCovering.N30.Lower.B18.OriginalEarsTariff
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B18.OriginalEarsTariff
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.FourStep
open B18.OriginalEars

def units : Fin 96 → ℕ :=
  (fun _vidx : Fin 96 => (#[4901663, 2501712, 1702015, 1302400, 1062816, 903239, 789376, 704082,
    637830, 584905, 541669, 505697, 475312, 449314, 426825, 407184,
    389888, 374545, 360845, 348541, 337432, 327354, 318173, 309775,
    302065, 294964, 288404, 282325, 276678, 271419, 266510, 261918,
    257613, 253570, 249766, 246181, 242797, 239598, 236569, 233697,
    230971, 228380, 225914, 223565, 221325, 219186, 217142, 215186,
    213314, 211521, 209800, 208149, 206563, 205038, 203571, 202159,
    200798, 199487, 198222, 197001, 195823, 194684, 193582, 192517,
    191486, 190488, 189521, 188584, 187675, 186793, 185938, 185107,
    184300, 183516, 182754, 182013, 181291, 180590, 179907, 179242,
    178594, 177962, 177347, 176746, 176161, 175590, 175032, 174488,
    173957, 173438, 172931, 172435, 171951, 171477, 171014, 170561]).getD _vidx.val 0)

def parameter (i : Fin 96) : ℚ := (i.val+1)/48
def charge (i : Fin 96) : ℚ := (units i : ℚ)/100000
def row (i : Fin 96) : ChordBill := ⟨0,1/parameter i,0,charge i⟩

theorem planes_checked : ∀ i,0<parameter i ∧ cutTree (row i) 15 0 32768=true := by native_decide

end DiskCovering.N30.Lower.B17.Mothers.FourStep
