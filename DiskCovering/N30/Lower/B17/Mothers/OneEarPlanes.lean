module

public import DiskCovering.N30.Lower.B18.OriginalEarsTariff
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B18.OriginalEarsTariff
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.OneEar
open B18.OriginalEars

def prices : Fin 8→ℚ×ℚ:=![(0,4811/2500), (1/2,11979/5000), (1,28821/10000), (2,7739/2000), (3,24319/5000), (4,11721/2000), (6,7857/1000), (10,5927/500)]
def price (i : Fin 8) : ChordBill:=⟨0,(prices i).1,0.54,(prices i).2⟩

theorem chords_checked : ∀i,0≤(price i).quad ∧ cutTree (price i) 15 0 32768=true:=by native_decide

end DiskCovering.N30.Lower.B17.Mothers.OneEar
