module

public import DiskCovering.N29.Lower.B15.Four.Witness
meta import DiskCovering.N29.Lower.B15.Four.Witness

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
open Geometry.Basic (length)

def skeleton (k : Fin 4):=(List.finRange (sourceWalk.get k).length).all fun p=>(List.range 3).all fun t=>chamber k p (8+t)

theorem first : chamber 1 ⟨0,by decide⟩ 10=true:=by native_decide

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
