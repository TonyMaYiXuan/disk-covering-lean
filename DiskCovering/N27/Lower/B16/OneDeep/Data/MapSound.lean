module

public import DiskCovering.N27.Lower.B16.OneDeep.Masks.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B16.OneDeep.Data.Classification.B16OneDeepData

theorem maps_checked (i : Fin 7417) : (clauses i).check=true :=
  DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepMaps.original _ (Masks.Classification.B16OneDeepMasks.MapChecks.each i)

theorem domain_words (w : Fin 3522) (i : Fin 7417) (h : i∈domains w) : (clauses i).word=w :=
  of_decide_eq_true (List.all_eq_true.mp (Masks.Classification.B16OneDeepMasks.KeyChecks.each w) i h)

end DiskCovering.N27.Lower.B16.OneDeep.Data.Classification.B16OneDeepData
