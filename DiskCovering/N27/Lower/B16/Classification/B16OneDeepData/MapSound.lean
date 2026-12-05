module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks

@[expose] public section

namespace DiskCovering.N27.Classification.B16OneDeepData

theorem maps_checked (i : Fin 7417) : (clauses i).check=true :=
  B16OneDeepMaps.original _ (B16OneDeepMasks.MapChecks.each i)

theorem domain_words (w : Fin 3522) (i : Fin 7417) (h : i∈domains w) : (clauses i).word=w :=
  of_decide_eq_true (List.all_eq_true.mp (B16OneDeepMasks.KeyChecks.each w) i h)

end DiskCovering.N27.Classification.B16OneDeepData
