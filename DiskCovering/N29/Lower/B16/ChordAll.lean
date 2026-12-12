module

public import DiskCovering.N29.Lower.B16.ChordPrice
meta import DiskCovering.N29.Lower.B16.ChordPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
def rest := (List.finRange 512).all fun j => test false j && (if j=73 then true else test true j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table : rest=true := by native_decide
theorem fees (b : Bool) (j : Fin 512) : test b j=true := by
  obtain ⟨normal,endpoint⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table j (List.mem_finRange j))
  cases b
  · exact normal
  · by_cases h : j=73
    · simpa only [h] using first_price
    · simpa only [h,ite_false] using endpoint
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
