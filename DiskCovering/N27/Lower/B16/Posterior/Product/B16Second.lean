module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Second

theorem closed (i : Fin DiskCovering.N27.PhaseClosure.B16WordFarkasTen.family.remaining.size)
    (outside : B16Context.word 10 DiskCovering.N27.PhaseClosure.B16WordFarkasTen.family.remaining[i.val] ∉ DiskCovering.N27.Posterior.Product.B16SecondArea.paid.val) :
    AtDomain 15 (B16Context.secondContext DiskCovering.N27.PhaseClosure.B16WordFarkasTen.family.remaining[i.val]).domain := by
  have h : lookupAt i=true := DiskCovering.N27.Posterior.Product.B16SecondLookup.each (Fin.cast frontier_size i)
  let key := DiskCovering.N27.PhaseClosure.B16WordFarkasTen.family.remaining[i.val]
  change coveredKey indices areaWords key = true at h
  rcases Bool.or_eq_true_iff.mp h with hk | hw
  · have hm : key ∈ indices := Array.mem_of_contains_eq_true hk
    exact certified.property _ (by simpa only [indices, List.mem_toArray] using hm)
  · have hm : B16Context.word 10 key ∈ areaWords := Array.mem_of_contains_eq_true hw
    exact (outside (by simpa only [areaWords, List.mem_toArray] using hm)).elim

end DiskCovering.N27.Posterior.Product.B16Second
