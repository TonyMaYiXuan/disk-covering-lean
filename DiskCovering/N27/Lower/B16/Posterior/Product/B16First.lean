module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLookup

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16First

theorem closed (i : Fin DiskCovering.N27.PhaseClosure.B16WordFarkasNine.family.remaining.size)
    (outside : B16Context.word 9 DiskCovering.N27.PhaseClosure.B16WordFarkasNine.family.remaining[i.val] ∉ DiskCovering.N27.Posterior.Product.B16FirstArea.paid.val) :
    AtDomain 15 (B16Context.firstContext DiskCovering.N27.PhaseClosure.B16WordFarkasNine.family.remaining[i.val]).domain := by
  have h : lookupAt i=true := DiskCovering.N27.Posterior.Product.B16FirstLookup.each (Fin.cast frontier_size i)
  let key := DiskCovering.N27.PhaseClosure.B16WordFarkasNine.family.remaining[i.val]
  let pos := address[i.val]?.getD 1650
  change (if pos<825 then decide (indices[pos]?=some key)
    else decide (areaWords[pos-825]?=some (B16Context.word 9 key)))=true at h
  split at h
  · have hm : indices[pos]?=some key := of_decide_eq_true h
    exact certified.property _ (by simpa [indices] using Array.mem_of_getElem? hm)
  · have hm : areaWords[pos-825]?=some (B16Context.word 9 key) := of_decide_eq_true h
    exact (outside (by simpa [areaWords] using Array.mem_of_getElem? hm)).elim

end DiskCovering.N27.Posterior.Product.B16First
