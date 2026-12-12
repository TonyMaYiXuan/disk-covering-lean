module

public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLookup.Group000
public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstLookup.Group001
public import DiskCovering.N27.Lower.B16.Posterior.Product.SecondLookup.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.SecondLookup.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLookup

theorem valid : Residual.Posterior.Product.Ranges.Valid First.B16First.lookup 0 825 :=
  (Residual.Posterior.Product.Ranges.append FirstLookup.B16FirstLookup.Group000.valid FirstLookup.B16FirstLookup.Group001.valid)

theorem each (i : Fin 825) : First.B16First.lookup i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLookup
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup

theorem valid : Residual.Posterior.Product.Ranges.Valid Second.B16Second.lookup 0 5326 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append SecondLookup.B16SecondLookup.Group000.valid SecondLookup.B16SecondLookup.Group001.valid) (Residual.Posterior.Product.Ranges.append SecondLookup.B16SecondLookup.Group002.valid (Residual.Posterior.Product.Ranges.append SecondLookup.B16SecondLookup.Group003.valid SecondLookup.B16SecondLookup.Group004.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append SecondLookup.B16SecondLookup.Group005.valid SecondLookup.B16SecondLookup.Group006.valid) (Residual.Posterior.Product.Ranges.append SecondLookup.B16SecondLookup.Group007.valid (Residual.Posterior.Product.Ranges.append SecondLookup.B16SecondLookup.Group008.valid SecondLookup.B16SecondLookup.Group009.valid))))

theorem each (i : Fin 5326) : Second.B16Second.lookup i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.B16First
open First.B16First (address areaWords certified frontier_size indices lookupAt)
open Residual.Posterior.Product (AtDomain)

theorem closed (i : Fin PhaseClosure.B16WordFarkasNine.family.remaining.size)
    (outside : DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 9 PhaseClosure.B16WordFarkasNine.family.remaining[i.val] ∉ DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea.paid.val) :
    AtDomain 15 (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext PhaseClosure.B16WordFarkasNine.family.remaining[i.val]).domain := by
  have h : lookupAt i=true := DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstLookup.each (Fin.cast frontier_size i)
  let key := PhaseClosure.B16WordFarkasNine.family.remaining[i.val]
  let pos := address[i.val]?.getD 1650
  change (if pos<825 then decide (indices[pos]?=some key)
    else decide (areaWords[pos-825]?=some (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 9 key)))=true at h
  split at h
  · have hm : indices[pos]?=some key := of_decide_eq_true h
    exact certified.property _ (by simpa [indices] using Array.mem_of_getElem? hm)
  · have hm : areaWords[pos-825]?=some (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 9 key) := of_decide_eq_true h
    exact (outside (by simpa [areaWords] using Array.mem_of_getElem? hm)).elim

end DiskCovering.N27.Lower.B16.Posterior.Product.B16First
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.B16Second
open Second.B16Second (areaWords certified coveredKey frontier_size indices lookupAt)
open Residual.Posterior.Product (AtDomain)

theorem closed (i : Fin PhaseClosure.B16WordFarkasTen.family.remaining.size)
    (outside : DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 10 PhaseClosure.B16WordFarkasTen.family.remaining[i.val] ∉ DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.paid.val) :
    AtDomain 15 (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext PhaseClosure.B16WordFarkasTen.family.remaining[i.val]).domain := by
  have h : lookupAt i=true := DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondLookup.each (Fin.cast frontier_size i)
  let key := PhaseClosure.B16WordFarkasTen.family.remaining[i.val]
  change coveredKey indices areaWords key = true at h
  rcases Bool.or_eq_true_iff.mp h with hk | hw
  · have hm : key ∈ indices := Array.mem_of_contains_eq_true hk
    exact certified.property _ (by simpa only [indices, List.mem_toArray] using hm)
  · have hm : DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 10 key ∈ areaWords := Array.mem_of_contains_eq_true hw
    exact (outside (by simpa only [areaWords, List.mem_toArray] using hm)).elim

end DiskCovering.N27.Lower.B16.Posterior.Product.B16Second
end
