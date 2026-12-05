module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17NineLookup

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Nine

theorem closed (i : Fin 17551)
    (outside : DiskCovering.N27.PhaseClosure.B17ProductFinite.word 9 i.val ∉ omittedWords 9) :
    AtDomain 16 (DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine i.val).domain := by
  have h := DiskCovering.N27.Posterior.Product.B17NineLookup.each i
  let pos := address[i.val]?.getD 0
  by_cases ordinary : pos < 17551
  · have member : indices[pos]? = some i.val := by
      apply of_decide_eq_true
      simpa only [lookupAt, ← show pos = address[i.val]?.getD 0 from rfl, ite_eq_left ordinary] using h
    exact certified.property _ (by simpa [indices] using Array.mem_of_getElem? member)
  · have paid : thinWords[pos-17551]? = some (DiskCovering.N27.PhaseClosure.B17ProductFinite.word 9 i.val) := by
      apply of_decide_eq_true
      simpa only [lookupAt, ← show pos = address[i.val]?.getD 0 from rfl, ite_eq_right ordinary] using h
    exact (outside (by simpa [thinWords] using Array.mem_of_getElem? paid)).elim

end DiskCovering.N27.Posterior.Product.B17Nine
