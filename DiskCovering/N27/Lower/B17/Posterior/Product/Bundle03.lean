module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.Part01
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17NineLookup.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17NineLookup.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.lookupAt 0 2994 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group000.valid (Residual.Posterior.Product.Ranges.append Group001.valid Group002.valid)) (Residual.Posterior.Product.Ranges.append Group003.valid (Residual.Posterior.Product.Ranges.append Group004.valid Group005.valid)))

theorem each (i : Fin 2994) : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.lookupAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17NineLookup

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.lookupAt 0 17551 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group000.valid (Residual.Posterior.Product.Ranges.append Group001.valid Group002.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group003.valid Group004.valid) (Residual.Posterior.Product.Ranges.append Group005.valid Group006.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group007.valid Group008.valid) (Residual.Posterior.Product.Ranges.append Group009.valid Group010.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group011.valid Group012.valid) (Residual.Posterior.Product.Ranges.append Group013.valid Group014.valid)))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group015.valid Group016.valid) (Residual.Posterior.Product.Ranges.append Group017.valid Group018.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group019.valid Group020.valid) (Residual.Posterior.Product.Ranges.append Group021.valid Group022.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group023.valid Group024.valid) (Residual.Posterior.Product.Ranges.append Group025.valid Group026.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group027.valid Group028.valid) (Residual.Posterior.Product.Ranges.append Group029.valid Group030.valid)))))

theorem each (i : Fin 17551) : DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.lookupAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.B17NineLookup
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight
open Residual.Posterior.Product (AtDomain)

theorem closed (i : Fin 2994)
    (outside : PhaseClosure.B17ProductFinite.word 8 i.val ∉ omittedWords 8) :
    AtDomain 16 (PhaseClosure.B17ProductFinite.contextEight i.val).domain := by
  have h := DiskCovering.N27.Lower.B17.Posterior.Product.B17EightLookup.each i
  let pos := address[i.val]?.getD 0
  by_cases ordinary : pos < 2994
  · have member : indices[pos]? = some i.val := by
      apply of_decide_eq_true
      simpa only [lookupAt, ← show pos = address[i.val]?.getD 0 from rfl, ite_eq_left ordinary] using h
    exact certified.property _ (by simpa [indices] using Array.mem_of_getElem? member)
  · have paid : thinWords[pos-2994]? = some (PhaseClosure.B17ProductFinite.word 8 i.val) := by
      apply of_decide_eq_true
      simpa only [lookupAt, ← show pos = address[i.val]?.getD 0 from rfl, ite_eq_right ordinary] using h
    exact (outside (by simpa [thinWords] using Array.mem_of_getElem? paid)).elim

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine
open Residual.Posterior.Product (AtDomain)

theorem closed (i : Fin 17551)
    (outside : PhaseClosure.B17ProductFinite.word 9 i.val ∉ omittedWords 9) :
    AtDomain 16 (PhaseClosure.B17ProductFinite.contextNine i.val).domain := by
  have h := DiskCovering.N27.Lower.B17.Posterior.Product.B17NineLookup.each i
  let pos := address[i.val]?.getD 0
  by_cases ordinary : pos < 17551
  · have member : indices[pos]? = some i.val := by
      apply of_decide_eq_true
      simpa only [lookupAt, ← show pos = address[i.val]?.getD 0 from rfl, ite_eq_left ordinary] using h
    exact certified.property _ (by simpa [indices] using Array.mem_of_getElem? member)
  · have paid : thinWords[pos-17551]? = some (PhaseClosure.B17ProductFinite.word 9 i.val) := by
      apply of_decide_eq_true
      simpa only [lookupAt, ← show pos = address[i.val]?.getD 0 from rfl, ite_eq_right ordinary] using h
    exact (outside (by simpa [thinWords] using Array.mem_of_getElem? paid)).elim

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine
end
