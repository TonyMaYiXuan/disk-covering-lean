module

public import DiskCovering.N27.Lower.Classification.OneDeepAuxiliary
meta import DiskCovering.N27.Lower.Classification.OneDeepAuxiliary
public import DiskCovering.N27.Lower.Classification.OneDeepRows
meta import DiskCovering.N27.Lower.Classification.OneDeepRows

@[expose] public section

namespace DiskCovering.N27.Lower.Classification.OneDeepAuxiliaryData
open DiskCovering.N27.Lower.Classification.OneDeepRows DiskCovering.N27.Lower.Classification.OneDeepPriceChecker

def angles : Fin 10 → List ℚ := ![
  [(182603611 / 500000000), (3520551 / 10000000), (33983691 / 100000000), (164227309 / 500000000)],
  [(3520551 / 10000000), (33983691 / 100000000)],
  [(35850769 / 100000000), (3520551 / 10000000), (172917869 / 500000000), (33983691 / 100000000), (334046847 / 1000000000)],
  [(35850769 / 100000000), (3520551 / 10000000), (172917869 / 500000000), (33983691 / 100000000), (334046847 / 1000000000), (164227309 / 500000000)],
  [(35850769 / 100000000), (3520551 / 10000000), (172917869 / 500000000), (33983691 / 100000000), (334046847 / 1000000000), (164227309 / 500000000)],
  [(186084267 / 500000000), (182603611 / 500000000), (35850769 / 100000000), (3520551 / 10000000), (172917869 / 500000000), (33983691 / 100000000), (334046847 / 1000000000), (164227309 / 500000000), (16152503 / 50000000)],
  [(182603611 / 500000000), (3520551 / 10000000), (33983691 / 100000000), (164227309 / 500000000), (39727963 / 125000000)],
  [(182603611 / 500000000), (3520551 / 10000000), (33983691 / 100000000), (164227309 / 500000000)],
  [(182603611 / 500000000), (3520551 / 10000000), (33983691 / 100000000), (164227309 / 500000000)],
  [(182603611 / 500000000), (3520551 / 10000000), (33983691 / 100000000), (164227309 / 500000000)] ]

theorem actual_check : ∀ i : Fin 10, DiskCovering.N27.Lower.Classification.OneDeepAuxiliary.check (rows i) (angles i) = true := by
  native_decide

theorem price (i : Fin 10) {t : ℝ} (ht : 0 < t) :
    radialValue (rows i).radial t ≤ ((rows i).outerLimit : ℝ) :=
  DiskCovering.N27.Lower.Classification.OneDeepAuxiliary.sound (actual_check i) ht

theorem outer_nonnegative (i : Fin 10) : (0 : ℝ) ≤ (rows i).outerLimit := by
  fin_cases i <;> norm_num [rows]

end DiskCovering.N27.Lower.Classification.OneDeepAuxiliaryData
