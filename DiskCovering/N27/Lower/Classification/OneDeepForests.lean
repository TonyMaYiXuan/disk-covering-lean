module

public import DiskCovering.N27.Lower.Classification.OneDeepData.Row00
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row01
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row02
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row03
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row04
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row05
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row06
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row07
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row08
public import DiskCovering.N27.Lower.Classification.OneDeepData.Row09
public import DiskCovering.N27.Lower.Classification.OneDeepPriceTail

@[expose] public section

/-! All ten actual complete price forests.  The finite cover and its
same-parameter pointwise theorem are both discharged by actual data. -/
namespace DiskCovering.N27.Classification.OneDeepForests
open OneDeepPriceChecker OneDeepRows _root_.DiskCovering.Interval

theorem exists_certificate (i : Fin 10) :
    ∃ c : Certificate, c.check (rows i) = true := by
  fin_cases i
  · exact OneDeepData.Row00.exists_certificate
  · exact OneDeepData.Row01.exists_certificate
  · exact OneDeepData.Row02.exists_certificate
  · exact OneDeepData.Row03.exists_certificate
  · exact OneDeepData.Row04.exists_certificate
  · exact OneDeepData.Row05.exists_certificate
  · exact OneDeepData.Row06.exists_certificate
  · exact OneDeepData.Row07.exists_certificate
  · exact OneDeepData.Row08.exists_certificate
  · exact OneDeepData.Row09.exists_certificate

theorem joint (i : Fin 10) {m : ℕ}
    (hm : m = 1 ∨ (m = 2 ∧ (rows i).doubles ≠ 0))
    {o t s v : ℝ} (ho : Contains ownerBox o) (ht : (shellLower : ℝ) ≤ t)
    (hv : ((rows i).low : ℝ) ≤ v ∧ v ≤ ((rows i).high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) (hrods : o ≤ t + 2) :
    jointValue (rows i) m o t s v < (limit (rows i) m : ℝ) := by
  obtain ⟨c, hc⟩ := exists_certificate i
  exact c.joint_full hc hm ho ht hv hs htriangle hrods

theorem outer (i : Fin 10) {o : ℝ} (ho : Contains ownerBox o) :
    ownerValue (rows i) o < ((rows i).outerLimit : ℝ) := by
  obtain ⟨c, hc⟩ := exists_certificate i
  exact c.outer_sound hc ho

end DiskCovering.N27.Classification.OneDeepForests
