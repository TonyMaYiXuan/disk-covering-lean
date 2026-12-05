module

public import DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMapsData
meta import DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMapsData

@[expose] public section


/-! Evaluated original-map gates. The source family already proves each
whole-domain actual exclusion. A canonical actual OII relabel supplies
the remaining geometric map, with one composed owner/anchor frame. -/
namespace DiskCovering.N27.PhaseClosure.B16SupportPhaseBatchMaps
open B16SupportSourceMaps Residual Residual.SourceGraphTransport Classification
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem rows_size : B16SupportPhaseBatchMapsData.rows.size = 5636 := by native_decide
def row (i : Fin 5636) : Row :=
  B16SupportPhaseBatchMapsData.rows[i.val]'(by rw [rows_size]; exact i.isLt)
theorem checked : B16SupportSourceMaps.check row = true := by native_decide
theorem each_checked (i : Fin 5636) : (row i).check = true :=
  checked_entry row checked i
theorem actual_excluded (i : Fin 5636) (outer : Fin 16) (reverse : Bool)
    (actual : Target 16 27)
    (relabel : FrameGraphTransport.Relabel (row i).target actual outer reverse)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = 16}
    (I : Realization C hcount actual) : False :=
  (row i).actual_excluded (each_checked i) outer reverse actual relabel I



end DiskCovering.N27.PhaseClosure.B16SupportPhaseBatchMaps
