module

public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Catalog
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.TenExtra.Catalog
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual

@[expose] public section

/-! Fixed ordinary source IDs for the complete B14 ten-shell reduction.
The original 556 entries are unchanged. The 103 raw folded support sources
occupy IDs 556 through 658 and retain all original physical labels. -/
namespace DiskCovering.N27.Residual.B14TenSources

def entries : Fin 659 → GeneralOrdinaryPhysical.Entry 14 :=
  Fin.addCases (m := 556) (n := 103) AdditionalOrdinary.B14Ten.entries AdditionalOrdinary.B14TenExtra.entries
def data : Fin 659 → Data :=
  Fin.addCases (m := 556) (n := 103) AdditionalOrdinary.B14Ten.data AdditionalOrdinary.B14TenExtra.data

theorem data_binding (i : Fin 659) : data i = (entries i).certificate.data := by
  refine Fin.addCases (m := 556) (n := 103) ?_ ?_ i
  · intro j
    have selected : entries (Fin.castAdd 103 j) = AdditionalOrdinary.B14Ten.entries j := by
      simp only [entries, Fin.addCases_left]
    rw [selected]
    simpa only [data, Fin.addCases_left] using AdditionalOrdinary.B14Ten.data_binding j
  · intro j
    have selected : entries (Fin.natAdd 556 j) = AdditionalOrdinary.B14TenExtra.entries j := by
      simp only [entries, Fin.addCases_right]
    rw [selected]
    simpa only [data, Fin.addCases_right] using AdditionalOrdinary.B14TenExtra.data_binding j

theorem actual_check (i : Fin 659) : (entries i).check (upperRadiusQ^2)=true := by
  refine Fin.addCases (m := 556) (n := 103) ?_ ?_ i
  · intro j
    simpa only [entries, Fin.addCases_left] using AdditionalOrdinary.B14Ten.actual_check j
  · intro j
    simpa only [entries, Fin.addCases_right] using AdditionalOrdinary.B14TenExtra.actual_check j

noncomputable section
theorem excluded {R : ℝ} (C : Classification.ActualCompetitor R)
    (hc : C.ownerCycle.count=14) (i : Fin 659)
    (frame : Exact.CyclicAngleTransport.Data 14) (hf : frame.Valid)
    (I : CompetitorGeometry.FramedIncidence C hc (data i) frame) : False :=
  GeneralOrdinaryActual.excluded C hc (entries i) (actual_check i) frame hf
    (by simpa only [data_binding i] using I)
end
end DiskCovering.N27.Residual.B14TenSources
