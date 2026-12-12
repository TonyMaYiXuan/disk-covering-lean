module

public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Sources
meta import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Sources
public import DiskCovering.N27.Lower.Residual.CompactPathMoment
meta import DiskCovering.N27.Lower.Residual.CompactPathMoment
public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Catalog.Part00
meta import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Catalog.Part00
public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Catalog.Part01
meta import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Catalog.Part01

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Residual.B16PathMoment
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.N27.Lower.Residual (Data)
open DiskCovering.Geometry.Basic (length)
def code : String := Catalog.Residual.B16PathMoment.Part0.code ++ Catalog.Residual.B16PathMoment.Part1.code
def parsed := DiskCovering.N27.Lower.Residual.CompactPathMoment.decode 16 Sources.lookup code
def rows := parsed.getD []
theorem format_checked : parsed.isSome = true := by native_decide
theorem length_checked : rows.length = 5 := by native_decide
theorem checked : DiskCovering.N27.Lower.Residual.CompactPathMoment.check rows = true := by native_decide
def entries (i : Fin 5) : DiskCovering.N27.Lower.Residual.PathMomentPhysical.Entry 16 :=
  rows.get ⟨i.val, by simpa only [length_checked] using i.isLt⟩
abbrev originalData := Sources.data
def data (i : Fin 5) : Data := DiskCovering.N27.Lower.Residual.CompactPathMoment.augment (originalData i)
theorem data_binding (i : Fin 5) : data i = (entries i).certificate.augmentation := by
  have h : (List.finRange 5).all (fun j => decide (data j = (entries j).certificate.augmentation)) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
theorem original_binding (i : Fin 5) : originalData i = (entries i).certificate.network.data := by
  have h : (List.finRange 5).all (fun j => decide (originalData j = (entries j).certificate.network.data)) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
theorem actual_check (i : Fin 5) : (entries i).certificate.check (upperRadiusQ^2) = true := by
  apply DiskCovering.N27.Lower.Residual.CompactPathMoment.checked_member checked
  exact List.get_mem rows _

theorem excluded {R : ℝ} (C : DiskCovering.N27.Lower.Classification.ActualCompetitor R)
    (hc : C.ownerCycle.count=16) (i : Fin 5)
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data 16) (hf : frame.Valid)
    (I : DiskCovering.N27.Lower.Residual.CompetitorGeometry.FramedIncidence C hc (data i) frame) : False :=
  (entries i).certificate.excluded (actual_check i) C hc frame hf
    (by simpa only [data_binding i] using I)

end DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.PathMoment.Residual.B16PathMoment
