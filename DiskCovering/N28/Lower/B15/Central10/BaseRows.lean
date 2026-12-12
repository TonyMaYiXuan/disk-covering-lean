module

public import DiskCovering.N28.Lower.B15.Central10
public import DiskCovering.N28.Lower.Classification.AnnularCheck
meta import DiskCovering.N28.Lower.B15.Central10
meta import DiskCovering.N28.Lower.Classification.AnnularCheck

@[expose] public section

namespace DiskCovering.N28.Lower.B15.Central10.BaseRows

open Classification.AnnularCheck

private theorem shape000 : blockCheck 15 10 .b15 DiskCovering.N28.Lower.B15.Central10.Block000.certified = true := by
  native_decide

private theorem shape001 : blockCheck 15 10 .b15 DiskCovering.N28.Lower.B15.Central10.Block001.certified = true := by
  native_decide

private theorem shape002 : blockCheck 15 10 .b15 DiskCovering.N28.Lower.B15.Central10.Block002.certified = true := by
  native_decide

private theorem shape003 : blockCheck 15 10 .b15 DiskCovering.N28.Lower.B15.Central10.Block003.certified = true := by
  native_decide

private theorem shape004 : blockCheck 15 10 .b15 DiskCovering.N28.Lower.B15.Central10.Block004.certified = true := by
  native_decide

private theorem shape005 : blockCheck 15 10 .b15 DiskCovering.N28.Lower.B15.Central10.Block005.certified = true := by
  native_decide

theorem checked : blocks.Forall (fun b => blockCheck 15 10 .b15 b.2 = true) := by
  simp only [blocks, List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, True.intro⟩

end DiskCovering.N28.Lower.B15.Central10.BaseRows
