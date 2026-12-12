module

public import DiskCovering.N28.Lower.B15.AnnularFans
public import DiskCovering.N28.Lower.Classification.AnnularCheck
meta import DiskCovering.N28.Lower.B15.AnnularFans
meta import DiskCovering.N28.Lower.Classification.AnnularCheck

@[expose] public section

namespace DiskCovering.N28.Lower.B15.AnnularFans.BaseRows

open Classification.AnnularCheck

private theorem shape000 : blockCheck 15 9 .nine15 DiskCovering.N28.Lower.B15.AnnularFans.Block000.certified = true := by
  native_decide

theorem checked : blocks.Forall (fun b => blockCheck 15 9 .nine15 b.2 = true) := by
  simp only [blocks, List.forall_cons]
  exact ⟨shape000, True.intro⟩

end DiskCovering.N28.Lower.B15.AnnularFans.BaseRows
