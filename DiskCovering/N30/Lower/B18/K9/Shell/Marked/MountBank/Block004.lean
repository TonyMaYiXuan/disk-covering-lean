module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount
meta import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
open DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked (accepts candidates)

theorem goodMount40 : (candidates 4 0).all accepts=true := by native_decide
theorem goodMount41 : (candidates 4 1).all accepts=true := by native_decide
theorem goodMount42 : (candidates 4 2).all accepts=true := by native_decide
theorem goodMount43 : (candidates 4 3).all accepts=true := by native_decide
theorem goodMount44 : (candidates 4 4).all accepts=true := by native_decide
theorem goodMount45 : (candidates 4 5).all accepts=true := by native_decide
theorem goodMount46 : (candidates 4 6).all accepts=true := by native_decide
theorem goodMount47 : (candidates 4 7).all accepts=true := by native_decide
theorem goodMount48 : (candidates 4 8).all accepts=true := by native_decide
theorem first4 (j : Fin 9) : (candidates 4 j).all accepts=true := by
  fin_cases j
  · exact goodMount40
  · exact goodMount41
  · exact goodMount42
  · exact goodMount43
  · exact goodMount44
  · exact goodMount45
  · exact goodMount46
  · exact goodMount47
  · exact goodMount48

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
