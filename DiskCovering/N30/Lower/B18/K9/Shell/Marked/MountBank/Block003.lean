module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount
meta import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
open DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked (accepts candidates)

theorem goodMount30 : (candidates 3 0).all accepts=true := by native_decide
theorem goodMount31 : (candidates 3 1).all accepts=true := by native_decide
theorem goodMount32 : (candidates 3 2).all accepts=true := by native_decide
theorem goodMount33 : (candidates 3 3).all accepts=true := by native_decide
theorem goodMount34 : (candidates 3 4).all accepts=true := by native_decide
theorem goodMount35 : (candidates 3 5).all accepts=true := by native_decide
theorem goodMount36 : (candidates 3 6).all accepts=true := by native_decide
theorem goodMount37 : (candidates 3 7).all accepts=true := by native_decide
theorem goodMount38 : (candidates 3 8).all accepts=true := by native_decide
theorem first3 (j : Fin 9) : (candidates 3 j).all accepts=true := by
  fin_cases j
  · exact goodMount30
  · exact goodMount31
  · exact goodMount32
  · exact goodMount33
  · exact goodMount34
  · exact goodMount35
  · exact goodMount36
  · exact goodMount37
  · exact goodMount38

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
