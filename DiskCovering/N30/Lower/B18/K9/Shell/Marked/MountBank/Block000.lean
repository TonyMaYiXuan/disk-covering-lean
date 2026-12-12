module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount
meta import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
open DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked (accepts candidates)

theorem goodMount00 : (candidates 0 0).all accepts=true := by native_decide
theorem goodMount01 : (candidates 0 1).all accepts=true := by native_decide
theorem goodMount02 : (candidates 0 2).all accepts=true := by native_decide
theorem goodMount03 : (candidates 0 3).all accepts=true := by native_decide
theorem goodMount04 : (candidates 0 4).all accepts=true := by native_decide
theorem goodMount05 : (candidates 0 5).all accepts=true := by native_decide
theorem goodMount06 : (candidates 0 6).all accepts=true := by native_decide
theorem goodMount07 : (candidates 0 7).all accepts=true := by native_decide
theorem goodMount08 : (candidates 0 8).all accepts=true := by native_decide
theorem first0 (j : Fin 9) : (candidates 0 j).all accepts=true := by
  fin_cases j
  · exact goodMount00
  · exact goodMount01
  · exact goodMount02
  · exact goodMount03
  · exact goodMount04
  · exact goodMount05
  · exact goodMount06
  · exact goodMount07
  · exact goodMount08

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
