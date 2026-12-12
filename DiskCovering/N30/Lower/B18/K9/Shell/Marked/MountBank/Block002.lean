module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount
meta import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
open DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked (accepts candidates)

theorem goodMount20 : (candidates 2 0).all accepts=true := by native_decide
theorem goodMount21 : (candidates 2 1).all accepts=true := by native_decide
theorem goodMount22 : (candidates 2 2).all accepts=true := by native_decide
theorem goodMount23 : (candidates 2 3).all accepts=true := by native_decide
theorem goodMount24 : (candidates 2 4).all accepts=true := by native_decide
theorem goodMount25 : (candidates 2 5).all accepts=true := by native_decide
theorem goodMount26 : (candidates 2 6).all accepts=true := by native_decide
theorem goodMount27 : (candidates 2 7).all accepts=true := by native_decide
theorem goodMount28 : (candidates 2 8).all accepts=true := by native_decide
theorem first2 (j : Fin 9) : (candidates 2 j).all accepts=true := by
  fin_cases j
  · exact goodMount20
  · exact goodMount21
  · exact goodMount22
  · exact goodMount23
  · exact goodMount24
  · exact goodMount25
  · exact goodMount26
  · exact goodMount27
  · exact goodMount28

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
