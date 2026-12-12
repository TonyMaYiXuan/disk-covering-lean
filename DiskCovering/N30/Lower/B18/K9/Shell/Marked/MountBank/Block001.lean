module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount
meta import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
open DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked (accepts candidates)

theorem goodMount10 : (candidates 1 0).all accepts=true := by native_decide
theorem goodMount11 : (candidates 1 1).all accepts=true := by native_decide
theorem goodMount12 : (candidates 1 2).all accepts=true := by native_decide
theorem goodMount13 : (candidates 1 3).all accepts=true := by native_decide
theorem goodMount14 : (candidates 1 4).all accepts=true := by native_decide
theorem goodMount15 : (candidates 1 5).all accepts=true := by native_decide
theorem goodMount16 : (candidates 1 6).all accepts=true := by native_decide
theorem goodMount17 : (candidates 1 7).all accepts=true := by native_decide
theorem goodMount18 : (candidates 1 8).all accepts=true := by native_decide
theorem first1 (j : Fin 9) : (candidates 1 j).all accepts=true := by
  fin_cases j
  · exact goodMount10
  · exact goodMount11
  · exact goodMount12
  · exact goodMount13
  · exact goodMount14
  · exact goodMount15
  · exact goodMount16
  · exact goodMount17
  · exact goodMount18

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.B18Actual.NineMarked
