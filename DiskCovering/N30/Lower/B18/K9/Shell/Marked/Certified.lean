module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.Block000
public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.Block001
public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.Block002
public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.Block003
public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.MountBank.Block004

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked
open MountBank.B18Actual.NineMarked (first0 first1 first2 first3 first4)

theorem complete (a : Fin 5) (j : Fin 9) : (candidates a j).all accepts=true := by
  fin_cases a
  · exact first0 j
  · exact first1 j
  · exact first2 j
  · exact first3 j
  · exact first4 j

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked
