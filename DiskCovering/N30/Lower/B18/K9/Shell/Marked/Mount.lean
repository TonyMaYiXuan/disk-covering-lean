module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Book

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked

def accepts (k : Input) := match mode k with
  | none=>true
  | some m=>
    let p:=chart m k
    let q:=transformed k p
    let i:=selected m q
    fits k p && decide (i<bank.val.size) && Planar.Phases.B18Actual.PhaseSites.attaches (physical q) (bank.val.getD i default)

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked
