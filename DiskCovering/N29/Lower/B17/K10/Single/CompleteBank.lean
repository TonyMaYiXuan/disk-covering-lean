module

public import DiskCovering.N29.Lower.B17.K10.Single.CompleteBlocks

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open Geometry.Basic (length)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
def book:List Chart:=Blocks.Block000.rows
theorem checked : book.length=7 ∧ book.all Chart.valid=true:=by
  exact Blocks.Block000.checked
attribute [irreducible] book
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
