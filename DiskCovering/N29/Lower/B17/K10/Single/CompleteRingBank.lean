module

public import DiskCovering.N29.Lower.B17.K10.Single.CompleteRingBlocks

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open Geometry.Basic (length)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
def rings:List Book:=RingBlocks.Block000.rows
theorem ringAudit : rings.length=17 ∧ rings.all (fun s=>s.valid && decide (s.key=421 ∧ s.swap=false) && s.leaves.all (accepted s))=true:=by
  exact RingBlocks.Block000.checked
attribute [irreducible] rings
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
