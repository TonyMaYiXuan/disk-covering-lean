module

public import DiskCovering.N25.Lower.Classification.B14WordCover
public import DiskCovering.N25.Lower.B14.Routes.Data
meta import DiskCovering.N25.Lower.B14.Routes.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B14.Routes.Block015

open Classification.B14WordCover

theorem actual_check : (Exact.Root.BoundedCompositions.checkAllWords 3 7 10) (checkTail (n:=7) (d:=2) rfl ticketsNine 2 2) = true := by
  native_decide

theorem covers : TailCovered (n:=7) (d:=2) rfl ticketsNine 2 2 :=
  tailCovered_of_check rfl ticketsNine 2 2 actual_check

end DiskCovering.N25.Lower.B14.Routes.Block015
