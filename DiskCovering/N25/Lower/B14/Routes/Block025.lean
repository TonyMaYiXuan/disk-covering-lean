module

public import DiskCovering.N25.Lower.Classification.B14WordCover
public import DiskCovering.N25.Lower.B14.Routes.Data
meta import DiskCovering.N25.Lower.B14.Routes.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B14.Routes.Block025

open Classification.B14WordCover

theorem actual_check : (Exact.Root.BoundedCompositions.checkAllWords 3 8 13) (checkTail (n:=8) (d:=1) rfl ticketsTen 1 0) = true := by
  native_decide

theorem covers : TailCovered (n:=8) (d:=1) rfl ticketsTen 1 0 :=
  tailCovered_of_check rfl ticketsTen 1 0 actual_check

end DiskCovering.N25.Lower.B14.Routes.Block025
