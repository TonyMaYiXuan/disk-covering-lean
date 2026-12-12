module

public import DiskCovering.Exact.Interval.Interval

@[expose] public section

/-! Exact inputs shared by the central tree and the trigonometric checks. -/

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigTable

open Exact.Interval

structure Entry where
  argument : ℚ
  bounds : Bounds
  deriving DecidableEq, Repr

end DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigTable
