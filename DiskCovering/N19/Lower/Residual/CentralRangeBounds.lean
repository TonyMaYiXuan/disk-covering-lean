module

public import DiskCovering.N19.Lower.Residual.CentralPrograms

@[expose] public section

/-! Rational enclosures of the original central programs. -/

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeGeometry

open DiskCovering.N19.Lower.Residual.Hexagon.CentralPrograms DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram Exact.Interval

def geometryBounds (r s c : Bounds) : List Bounds := runBounds geometry [r, s, c]

def Qbounds (r s c : Bounds) : Bounds := readBound (geometryBounds r s c) geometry_Q_index
def hBounds (r s c : Bounds) : Bounds := readBound (geometryBounds r s c) geometry_h_index
def mBounds (r s c : Bounds) : Bounds := readBound (geometryBounds r s c) geometry_m_index
def hhBounds (r s c : Bounds) : Bounds := readBound (geometryBounds r s c) geometry_hhRaw_index

def pointQbounds (m h : ℚ) : Bounds :=
  readBound (runBounds pointQ [pointBounds m, pointBounds h]) pointQ_Q_index

end DiskCovering.N19.Lower.Residual.Hexagon.CentralRangeGeometry
