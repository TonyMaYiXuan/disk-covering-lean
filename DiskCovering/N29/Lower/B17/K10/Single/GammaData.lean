module

public import DiskCovering.N29.Lower.B17.K10.Single.EightSupport
meta import DiskCovering.N29.Lower.B17.K10.Single.EightSupport

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Gamma
open Fan.B17Unit22.FanScalar Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
abbrev Mode:=Fin 4
def areaWeight : Vector ℚ 4:=#v[(0/1),(1/4),(11/25),(3/5)]
def edgeWeight : Vector ℚ 4:=#v[(1/3),(6/25),(3/20),(3/25)]
def roof : Vector ℚ 4:=#v[(29/50000000),(716961/100000000),(493287/10000000),(727423/4000000)]
def input (i:Mode):ℚ:=max (areaWeight.get i) (1/100)
def coeff (i:Mode):Coeff:=⟨edgeWeight.get i/input i,1/input i,1⟩
def bin (i:Fin 256):Band:=⟨(i.val:ℚ)/256,((i.val:ℚ)+1)/256⟩
theorem checked : ∀ i:Mode,0 < input i ∧ 0≤areaWeight.get i ∧ 0≤edgeWeight.get i ∧ 0≤roof.get i ∧
    ∀ j:Fin 256,(bin j).ok ∧ input i*priceAt samples (coeff i) (bin j) 0≤roof.get i:=by native_decide
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Gamma
