module

public import DiskCovering.N29.Lower.B16.SmallEarPrice
meta import DiskCovering.N29.Lower.B16.SmallEarPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Price
open SixteenSmallEar.Price (feeAt)
def rate : ℚ := 23
def ordinary : ℚ := -1273/200
def coupled : ℚ := -15273/1000
def row (b : Bool) : Vector ℚ 48 := Vector.ofFn (fun i=>(List.finRange 48).foldl (fun a j=>min a (feeAt rate b i j)) 0)
def ordinaryRows := row false
def jumpRows := row true
def least (b : Bool) := if b then jumpRows else ordinaryRows
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoints : ∀ b (i j : Fin 48),(least b).get i≤feeAt rate b i j ∧
    (least b).get j≤feeAt rate b i j := by native_decide
theorem plain : ∀ i : Fin 48,ordinary≤(least false).get i := by native_decide
theorem shared : ∀ i : Fin 48,coupled≤(least true).get i+(least false).get i := by native_decide
theorem surplus : 38*(13/10:ℚ)<10*ordinary+2*coupled+rate*(2*(3141592/1000000)) := by
  norm_num [ordinary,coupled,rate]
end DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Price
