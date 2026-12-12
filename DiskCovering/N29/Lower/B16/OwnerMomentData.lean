module

public import DiskCovering.N29.Lower.Classification.TenInnerReplay
meta import DiskCovering.N29.Lower.Classification.TenInnerReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenMoment
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
/- Original B16.owner_norm_floor and Block000[0], a62d7ad432c568ccbcb25145627b17621dd80fdc3eca3e270981538d4df81462 -/
def q : ℚ := 3609/800
def slope : ℚ := 173/10000
def intercept : ℚ := -7341/100000
def cell (j : Fin 1024) : Bounds := ⟨q-1+(j.val:ℚ)/1024,q-1+((j.val:ℚ)+1)/1024⟩
def checked (j : Fin 1024) : Bool :=
  let V := cell j
  let a := angleRow V q
  a.check V q && decide (a.upper-slope*V.lo^2≤ intercept)
theorem sample : checked 448=true := by native_decide
set_option maxHeartbeats 0 in
theorem all_cells : ∀ j,checked j=true := by native_decide
end DiskCovering.N29.Lower.B16.Classification.SixteenMoment
