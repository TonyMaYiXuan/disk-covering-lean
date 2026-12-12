module

public import DiskCovering.N29.Lower.B16.K10.DiskWindow
meta import DiskCovering.N29.Lower.B16.K10.DiskWindow

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem retained : ∀ i:DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.tariff DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.input i.val= -1→indexed i:=by
  unfold indexed;native_decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem every_pattern : ∀ (r:Row) (f:Bool) (a:Shell) (k:Kind),covers r f a k :=by native_decide
private theorem word_props :
    ∀ r : Row, (∑ j : Shell, word r j) = 16 ∧ ∀ j : Shell, word r j ≤ 4 := by native_decide
private theorem base_rows : ∀ r : Row, checkedRowFast r = true := by native_decide
private theorem base_cycles : ∀ (r : Row) (e : Chord), checkedBase r e = true :=
  fun r e => checkedBase_of_rowFast (base_rows r) e
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem cycles : ∀ (r:Row) (f:Bool) (a:Shell) (e:Chord),checked r f a e=true:=
  fun r f a e => checked_of_base r (word_props r).1 (word_props r).2 f a e (base_cycles r e)
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
