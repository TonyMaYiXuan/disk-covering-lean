module

public import DiskCovering.N29.Lower.B15.Bridge.WordWindow
meta import DiskCovering.N29.Lower.B15.Bridge.WordWindow

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Lift
open Residual.Bridge.Receiver.BridgeLeaf (steps)
open scoped Classical
noncomputable section
abbrev I := Fin 15
/-- Source handover i lies after canonical owner i, including a reflected
canonical labeling. A uses starting points of the original owner cells. -/
def endpoint (rev : Bool) (shift i : I) : I := if rev then shift-i else shift+i+1
def first (rev : Bool) (shift i j : I) := endpoint rev shift (if rev then j else i)
def last (rev : Bool) (shift i j : I) := endpoint rev shift (if rev then i else j)
def arc (u : I→ℝ) (i j : I) := u j-u i+(DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap i j:ℝ)
def lift (u : I→ℝ) (f : Bool) (s i : I) := arc u (first f s 0 i) (last f s 0 i)

private theorem cocycle : ∀ f s i j,
    DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap (first f s 0 j) (last f s 0 j)-DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap (first f s 0 i) (last f s 0 i)+
    DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap i j=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap (first f s i j) (last f s i j) := by native_decide
theorem step_count : ∀ f s i j,steps (first f s i j) (last f s i j)=steps i j := by decide

theorem lift_arc (u : I→ℝ) (f : Bool) (s i j : I) :
    arc (lift u f s) i j=arc u (first f s i j) (last f s i j) := by
  have C : (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap (first f s 0 j) (last f s 0 j):ℝ)-
      (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap (first f s 0 i) (last f s 0 i):ℝ)+(DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap i j:ℝ)=
      (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Window.wrap (first f s i j) (last f s i j):ℝ) := by exact_mod_cast cocycle f s i j
  cases f <;> simp only [arc,lift,first,last,Bool.false_eq_true,ite_false,ite_true] at C ⊢ <;> linarith only [C]

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Lift
