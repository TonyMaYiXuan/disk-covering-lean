module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinRoute
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinRoute
public import DiskCovering.N29.Lower.B17.K10.Zero.PriorDegrees
meta import DiskCovering.N29.Lower.B17.K10.Zero.PriorDegrees
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.TwinFive
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high)
open DiskCovering.Exact.Certificate
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open scoped BigOperators Classical

def data : CompactStream.Payload := ⟨471, String.intercalate "" [
    "00C1&7XSm,7#J8B10xt10ssI2!Z[pl16feP;5JQM0O.f4)eIelRtuN]VE~.g3-_M+3uQ2eFn~?A*Z?N,:V?-n.wFPw2yws:hyd0=1*#ZBP]J56Q8^Du1-etK",
    ";1mM9!k[0C06HB^!zvh2Xk7pm0?!ucVKgqlVIeTe5CU$:3w1D.DTKgaCBpz)m-%]MI~Yw1v4p=(gwX(NKq14SFvwvwKFDDqO]/&A2=EP2KofOCVITlBhykpq",
    "z-[eN081f+c;:1O!eBrKVJ-I-1%M)[1F9HHQwnELOaW.!9Wcsa*,R*aCol/6:4rlJ$YDePDF8(,VP+i+fF&=frPT~5L1!Qd0E=B?Jy3!I9E1;zPN+c+K:%IA",
    "$N-]kI++Dq&,;&f000"
  ]⟩
def layouts : Array ℤ := data.decode.getD #[]
def site (k : Fin 471) (u : Node 0) : Fin 12 :=
  if u=left 0 then 10 else if u=right 0 then 11 else
    ⟨((layouts.getD k.val 0).toNat/16^u.val%16)%12,Nat.mod_lt _ (by decide)⟩

theorem cards : ∀ k : Fin 471,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=5 →
    Function.Injective (site k) ∧ ∀ j : Face 0,(vertices 0 j).image (site k)∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model k := by native_decide

theorem row_price : (0:ℚ)≤apex 0 false+apex 0 true ∧
    (∑ j : Face 0,Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.limit 0 j)-2*(3141592/1000000)*(apex 0 false+apex 0 true) <
      8*(12990381056/10000000000)-9/10 := by native_decide

attribute [irreducible] data layouts
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.TwinFive
