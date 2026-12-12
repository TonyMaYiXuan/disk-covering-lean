module

public import DiskCovering.N29.Lower.Residual.Bridge.TerminalPrice
public import DiskCovering.N29.Lower.Residual.Bridge.TerminalCirculantData
meta import DiskCovering.N29.Lower.Residual.Bridge.TerminalPrice
meta import DiskCovering.N29.Lower.Residual.Bridge.TerminalCirculantData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
noncomputable section

def decoded3300 := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode pairs3300).getD #[]
def projected3300 (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) : ℚ×ℚ :=
  let j := 2*(17*p.1.val+p.2.val)
  ((decoded3300.getD j 0:ℚ)/10^12,(decoded3300.getD (j+1) 0:ℚ)/10^12)

/- This source loses both real-only subtests. The 124-term bound uses
the true shell, both polygon budgets and the four original signed circulants. -/
theorem checked3300 : test 3300 971 .quartic projected3300=true :=
  testQuarticFast_sound 3300 971 projected3300 (by native_decide)

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
