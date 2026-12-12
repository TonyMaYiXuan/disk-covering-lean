module

public import DiskCovering.N29.Lower.Residual.Nine.EarBook
meta import DiskCovering.N29.Lower.Residual.Nine.EarBook
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part00
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part01
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part02
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part03
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part04
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part05
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part06
public import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part07
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part00
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part01
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part02
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part03
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part04
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part05
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part06
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.Part07

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.One

def source : Option Source := read 1 (String.join [DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part00, DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part01, DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part02, DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part03, DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part04, DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part05, DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part06, DiskCovering.N29.Lower.Residual.Nine.EarBookOneParts.part07])
def samples : List (Nat × Kind) := [(0,.quadratic), (117,.cubic), (233,.area), (1781,.tight), (2303,.patch)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem input_identity : source.any (fun b =>
    b.ears==1 && b.index.size==4138 && b.templates.size==3661 &&
    samples.all (fun p => shape b p.1 && (lookup b p.1).any (fun q => q.1==p.2)))=true := by native_decide

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.One
