module

public import DiskCovering.N29.Lower.Residual.Nine.EarBook
meta import DiskCovering.N29.Lower.Residual.Nine.EarBook
public import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part00
public import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part01
public import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part02
public import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part03
public import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part04
public import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part05
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part00
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part01
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part02
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part03
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part04
meta import DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.Part05

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Two

def source : Option Source := read 2 (String.join [DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.part00, DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.part01, DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.part02, DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.part03, DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.part04, DiskCovering.N29.Lower.Residual.Nine.EarBookTwoParts.part05])
def samples : List (Nat × Kind) := [(0,.quadratic), (117,.cubic), (209,.area)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem input_identity : source.any (fun b =>
    b.ears==2 && b.index.size==7617 && b.templates.size==6675 &&
    samples.all (fun p => shape b p.1 && (lookup b p.1).any (fun q => q.1==p.2)))=true := by native_decide

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Two
