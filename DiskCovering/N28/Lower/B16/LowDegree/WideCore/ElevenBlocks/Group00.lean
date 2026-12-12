module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router

@[expose] public section
namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block000

def data : Exact.Certificate.CompactData.Payload := ⟨157, "6 b 0 0 2 1 2 1 2 @1,4 b 0 3 6 9 c f i l o r u 0 0 @q,6 @r,6 @q,l @1i,5 @q,m @29,4 @q,n 2 1 @2w,j @3n,8 @3m,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block000

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block001

def data : Exact.Certificate.CompactData.Payload := ⟨157, "6 b 0 0 2 2 1 @3,5 2 b 0 3 6 9 c f i l o r u 0 0 @q,8 @u,4 @q,j 2 1 @1g,l 1 1 1 @23,4 @q,m @2u,5 @q,m @r,6 @3m,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block001

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block002

def data : Exact.Certificate.CompactData.Payload := ⟨176, "6 b 0 1 1 1 2 2 2 @4,4 b 0 3 6 9 c f i l o r u 0 0 @q,8 @r,4 @q,n 2 1 2 u 0 1 2 3 4 5 6 7 8 9 b c d e f g h i k l m n o p q s t u v w @19,c 2 1 @2p,i 2 0 @r,6 @q,j @2r,7 @45,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block002

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block003

def data : Exact.Certificate.CompactData.Payload := ⟨272, "6 b 0 1 1 2 @2,4 2 1 3 w 0 1 2 3 4 5 6 7 8 9 a b c d e f g h i j k l m n o p q s t u v w 0 0 @1b,a 2 2 t @1b,d @1a,5 @19,5 @18,f @2m,4 @2j,17 @2k,5 @2j,j j k l @2j,i @54,4 @3r,g @50,8 @18,h 2 1 2 u @4z,n @68,9"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block003

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block004

def data : Exact.Certificate.CompactData.Payload := ⟨315, "6 b 0 1 1 2 1 2 @1,4 1 b 0 3 6 9 c f i l o r u 0 0 @q,5 2 @4,4 2 2 @q,l @2,4 3 w 0 1 2 3 4 5 6 7 8 9 a b c d e f g h i j k l m n o p q s t u v w @1b,c 2 2 r @1b,7 @1a,7 @18,5 n o @16,6 2 0 0 3 0 0 8 a b 18 1d 1j 1k 34 4c 4n 4q 59 5e 5k 0 4 1k 2c 34 35 0 e 18 1d 2a 2e 35 39 4n 4u 4z 59 5e 5k 5n 5q 1 @g,5 @f,5 5k 5m 5n 5q 5t 0 a 18 29 2e 4n 4u 59 5h 5k 5m 5n 1 4 1d 1y 29 2a 1 4 1y 4z 5h 5i 1 8 18 1d 2a 4u 4z 59 5i 5k 0 4 18 4u 59 5a 1 4 1d 4z 5a 5b 1 @5c,8 @6w,4 @62,m @66,4 t @4r,e f h i @5z,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block004
