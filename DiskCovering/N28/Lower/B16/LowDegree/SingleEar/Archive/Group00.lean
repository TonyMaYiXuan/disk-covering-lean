module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Router
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Router

@[expose] public section
namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block000

def data : Exact.Certificate.CompactData.Payload := ⟨1128, "3 9 0 u 9 0 2 @1,5 1 3 1 0 1 @d,a 6 0 5 @q,a 8 0 9 @d,b 1 d @1g,a 2 0 h @1t,a 3 0 l @26,a 4 0 p @2j,a 5 0 t @2w,8 2 2 1 0 11 @d,a 6 0 15 @q,a 7 0 19 @13,a 8 0 1d @1g,a 2 0 1h @1t,a 3 0 1l @26,a 4 0 1p @2j,a 5 0 1t 9 1 1 2 2 1 @12,4 6 0 1x @d,a 7 0 21 @q,a 8 0 25 @d,b 1 29 @1g,a 2 0 2d @1t,a 3 0 2h @26,a 5 0 2l @2j,5 @2k,4 3 6 0 2t @d,a 7 0 2x @q,a 8 0 31 @d,b 1 35 @1g,a 2 0 39 @1t,a 3 0 3d @26,a 4 0 3h 9 1 s @2m,8 3 2 @ak,4 @d,9 7 0 9 @d,b 1 d @13,a 8 0 h @1g,a 2 0 l @1t,a 3 0 p @26,a 4 0 t @2z,7 3 @a7,4 11 @d,b 1 15 @q,a @ak,4 @13,9 @ak,4 @1g,9 @ak,4 @1t,9 @ak,4 @26,9 @ak,4 @2w,5 @53,4 7 @a7,7 @5g,5 8 @a7,7 @d,6 1 @a7,6 @5g,6 0 @a7,6 @5g,5 3 @a7,7 @5g,5 4 @a7,7 @5g,5 @a7,9 @h1,4 7 @a7,8 @d,5 1 @a7,7 @5g,4 @a7,9 @5g,5 0 @a7,7 @5g,4 3 @a7,8 @5g,4 4 @a7,8 @5g,4 5 0 3h 9 2 @a7,7 @5k,4 @a7,9 @30,4 @kr,4 @d,a @a7,8 @30,5 @a7,8 @30,4 @kr,4 @1t,9 @kr,4 @26,9 @kr,4 @2j,7 @a7,b @s,4 7 0 @a7,7 @q,4 8 @a7,8 @g,5 @a7,8 @g,4 3 @a7,8 @p,4 4 @a7,8 @q,4 5 @a7,4 2 @2,4 @ke,5 1t @d,a @ak,5 @q,8 @ak,5 @d,9 @ak,4 @1g,8 1 @ak,4 @1t,8 @ak,5 @26,8 5 @kr,4 @2j,6 @hs,4 2p @d,a @ak,5 @d,9 @ak,4 @13,8 @kr,5 @1g,8 1 @ak,4 @1t,8 @ak,5 @26,8 5 0 3d"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block000

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block001

def data : Exact.Certificate.CompactData.Payload := ⟨1011, "3 9 3 t 9 1 2 1 2 @3,4 3 6 0 1 @d,a 7 0 5 @q,a 8 0 9 @d,b 1 d @1g,a 1 0 h @1t,a 3 0 l @26,a 4 0 p @2j,8 3 2 6 0 x @d,a 7 0 11 @d,b 1 15 @13,a 8 0 19 @1g,a 1 0 1d @1t,a 3 0 1h @26,a 4 0 1l @2w,7 3 2 2 6 0 1t @d,b 1 1x @q,a 7 0 21 @13,a 8 0 25 @1g,a 1 0 29 @1t,a 3 0 2d @26,a 4 0 2h @2w,6 @53,4 7 0 2p @d,a 8 0 2t @d,b 1 2x @13,a 1 0 31 @1g,a 3 0 35 @1t,a 4 0 39 @26,a 5 0 3d @2j,8 @78,4 3h 9 4 u @g,b 1 @ak,7 @5j,4 8 @ak,8 @5j,4 1 @ak,8 @5j,4 3 0 @ak,7 @5j,4 4 @ak,8 @5j,4 5 @ak,8 @5k,4 6 0 @d3,7 @30,4 8 @ak,8 @d,5 1 @ak,7 @2x,4 1 0 @ak,7 @2x,4 3 @ak,8 @2x,4 4 @ak,8 @2x,4 5 @ak,8 @28,4 6 @ak,8 @1i,4 7 0 1p @q,a 8 @ax,8 @s,4 1 0 @ax,7 @s,4 3 @ax,8 @s,4 4 @ax,8 @s,4 5 @ax,5 @2x,4 @a7,5 @ax,4 @d,7 8 @ax,5 @d,8 1 2l @13,a 1 @ba,5 @1g,7 2 @ba,5 @1t,7 4 0 @ba,4 @26,7 5 @ba,5 @2x,5 @7l,4 @ax,4 @d,7 8 @ax,5 @d,8 1 3h 9 5 i @16,a 1 @lh,5 @1j,7 2 @lh,5 @1w,7 4 @lh,5 @29,7 5 @ax,5 @2m,5 @hv,4 @lh,4 @d,7 7 @lh,5 @q,7 8 @lh,5 @13,7 1 @ba,5 @1g,7 2 @lu,5 @1t,7 4 @lu,5 @26,7 5 @ba,5 @2k,7 6 @lu,5 @2x,7 7 @lu,5 @2x,7 8 @lu,5 @2x,7 1 @lu,5 @2x,8 @ba,5 @2x,7 3 @m7,5 @2x,7 5 0 1x"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block001

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block002

def data : Exact.Certificate.CompactData.Payload := ⟨976, "3 a 0 n a 0 0 2 @1,8 0 0 @e,b 7 0 5 @s,b 8 0 a @16,b 9 0 f @1k,b 3 0 k @1y,b 4 0 p @2c,b 5 0 u @2q,b 6 0 z a 0 1 1 @r,4 1 2 3 8 0 19 @e,b 9 0 1e @e,c 1 1j @16,b 3 0 1o @1k,b 4 0 1t @1y,b 5 0 1y @2c,b 6 0 23 @2q,8 2 1 3 7 0 2d @e,b 9 0 2i @e,c 1 2n @16,b 3 0 2s @1k,b 4 0 2x @1y,b 5 0 32 @2c,b 6 0 37 @2q,9 @86,4 3h a 1 o @h,b 8 0 2 @v,b 9 0 7 @19,b 3 0 c @1n,b 4 0 h @21,b 5 0 m @2f,b 6 0 r @37,4 3 @39,6 7 0 w @e,b 8 0 11 @s,b 9 0 16 @16,b 3 0 1b @e,c 1 1g @1y,b 5 0 1l @2c,b 6 0 1q @2q,5 2 @37,5 7 0 20 @e,b 8 0 25 @s,b 9 0 2a @16,b 3 0 2f @e,c 1 2k @1y,b 4 0 2p @2c,b 6 0 2u a 0 1 2 @8p,6 3 7 0 34 @e,b 8 0 39 @s,b 9 0 3e @e,c 1 3j a 2 @7h,4 @1n,8 2 0 4 @21,b 5 0 9 @2f,b 6 0 e @2t,5 @5j,5 3 7 0 @az,4 @e,8 8 0 t @s,b 9 0 y @e,c 1 13 @1k,b 2 0 18 @1y,b 4 0 1d @2c,b 6 0 1i @2q,9 3 2 7 0 1s @e,b 8 0 1x @e,c 1 22 @16,b 9 0 27 @1k,b 2 0 2c @1y,b 4 0 2h @2c,b 6 0 2m @34,8 3 @oo,4 2w @e,c 1 31 @s,b 8 0 36 @16,b 9 0 3b @1k,b 2 0 3g"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block002

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block003

def data : Exact.Certificate.CompactData.Payload := ⟨962, "3 a 3 n a 0 1 2 @2,4 3 2 2 4 0 1 @e,b 6 0 6 @s,7 3 2 2 2 7 0 g @e,b 8 0 l @s,b 9 0 q @16,b 2 0 v @1k,b 4 0 10 @1y,b 6 0 15 @e,c 1 1a @34,6 @3,4 3 7 0 1k @e,b 8 0 1p @s,b 9 0 1u @e,c 1 1z @1k,b 2 0 24 @1y,b 4 0 29 @2c,b 5 0 2e @2q,9 3 2 7 0 2o @e,b 8 0 2t @e,c 1 2y @16,b 9 0 33 @1k,b 2 0 38 @1y,b 4 0 3d @2c,b 5 0 3i a 4 @7h,7 @8a,5 7 0 8 @e,c 1 d @s,b 8 0 i @16,b 9 0 @al,7 @8o,6 0 s @1y,b 4 0 x @2c,b 5 0 12 @37,7 @bf,4 8 0 1c @e,b 9 0 1h @e,c 1 1m @16,b 2 0 1r @1k,b 4 0 1w @1y,b 5 0 21 @2c,b 6 0 26 @2q,9 @7v,4 2g @e,c 1 2l @s,b 9 0 2q @16,b 2 0 2v @1k,b 4 0 30 @1y,b 5 0 35 @2c,b 6 0 3a a 5 o @37,8 2 1 3 7 0 0 @e,b 9 0 5 @e,c 1 a @16,b 2 0 f @1k,b 4 0 k @1y,b 5 0 p @2c,b 6 0 u @2q,9 @j8,4 14 @e,b 8 0 19 @s,b 9 0 1e @16,b 2 0 1j @1k,b 4 0 1o @1y,b 5 0 1t @2c,b 6 0 1y @34,8 3 1 2 7 0 23 @e,c 1 28 @s,b 9 0 2d @16,b 2 0 2i @1k,b 4 0 2n @1y,b 5 0 2s @2c,b 6 0 2x @34,7 @1j,4 6 1 37 @e,b 8 0 3c @s,b 9 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block003

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block004

def data : Exact.Certificate.CompactData.Payload := ⟨1144, "3 a 6 p a 0 1 2 1 2 2 3 1 2 2 2 0 2 @e,b 4 0 7 @s,b 5 0 c @16,b 6 0 h @1k,8 2 1 2 6 1 r @e,b 7 0 w @s,b 9 0 11 @16,b 2 0 16 @1k,b 4 0 1b @1y,b 5 0 1g @2c,c 0 1l @34,6 @49,5 7 0 1v @e,b 8 0 20 @s,b 9 0 25 @16,b 2 0 29 @1k,b 4 0 2d @1y,b 5 0 2h @e,c 1 2l @2q,7 @5k,4 6 0 2t @e,b 8 0 2x @s,b 9 0 31 @16,b 2 0 35 @1k,b 4 0 39 @1y,b 5 0 3d @e,c 1 3h a 7 s @2t,8 @5x,5 5 @e,b 7 0 9 @s,b 9 0 d @16,b 2 @9t,8 @1k,5 4 0 l @1y,b 5 0 @c5,7 @e,6 1 t @37,5 @bb,4 1 3 7 @a7,7 @e,6 9 0 15 @e,c 1 19 @16,b 2 0 1d @1k,b 4 0 1h @e,c 1 @al,6 @2c,6 6 0 1p @2q,9 @az,4 1x @e,b 8 0 21 @s,b @az,8 @16,6 @az,8 @1k,6 @az,8 @e,7 1 @az,6 @2c,6 6 0 @az,6 @9s,6 7 @az,7 @a6,6 @az,8 @ak,6 @az,8 @ay,6 @az,8 @bc,6 @az,8 @e,7 1 @az,6 @2c,6 5 0 3h a 8 @az,6 @9s,6 @az,8 @a6,6 8 @az,7 @ak,6 @az,8 @ay,6 @az,8 @bc,6 @az,8 @e,7 1 @n4,6 @2c,6 5 0 @az,7 2 @bd,4 6 @az,8 @e,5 7 @az,8 @s,5 9 0 @az,7 @16,5 @az,9 @1k,5 @az,9 @e,6 @az,8 @2c,5 5 @az,6 2 1 @88,4 3 @az,7 @e,7 @az,7 @s,7 @ly,7 @e,8 1 @ly,5 @1k,7 2 @ly,6 @1y,7 3 @ly,6 @2c,7 @az,7 2 @jp,4 @2q,4 @ly,5 @e,7 @ly,7 @s,7 @ly,7 @e,8 1 @ly,5 @1k,7 2 @ly,6 @1y,7 3 @ly,6 @2c,7 5 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block004

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block005

def data : Exact.Certificate.CompactData.Payload := ⟨1186, "3 a 9 s a 0 1 2 2 1 2 1 2 3 2 7 0 5 @e,b 8 0 9 @e,c 1 d @16,b 9 0 h @1k,b 2 0 l @1y,b 3 0 p @2c,b 5 0 t @2q,8 3 2 2 7 0 11 @e,c 1 15 @s,b 8 0 19 @16,b 9 0 1d @1k,b 2 0 1h @1y,b 3 0 1l @2c,b 5 0 1p @34,7 @5h,4 8 0 1x @e,b 9 0 21 @e,c 1 25 @16,b 2 0 29 @1k,b 3 0 2d @1y,b 5 0 2h @2c,b 6 0 2l @2q,9 @7s,4 2t @e,c 1 2x @s,b 9 0 31 @16,b 2 0 35 @1k,b 3 0 39 @1y,b 5 0 3d @2c,b 6 0 3h a a @az,8 @2u,4 @az,a @38,4 9 @az,9 @e,5 @az,9 @38,5 @az,9 @38,4 3 @az,9 @38,4 5 @az,9 @38,4 6 @az,9 @1,4 @az,a @f,4 8 0 @az,8 @t,4 9 @az,9 @17,5 @az,9 @17,4 3 @az,9 @17,4 5 @az,9 @17,4 6 @az,a 3 1 2 7 0 1t @e,c 1 @bd,9 3 1 2 @bd,b 3 1 2 2 0 @bd,9 3 1 2 3 @bd,a 3 1 2 5 @bd,a 3 1 2 6 @bd,9 @1j,4 6 1 2p @e,b @bd,a @2b,4 9 0 @bd,8 @2p,4 2 @bd,9 @33,4 3 @bd,9 @3h,4 5 @bd,9 @2c,5 0 3d a b @ly,8 3 2 1 2 6 1 1 @e,b @mc,a @s,4 @bd,a @16,4 2 0 @mc,8 @1k,4 3 @mc,9 @1y,4 5 @mc,9 @2c,5 @mc,8 3 @m0,4 7 0 x @e,b 9 @mc,8 @e,6 @mc,8 @16,5 2 @mc,8 @1k,5 3 @mc,8 @1y,5 5 @mc,8 @e,6 1 @mc,7 @72,5 @az,9 @7g,5 @mc,9 @7u,5 @mc,9 @88,5 @az,9 @8m,5 @az,9 @1y,5 @az,9 @e,6 1 @mc,7 @6z,5 6 0 @az,7 @7d,5 @mc,9 @7r,5 @az,9 @85,5 @az,9 @8j,5 @az,9 @1y,5 @az,9 @e,6 1 3d"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block005

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block006

def data : Exact.Certificate.CompactData.Payload := ⟨1200, "3 a c s a 0 1 2 2 1 3 2 2 1 2 6 0 1 @e,b 7 0 5 @s,b 9 0 9 @16,b 2 0 d @1k,b 3 0 h @1y,b 5 0 l @e,c 1 p @2q,5 2 1 1 2 2 3 7 0 x @e,b 8 0 11 @s,b 9 0 15 @e,c 1 19 @1k,b 2 0 1d @1y,b 3 0 1h @2c,b 4 0 1l @2q,9 3 2 7 0 1t @e,b 8 0 1x @e,c 1 21 @16,b 9 0 25 @1k,b 2 0 29 @1y,b 3 0 2d @2c,b 4 0 2h @34,8 3 2 2 7 0 2p @e,c 1 2t @s,b 8 0 2x @16,b 9 0 31 @1k,b 2 0 35 @1y,b 3 0 39 @2c,b 4 0 3d a d t @37,7 @9e,4 8 @az,7 @e,6 9 @az,7 @e,7 1 @az,6 @16,6 @az,8 @1k,6 @az,8 @1y,6 4 @az,7 @2c,6 6 0 @az,8 @ds,4 8 @az,9 @e,5 1 @az,8 @e6,4 @az,a @e6,5 0 @az,8 @e6,4 3 @az,9 @e6,4 4 @az,9 @e6,4 6 @az,9 @gj,4 @az,a @gx,4 9 @az,9 @e,5 @az,9 @gx,5 @az,9 @gx,4 3 @az,9 @gx,4 4 @az,9 @gx,4 6 @az,9 2 2 @az,c @e,4 8 0 @az,8 @s,4 9 @az,9 @16,4 2 @az,9 @1k,4 3 @az,9 @1y,4 4 @az,9 @2c,4 6 0 3d @34,8 3 @lh,4 3h a e @mc,6 @h,7 1 @bd,9 3 @ly,4 @bd,9 3 @ly,4 @bd,9 3 @ly,4 @bd,9 3 1 2 4 @bd,a 3 @oa,4 @bd,8 @1j,4 6 1 @e3,8 @1x,4 @bd,a @2b,4 9 @mc,9 @2p,4 2 @mc,9 @33,4 3 @bd,9 @3h,4 4 @mc,9 @2c,5 @mc,9 3 @re,4 1 1p @e,b @mc,a @s,4 @bd,a @16,4 2 0 @mc,8 @1k,4 3 @mc,9 @1y,4 4 @mc,9 @2c,5 @mc,8 @op,5 8 0 2l @e,b 9 @mc,8 @e,6 @mc,8 @p3,6 @mc,8 @p3,5 3 @mc,8 @p3,5 4 @mc,8 @p3,5 5 @mc,8 @op,5 8 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block006

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block007

def data : Exact.Certificate.CompactData.Payload := ⟨1228, "3 a f t a 0 1 2 2 2 2 1 1 3 2 8 1 1 @e,b 9 0 5 @s,b 2 0 9 @16,b 3 0 d @1k,b 4 0 h @1y,b 5 0 l @2c,8 2 1 3 7 0 @2q,9 2 1 3 9 0 x @e,c 1 11 @16,b 2 0 15 @1k,b 3 0 19 @1y,b 4 0 1d @2c,b 5 0 1h @2q,9 2 2 7 0 1p @e,b 8 0 1t @s,b 9 0 1x @16,b 2 0 21 @1k,b 3 0 25 @1y,b 4 0 29 @2c,b 5 0 2d @34,8 3 1 2 7 0 2h @e,c 1 2l @s,b 9 0 2p @16,b 2 0 2t @1k,b 3 0 2x @1y,b 4 0 31 @2c,b 5 0 35 @34,7 2 0 2 3 6 0 3d @e,b 8 0 3h a g @bd,8 @v,4 9 0 @bd,8 @e,5 1 @bd,8 @1n,4 @bd,a @21,4 @bd,a @2f,4 @bd,a @2t,4 @bd,a 2 0 3 2 6 @bd,9 @e,4 8 @bd,9 @e,5 @bd,9 @16,4 9 @bd,9 @1k,4 2 @bd,9 @1y,4 3 @bd,9 @2c,4 4 @bd,9 @2q,4 5 0 1l @34,8 1 1 3 6 @bd,9 @h8,4 @bd,a @e,5 1 @bd,8 @hm,5 @bd,9 @hm,4 3 @bd,9 @hm,4 4 @bd,9 @hm,4 5 @bd,9 @ei,4 6 @az,9 @ew,4 8 @az,9 @ew,4 9 @az,9 @ew,5 @az,9 @ew,4 3 @az,a 1 @eh,4 39 @2c,b 5 @bd,a 2 0 3 6 0 3h a h @bd,9 2 0 3 7 @bd,a 2 0 3 @mq,a @e,5 1 @bd,9 @a8,4 @bd,a 2 0 3 3 @bd,a 2 0 3 4 @bd,a 2 0 3 5 0 p @37,9 1 2 6 @bd,a 2 @i2,4 @bd,9 2 @ho,4 @bd,9 @ja,4 @bd,a 2 @ho,4 @bd,9 2 @ho,4 @bd,9 2 @ho,4 @bd,9 2 2 1 6 @n4,9 @35,4 7 @br,a 2 2 1 8 @br,a @7j,4 @n4,9 @35,4 @n4,a @35,4 @n4,a @35,4 @n4,9 3 1 @52,5 @mq,7 @e,5 @mq,9 @s,5 @mq,9 @16,5 @mq,9 @1k,5 @mq,9 @1y,5 @mq,9 @e,6 1 @br,6 3 1 @39,4 7 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block007

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block008

def data : Exact.Certificate.CompactData.Payload := ⟨1186, "3 a i s a 0 1 2 2 3 1 1 2 2 2 8 0 1 @e,b 9 0 5 @s,b 2 0 9 @16,b 3 0 d @1k,b 4 0 h @e,c 1 l @2c,7 2 1 2 2 6 0 t @e,b 8 0 x @s,b 9 0 11 @16,b 2 0 15 @1k,b 3 0 19 @1y,b 4 0 1d @e,c 1 1h @2q,8 2 1 2 6 0 1p @e,b 7 0 1t @s,b 9 0 1x @16,b 2 0 21 @1k,b 3 0 25 @1y,b 4 0 29 @e,c 1 2d @34,6 2 @5h,4 7 0 2l @e,b 9 0 2p @s,b 2 0 2t @16,b 3 0 2x @1k,b 4 0 31 @e,c 1 35 @2c,b 5 0 39 @34,4 3 0 @9o,4 2 7 0 3h a j @az,5 @h,7 @az,7 @v,7 @az,7 @19,7 @az,7 @1n,7 @az,7 @e,8 1 @az,5 @2f,7 5 0 @az,5 @2t,7 6 0 p @37,5 @cw,6 7 @az,6 @da,7 8 @az,6 @do,7 9 @az,6 @e2,7 2 @az,6 @eg,7 3 @az,6 @e,8 @az,6 @2c,7 6 0 1l @2q,6 @cw,5 @az,7 @da,7 8 @az,6 @do,7 9 @az,6 @e2,7 2 @az,6 @eg,7 3 @az,6 @e,8 @az,6 @2c,7 5 0 2h @2q,7 @ak,4 6 @az,6 @da,7 8 @az,6 @do,7 9 @az,6 @e2,7 2 @az,6 @eg,7 3 0 @az,5 @e,8 1 @az,6 @2c,6 5 0 3d a k @az,6 @5h,4 @gw,4 @az,6 @e,6 7 @az,7 @s,6 9 @az,7 @16,6 2 @az,7 @1k,6 3 @ly,6 @e,8 @ly,6 @2c,7 5 @az,7 2 @mq,5 @az,8 @e,6 @az,8 @s,6 @az,8 @16,6 @az,8 @1k,6 @az,8 @e,7 @az,7 @2c,6 4 @az,7 @it,6 6 @az,7 @j7,6 @az,8 @jl,6 @az,8 @jz,6 @az,8 @1k,6 @az,8 @e,7 @az,7 @2c,6 4 @az,7 @6x,4 @p2,4 @az,6 @e,6 7 @az,7 @s,6 @az,8 @16,6 @az,8 @1k,6 @az,8 @e,7 @az,7 @2c,6 4 0 3d"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block008

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block009

def data : Exact.Certificate.CompactData.Payload := ⟨1200, "3 a l t a 0 1 2 3 2 2 1 2 1 2 7 0 1 @e,b 9 0 5 @s,b 2 0 9 @16,b 3 0 d @e,c 1 h @1y,b 4 0 l @2c,b 5 0 p a 0 1 3 0 2 @1,5 7 0 x @e,b 8 0 11 @s,b 9 0 15 @16,b 2 0 19 @e,c 1 1d @1y,b 4 0 1h @2c,b 5 0 1l @2q,b 6 0 1p @34,4 1 1 @16,5 7 0 1x @e,b 8 0 21 @s,b 9 0 25 @16,b 2 0 29 @e,c 1 2d @1y,b 5 0 2h @2c,b 6 0 2l @2q,5 @7d,6 8 0 2t @e,b 9 0 2x @e,c 1 31 @16,b 2 0 35 @e,c 1 39 @1y,b 4 0 3d @2c,b 6 0 3h a m s @2t,8 2 1 3 7 @az,5 @e,8 9 @az,5 @e,9 1 @az,4 @16,8 2 0 @az,4 @e,9 1 @az,4 @1y,8 4 @az,6 @2c,7 6 0 @e3,4 @2q,6 @bd,4 @az,5 @e,7 8 @az,6 @s,7 9 @az,6 @16,7 2 0 @az,5 @e,8 1 @az,5 @1y,7 4 @az,6 @2c,7 @az,8 @gt,5 3 @az,8 @e,6 9 @az,7 @e,7 1 @az,6 @16,6 @az,8 @e,7 @az,7 @1y,6 4 @az,7 @2c,6 5 @az,8 @5h,5 7 @az,8 @5v,5 8 @az,8 @5v,5 9 0 @az,7 @5v,6 @az,8 @5v,6 @az,8 @5v,5 @az,9 @5v,5 5 0 3h a n @az,7 @2u,5 6 @az,8 @38,5 8 @az,8 @38,5 9 @ly,5 @16,8 @az,9 @38,6 @az,8 @38,5 @az,9 @38,5 5 @az,8 @2r,5 6 @az,8 @2r,5 7 @az,8 @2r,5 @az,9 @2r,6 @az,8 @2r,6 @az,8 @2r,5 @az,9 @35,5 5 @ly,6 2 @lz,6 @ly,7 @e,7 @ly,7 @s,7 @ly,7 @16,7 @ly,7 @e,8 @ly,6 @1y,7 3 @ly,6 @2c,7 @ly,7 @jl,5 @j5,4 @ly,5 @e,7 @ly,7 @e,8 @ly,6 @16,7 @ly,7 @e,8 @ly,6 @1k,7 3 @ly,6 @1k,7 5 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block009

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block010

def data : Exact.Certificate.CompactData.Payload := ⟨1186, "3 a o s a 0 1 3 2 1 2 1 2 2 2 7 0 5 @e,b 8 0 9 @s,b 9 0 d @16,b 2 0 h @e,c 1 l @1y,b 3 0 p @2c,b 5 0 t @2q,7 @2r,4 6 0 11 @e,b 8 0 15 @s,b 9 0 19 @16,b 2 0 1d @e,c 1 1h @1y,b 3 0 1l @2c,b 5 0 1p @2q,8 2 1 2 6 0 1x @e,b 7 0 21 @s,b 9 0 25 @16,b 2 0 29 @e,c 1 2d @1y,b 3 0 2h @2c,b 5 0 2l @34,5 2 1 @3v,4 7 0 2t @e,b 8 0 2x @s,b 9 0 31 @16,b 2 0 35 @e,c 1 39 @1y,b 3 0 3d @2c,b 4 0 3h a p @az,6 @b0,6 6 @az,7 @be,6 @az,8 @be,6 @az,8 @be,7 @az,7 @be,7 @az,7 @be,6 @az,8 @be,6 4 @az,7 @5y,4 @89,4 @az,6 @e,6 7 @az,7 @s,6 @az,8 @16,6 @az,8 @e,7 @az,7 @1y,6 @az,8 @2c,6 4 @az,7 @1l,4 @al,4 @az,6 @e,6 9 @az,7 @s,6 2 @az,7 @e,7 1 @az,6 @1k,6 3 0 @az,6 @1y,6 4 @az,7 @2c,6 @az,5 2 0 @31,4 2 2 3 1 @az,4 @e,9 7 @az,4 @s,9 8 @az,4 @16,9 9 @az,4 @e,a @az,4 @1y,9 @az,5 @2c,9 @az,4 q s @2t,b 6 0 1 @37,6 @38,4 3 1 @ly,4 @e,9 7 @ly,4 @s,9 8 @ly,4 @16,9 9 0 l @e,c 1 p @1y,b 3 @ly,4 @2c,9 4 0 x @2q,b 5 @mc,4 @34,7 3 2 1 @ly,4 @e,9 7 @ly,4 @s,9 8 0 1h @e,c 1 1l @1k,b 9 @ly,4 @1y,9 3 0 1t @2c,b 4 @mc,4 @2q,9 5 @mc,4 @34,6 @fe,4 @ly,4 @e,9 7 @az,4 @e,a 1 2h @16,b 8 @az,8 @1k,5 9 0 2p @1y,b 3 @bd,8 @2c,5 4 @bd,8 @2q,5 5 @bd,8 @69,5 1 0 @az,7 @69,5 8 @az,8 @69,5 9 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block010

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block011

def data : Exact.Certificate.CompactData.Payload := ⟨1578, "3 a r 11 a 0 2 0 2 2 2 2 1 2 3 9 1 1 @e,b 3 0 5 @s,b 4 0 9 @16,b 5 0 d @1k,b 6 0 h @1y,9 3 2 1 0 o @e,b 8 0 r @e,c 1 u @16,b 9 0 x @1k,b 3 0 10 @1y,b 4 0 13 @2c,b 5 0 16 @2q,b 6 0 19 @34,8 2 1 3 1 0 1f @e,b 7 0 1i @s,b 9 0 1l @e,c 1 1o @1k,b 3 0 1r @1y,b 4 0 1u @2c,b 5 0 1x @2q,b 6 0 20 @34,9 2 2 1 0 26 @e,b 7 0 29 @s,b 8 0 2c @16,b 9 0 2f @1k,b 3 0 2i @1y,b 4 0 2l @2c,b 5 0 2o @2q,b 6 0 2r a 0 2 1 1 1 @u,4 3 1 0 2u @e,b 7 0 2x @s,b 8 0 30 @16,b 9 0 33 @e,c 1 36 @1y,b 5 0 39 @2c,b 6 0 3c @2q,9 @c2,4 3i a s 12 @h,b 7 0 @eh,4 @v,8 8 0 4 @e,c 1 7 @1n,b 9 0 a @21,b @ev,6 @2f,8 6 0 g @37,7 3 @8n,5 m @e,b 7 0 p @s,b 8 0 s @16,b 9 0 v @1k,b 5 0 y @1y,b 6 0 @j5,4 @e,9 1 14 @34,6 @2p,4 2 1 0 1a @e,b 7 0 1d @s,b 8 0 1g @16,b 9 0 1j @1k,b 5 0 1m @e,c 1 1p @2c,b 6 0 1s @34,5 2 @8a,5 1 0 1y @e,b 7 0 21 @s,b 8 0 24 @16,b 9 0 27 @e,c 1 2a @1y,b 4 0 2d @2c,b 6 0 2g @2q,9 @n1,4 2m @e,b 7 0 2p @s,b 8 0 2s @e,c 1 2v @1k,b 9 0 2y @1y,b 4 0 31 @2c,b 6 0 34 @34,8 3 @mn,4 3a @e,b 7 0 3d @e,c 1 3g @16,b 9 0 3j a t @a7,6 @h,7 1 2 @21,b 4 @tc,5 @2f,8 6 0 8 @2t,9 @mc,4 e @e,b 7 @tc,5 @e,9 1 k @16,b 8 0 n @1k,b 9 0 q @1y,b 4 0 t @2c,b 6 0 w @34,7 3 @5l,4 0 @j5,6 @e,6 8 0 15 @s,b 9 0 18 @e,c 1 1b @1k,b 4 0 1e @1y,b 6 0 1h @e,c 1 1k @2q,9 @y0,4 1q @e,b 8 0 1t @e,c 1 1w @16,b 9 0 1z @1k,b 4 0 22 @1y,b 6 0 25 @e,c 1 28 @34,8 @37,4 0 2e @e,b 7 0 2h @s,b 9 0 2k @e,c 1 2n @1k,b 4 0 2q @1y,b 6 0 2t @e,c 1 2w @2q,9 @x8,4 32 @e,b 7 0 35 @s,b 8 0 38 @16,b 9 0 3b @1k,b 4 0 3e @1y,b 6 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block011

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block012

def data : Exact.Certificate.CompactData.Payload := ⟨1592, "3 a u 11 a 0 2 1 1 2 1 3 2 2 2 6 1 0 @e,6 2 1 2 2 3 1 0 6 @e,b 7 0 9 @s,b 8 0 c @16,b 9 0 f @e,c 1 i @1y,b 4 0 l @2c,b 5 0 o @2q,9 3 2 1 0 u @e,b 7 0 x @s,b 8 0 10 @e,c 1 13 @1k,b 9 0 16 @1y,b 4 0 19 @2c,b 5 0 1c @34,8 3 1 3 1 0 1i @e,b 7 0 1l @e,c 1 1o @16,b 9 0 1r @e,c 1 1u @1y,b 4 0 1x @2c,b 5 0 20 @2q,9 2 2 1 0 26 @e,b 7 0 29 @e,c 1 2c @16,b 8 0 2f @1k,b 9 0 2i @1y,b 4 0 2l @2c,b 5 0 2o @34,7 @87,4 1 0 2u @e,b 8 0 2x @s,b 9 0 30 @e,c 1 33 @1k,b 4 0 36 @1y,b 5 0 39 @2c,b 6 0 3c @2q,9 @aw,4 3i a v @9t,8 @5y,4 8 0 1 @e,c 1 4 @19,b 9 0 7 @1n,b 4 0 a @21,b 5 0 d @2f,b 6 0 g @37,8 @b1,4 0 m @e,b 7 0 p @s,b 9 0 s @e,c 1 v @1k,b 4 0 y @1y,b 5 0 @j5,7 @35,5 6 0 14 @2q,9 @az,4 1a @e,b 7 0 1d @s,b 8 0 1g @16,b 9 0 1j @1k,b 4 0 1m @1y,b 5 0 1p @2c,b 6 0 1s @34,8 3 1 2 1 0 1v @e,b 7 0 1y @e,c 1 21 @16,b 9 0 24 @1k,b 4 0 27 @1y,b 5 0 2a @2c,b 6 0 2d @34,7 3 @gx,4 0 2j @e,b 6 1 2m @s,b 8 0 2p @16,b 9 0 2s @1k,b 4 0 2v @1y,b 5 0 2y @1y,c 0 31 @2q,8 2 @5g,4 37 @e,b 6 1 3a @s,b 7 0 3d @16,b 9 0 3g @1k,b 4 0 3j a w @al,8 @21,4 5 0 2 @21,c 0 5 @37,6 @87,4 3 1 0 b @e,b 7 0 e @s,b 9 0 h @e,c 1 k @1k,b 4 0 n @1y,b 5 0 q @e,c 1 t @2q,9 @oo,4 z @e,b 7 0 12 @s,b 8 0 15 @16,b 9 0 18 @1k,b 4 0 1b @1y,b 5 0 1e @e,c 1 1h @34,7 @zl,4 1 0 1n @e,b 6 0 1q @s,b 8 0 1t @16,b 9 0 1w @1k,b 4 0 1z @1y,b 5 0 22 @e,c 1 25 @2q,8 @az,5 2b @e,b 6 0 2e @s,b 7 0 2h @16,b 9 0 2k @1k,b 4 0 2n @1y,b 5 0 2q @e,c 1 2t @34,5 @j2,4 @150,4 2z @e,b 8 0 32 @s,b 9 0 35 @e,c 1 38 @1k,b 4 0 3b @e,c 1 3e @2c,b 6 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block012

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block013

def data : Exact.Certificate.CompactData.Payload := ⟨1578, "3 a x 11 a 0 2 1 1 3 1 2 1 3 2 1 0 3 @e,b 8 0 6 @e,c 1 9 @16,b 9 0 c @1k,b 4 0 f @e,c 1 i @2c,b 6 0 l @2q,8 2 1 3 1 0 r @e,b 7 0 u @s,b 9 0 x @e,c 1 10 @1k,b 4 0 13 @e,c 1 16 @2c,b 6 0 19 @2q,9 2 2 1 0 1f @e,b 7 0 1i @s,b 8 0 1l @16,b 9 0 1o @1k,b 4 0 1r @e,c 1 1u @2c,b 6 0 1x @34,8 @89,4 0 23 @e,b 7 0 26 @e,c 1 29 @16,b 9 0 2c @1k,b 4 0 2f @e,c 1 2i @2c,b 6 0 2l @34,7 @5w,5 0 2r @e,b 6 1 2u @s,b 8 0 2x @16,b 9 0 30 @1k,b 4 0 33 @e,c 1 36 @1y,c 0 39 @34,6 2 @dn,4 1 0 3f @e,b 7 0 3i a y 12 @v,b 9 0 1 @e,c 1 4 @1n,b 4 0 7 @e,c 1 a @2f,b 5 0 d @2t,9 @az,4 j @e,b 7 0 m @s,b 8 0 p @16,b 9 0 s @1k,b 4 0 v @e,c 1 y @2c,b 5 0 @j5,7 @gd,4 2 1 0 17 @e,b 7 0 1a @e,c 1 1d @16,b 9 0 1g @1k,b 4 0 1j @e,c 1 1m @2c,b 5 0 1p @34,7 @5h,4 1 0 1v @e,b 6 0 1y @s,b 8 0 21 @16,b 9 0 24 @1k,b 4 0 27 @e,c 1 2a @2c,b 5 0 2d @2q,8 @b1,4 0 2j @e,b 6 0 2m @s,b 7 0 2p @16,b 9 0 2s @1k,b 4 0 2v @e,c 1 2y @2c,b 5 0 31 @34,4 2 0 @lu,4 3 1 0 37 @e,b 7 0 3a @s,b 8 0 3d @16,b 9 0 3g @e,c 1 3j a z @tc,5 @21,7 3 0 2 @2f,b 5 0 5 @2t,b 6 0 8 @37,9 @ui,4 e @e,b 7 0 h @s,b 8 0 k @e,c 1 n @1k,b 9 0 q @1y,b 3 0 t @2c,b 5 0 w @2q,b 6 0 z @34,5 1 @pu,4 3 1 0 15 @e,b 7 0 18 @s,b 8 0 1b @16,b 9 0 1e @e,c 1 1h @1y,b 3 0 1k @2c,b 6 0 1n @2q,9 @10c,4 1t @e,b 7 0 1w @s,b 8 0 1z @e,c 1 22 @1k,b 9 0 25 @1y,b 3 0 28 @2c,b 6 0 2b @34,8 @s9,4 0 2h @e,b 7 0 2k @e,c 1 2n @16,b 9 0 2q @e,c 1 2t @1y,b 3 0 2w @2c,b 6 0 2z @2q,9 @10c,4 35 @e,b 7 0 38 @e,c 1 3b @16,b 8 0 3e @1k,b 9 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block013
