module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Router
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Router

@[expose] public section
namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block014

def data : Exact.Certificate.CompactData.Payload := ⟨1648, "3 a 10 12 a 0 2 1 2 1 1 2 3 2 2 3 0 0 @e,b 6 0 3 @s,7 3 1 2 3 1 0 9 @e,b 8 0 c @s,b 9 0 f @e,c 1 i @1k,b 3 0 l @1y,b 6 0 o @e,c 1 r @2q,9 3 2 1 0 x @e,b 8 0 10 @e,c 1 13 @16,b 9 0 16 @1k,b 3 0 19 @1y,b 6 0 1c @e,c 1 1f @34,8 2 1 3 1 0 1l @e,b 7 0 1o @s,b 9 0 1r @e,c 1 1u @1k,b 3 0 1x @1y,b 6 0 20 @e,c 1 23 @2q,9 2 2 1 0 29 @e,b 7 0 2c @s,b 8 0 2f @16,b 9 0 2i @1k,b 3 0 2l @1y,b 6 0 2o @e,c 1 2r @34,6 2 1 2 @aw,4 2x @e,b 7 0 30 @s,b 8 0 33 @16,b 9 0 36 @e,c 1 39 @1y,b 3 0 3c @2c,b 5 0 3f @2q,9 @aw,4 3i a 11 14 @h,b 7 0 1 @v,b 8 0 4 @e,c 1 7 @1n,b 9 0 a @21,b 3 0 d @2f,b 5 0 g @37,8 3 @az,4 m @e,b 7 0 p @e,c 1 s @16,b 9 0 v @e,c 1 y @1y,b 3 0 11 @2c,b 5 0 @52,9 3 @az,4 1a @e,b 7 0 1d @e,c 1 1g @16,b 8 0 1j @1k,b 9 0 1m @1y,b 3 0 1p @2c,b 5 0 1s @34,7 @8a,4 1 0 1y @e,b 8 0 21 @s,b 9 0 24 @e,c 1 27 @1k,b 3 0 2a @1y,b 5 0 2d @2c,b 6 0 2g @2q,9 @lv,4 2j @e,b 8 0 2m @e,c 1 2p @16,b 9 0 2s @1k,b 3 0 2v @1y,b 5 0 2y @2c,b 6 0 31 @34,8 @lv,5 34 @e,b 7 0 37 @s,b 9 0 3a @e,c 1 3d @1k,b 3 0 3g @1y,b 5 0 3j a 12 @pu,7 @2f,5 6 0 2 @2t,9 @ly,4 5 @e,b 7 0 8 @s,b 8 0 b @16,b 9 0 e @1k,b 3 0 h @1y,b 5 0 k @2c,b 6 0 n @34,8 3 0 3 1 0 q @e,b 7 0 t @e,c 1 w @16,b 9 0 z @e,c 1 @zk,7 @1y,5 3 0 15 @2c,b 5 0 18 @2q,b 6 0 1b @34,9 1 2 1 0 1h @e,b 7 0 1k @e,c 1 1n @16,b 9 0 1q @1k,b 3 0 1t @1y,b 5 0 1w @2c,b 6 0 1z @34,7 3 0 @12o,4 25 @e,b 6 1 28 @s,b 8 0 2b @16,b 9 0 2e @e,c 1 2h @1y,b 3 0 2k @2c,b 5 0 2n @2c,c 0 2q @34,9 @132,4 2w @e,b 6 1 2z @s,b 8 0 32 @e,c 1 35 @1k,b 9 0 38 @1y,b 3 0 3b @2c,b 5 0 3e @2c,c 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block014

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block015

def data : Exact.Certificate.CompactData.Payload := ⟨1592, "3 a 13 11 a 0 2 1 2 1 2 3 1 1 3 1 0 3 @e,b 6 1 6 @s,b 9 0 9 @e,c 1 c @1k,b 3 0 f @1y,b 5 0 i @1y,c 0 l @2q,9 2 2 1 0 r @e,b 6 1 u @s,b 8 0 x @16,b 9 0 10 @1k,b 3 0 13 @1y,b 5 0 16 @1y,c 0 19 @34,8 2 0 3 1 0 1f @e,b 6 1 1i @s,b 7 0 1l @16,b 9 0 1o @e,c 1 1r @1y,b 3 0 1u @2c,b 5 0 1x @2c,c 0 20 @34,9 1 2 1 0 26 @e,b 6 1 29 @s,b 7 0 2c @16,b 9 0 2f @1k,b 3 0 2i @1y,b 5 0 2l @1y,c 0 2o @34,6 3 0 2 2 3 1 0 2u @e,b 7 0 2x @s,b 8 0 30 @16,b 9 0 33 @e,c 1 36 @1y,b 3 0 39 @2c,b 5 0 3c @e,c 1 3f a 14 12 @37,9 3 2 1 0 1 @e,b 7 0 4 @s,b 8 0 7 @e,c 1 a @1k,b 9 0 d @1y,b 3 0 g @2c,b 5 0 j @e,c 1 m @34,8 3 @ev,4 s @e,b 7 0 v @e,c 1 y @16,b 8 0 @j5,7 @1k,5 9 0 14 @1y,b 3 0 17 @2c,b 5 0 1a @e,c 1 1d @34,7 1 @ig,4 0 1j @e,b 8 0 1m @s,b 9 0 1p @e,c 1 1s @1k,b 3 0 1v @1y,b 5 0 1y @e,c 1 21 @2q,9 @8y,4 27 @e,b 8 0 2a @e,c 1 2d @16,b 9 0 2g @1k,b 3 0 2j @1y,b 5 0 2m @e,c 1 2p @34,8 @2u,4 0 2v @e,b 7 0 2y @s,b 9 0 31 @e,c 1 34 @1k,b 3 0 37 @1y,b 5 0 3a @e,c 1 3d @2q,9 @q5,4 3j a 15 @ev,8 @h,4 7 0 2 @v,b 8 0 5 @19,b 9 0 8 @1n,b 3 0 b @21,b 5 0 e @e,c 1 h @37,8 @5l,4 0 k @e,b 7 0 n @e,c 1 q @16,b 9 0 t @1k,b 3 0 w @1y,b 5 0 z @e,c 1 @jx,8 2 0 @n4,4 18 @e,b 6 0 1b @s,b 8 0 1e @16,b 9 0 1h @e,c 1 1k @1y,b 3 0 1n @2c,b 5 0 1q @e,c 1 1t @34,9 @n1,4 1z @e,b 6 0 22 @s,b 8 0 25 @e,c 1 28 @1k,b 9 0 2b @1y,b 3 0 2e @2c,b 5 0 2h @e,c 1 2k @34,8 @14m,5 2q @e,b 6 0 2t @s,b 9 0 2w @e,c 1 2z @1k,b 3 0 32 @1y,b 5 0 35 @e,c 1 38 @2q,9 @14m,4 3e @e,b 6 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block015

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block016

def data : Exact.Certificate.CompactData.Payload := ⟨1620, "3 a 16 12 a 0 2 1 2 1 3 2 1 2 2 8 0 0 @e,b 9 0 3 @s,b 3 0 6 @16,b 5 0 9 @e,c 1 c @1y,8 2 0 3 1 0 i @e,b 6 0 l @s,b 7 0 o @16,b 9 0 r @e,c 1 u @1y,b 3 0 x @2c,b 5 0 10 @e,c 1 13 @34,9 1 2 1 0 19 @e,b 6 0 1c @s,b 7 0 1f @16,b 9 0 1i @1k,b 3 0 1l @1y,b 5 0 1o @e,c 1 1r @34,5 2 0 2 2 2 3 1 0 1x @e,b 7 0 20 @s,b 8 0 23 @16,b 9 0 26 @e,c 1 29 @1y,b 3 0 2c @2c,b 4 0 2f @2q,b 6 0 2i @34,9 3 2 1 0 2o @e,b 7 0 2r @s,b 8 0 2u @e,c 1 2x @1k,b 9 0 30 @1y,b 3 0 33 @2c,b 4 0 36 @2q,b 6 0 39 @34,8 @90,4 0 3f @e,b 7 0 3i a 17 @ev,6 @h,7 1 1 @19,b 8 0 4 @1n,b 9 0 7 @21,b 3 0 a @2f,b 4 0 d @2t,b 6 0 g @37,7 3 1 @9f,4 m @e,b 8 0 p @s,b 9 0 s @e,c 1 v @1k,b 3 0 y @1y,b 4 0 11 @2c,b 6 0 14 @e,c 1 17 @34,8 2 1 3 1 0 1d @e,b 7 0 1g @s,b 9 0 1j @e,c 1 1m @1k,b 3 0 1p @1y,b 4 0 1s @2c,b 6 0 1v @e,c 1 1y @34,9 @9f,4 24 @e,b 7 0 27 @s,b 8 0 2a @16,b 9 0 2d @1k,b 3 0 2g @1y,b 4 0 2j @2c,b 6 0 2m @e,c 1 2p @34,6 1 @pq,4 1 0 2v @e,b 7 0 2y @s,b 8 0 31 @16,b 9 0 34 @e,c 1 37 @1y,b 3 0 3a @2c,b 4 0 3d @2q,9 @id,4 3j a 18 @oo,6 @h,6 7 0 2 @v,b 8 0 5 @e,c 1 8 @1n,b 9 0 b @21,b 3 0 e @2f,b 4 0 h @37,8 3 @br,4 n @e,b 7 0 q @e,c 1 t @16,b 9 0 w @e,c 1 z @1y,b 3 0 @jj,7 @2c,5 4 0 15 @2q,9 @ks,4 1b @e,b 7 0 1e @e,c 1 1h @16,b 8 0 1k @1k,b 9 0 1n @1y,b 3 0 1q @2c,b 4 0 1t @34,7 @uv,4 1 0 1z @e,b 8 0 22 @s,b 9 0 25 @e,c 1 28 @1k,b 3 0 2b @1y,b 4 0 2e @2c,b 6 0 2h @2q,9 @tc,4 2k @e,b 8 0 2n @e,c 1 2q @16,b 9 0 2t @1k,b 3 0 2w @1y,b 4 0 2z @2c,b 6 0 32 @34,8 @mn,5 35 @e,b 7 0 38 @s,b 9 0 3b @e,c 1 3e @1k,b 3 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block016

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block017

def data : Exact.Certificate.CompactData.Payload := ⟨1620, "3 a 19 14 a 0 2 1 2 @3,5 3 4 0 0 @e,b 6 0 3 @s,9 2 2 1 0 6 @e,b 7 0 9 @s,b 8 0 c @16,b 9 0 f @1k,b 3 0 i @1y,b 4 0 l @2c,b 6 0 o @34,8 3 0 3 1 0 r @e,b 7 0 u @e,c 1 x @16,b 9 0 10 @e,c 1 13 @1y,b 3 0 16 @2c,b 4 0 19 @2q,b 6 0 1c @34,9 1 2 1 0 1i @e,b 7 0 1l @e,c 1 1o @16,b 9 0 1r @1k,b 3 0 1u @1y,b 4 0 1x @2c,b 6 0 20 @34,7 3 0 2 3 1 0 26 @e,b 6 1 29 @s,b 8 0 2c @16,b 9 0 2f @e,c 1 2i @1y,b 3 0 2l @2c,b 4 0 2o @2c,c 0 2r @34,9 3 2 1 0 2x @e,b 6 1 30 @s,b 8 0 33 @e,c 1 36 @1k,b 9 0 39 @1y,b 3 0 3c @2c,b 4 0 3f @2c,c 0 3i a 1a 12 @37,8 1 1 3 1 0 4 @e,b 6 1 7 @s,b 9 0 a @e,c 1 d @1k,b 3 0 g @1y,b 4 0 j @1y,c 0 m @2q,9 @hl,4 s @e,b 6 1 v @s,b 8 0 y @16,b 9 0 11 @1k,b 3 0 @kb,8 @1y,4 4 0 17 @1y,c 0 1a @34,8 2 @hl,4 1d @e,b 6 1 1g @s,b 7 0 1j @16,b 9 0 1m @e,c 1 1p @1y,b 3 0 1s @2c,b 4 0 1v @2c,c 0 1y @34,9 @hl,4 24 @e,b 6 1 27 @s,b 7 0 2a @16,b 9 0 2d @1k,b 3 0 2g @1y,b 4 0 2j @1y,c 0 2m @34,6 2 0 2 @hl,4 2s @e,b 7 0 2v @s,b 8 0 2y @16,b 9 0 31 @e,c 1 34 @1y,b 3 0 37 @2c,b 4 0 3a @2q,b 5 0 3d @34,9 @hl,4 3j a 1b @al,7 @h,5 7 0 2 @v,b 8 0 5 @e,c 1 8 @1n,b 9 0 b @21,b 3 0 e @2f,b 4 0 h @2t,b 5 0 k @37,8 3 @hl,4 q @e,b 7 0 t @e,c 1 w @16,b 9 0 z @e,c 1 @jj,7 @1y,5 3 0 15 @2c,b 4 0 18 @2q,b 5 0 1b @34,9 @zk,4 1h @e,b 7 0 1k @e,c 1 1n @16,b 8 0 1q @1k,b 9 0 1t @1y,b 3 0 1w @2c,b 4 0 1z @2q,b 5 0 22 @34,7 1 @ww,4 0 28 @e,b 8 0 2b @s,b 9 0 2e @e,c 1 2h @1k,b 3 0 2k @1y,b 4 0 2n @2c,b 5 0 2q @2q,9 @tq,4 2w @e,b 8 0 2z @e,c 1 32 @16,b 9 0 35 @1k,b 3 0 38 @1y,b 4 0 3b @2c,b 5 0 3e"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block017

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block018

def data : Exact.Certificate.CompactData.Payload := ⟨1690, "3 a 1c 15 a 0 2 1 2 2 2 1 2 1 3 1 0 0 @e,b 7 0 3 @s,b 9 0 6 @e,c 1 9 @1k,b 3 0 c @1y,b 4 0 f @2c,b 5 0 i @2q,9 2 2 1 0 l @e,b 7 0 o @s,b 8 0 r @16,b 9 0 u @1k,b 3 0 x @1y,b 4 0 10 @2c,b 5 0 13 @34,8 3 0 3 1 0 16 @e,b 7 0 19 @e,c 1 1c @16,b 9 0 1f @e,c 1 1i @1y,b 3 0 1l @2c,b 4 0 1o @2q,b 5 0 1r @34,9 1 2 1 0 1x @e,b 7 0 20 @e,c 1 23 @16,b 9 0 26 @1k,b 3 0 29 @1y,b 4 0 2c @2c,b 5 0 2f @34,7 2 0 2 3 1 0 2i @e,b 6 0 2l @s,b 8 0 2o @16,b 9 0 2r @e,c 1 2u @1y,b 3 0 2x @2c,b 4 0 30 @2q,b 5 0 33 @34,9 3 2 1 0 39 @e,b 6 0 3c @s,b 8 0 3f @e,c 1 3i a 1d @g1,8 @1n,4 9 0 1 @21,b 3 0 4 @2f,b 4 0 7 @2t,b 5 0 a @37,8 1 @hl,4 g @e,b 6 0 j @s,b 9 0 m @e,c 1 p @1k,b 3 0 s @1y,b 4 0 v @2c,b 5 0 y @2q,9 @hl,4 11 @e,b 6 0 14 @s,b 8 0 17 @16,b 9 0 1a @1k,b 3 0 1d @1y,b 4 0 1g @2c,b 5 0 1j @34,8 2 @hl,4 1m @e,b 6 0 1p @s,b 7 0 1s @16,b 9 0 1v @e,c 1 1y @1y,b 3 0 21 @2c,b 4 0 24 @2q,b 5 0 27 @34,9 @hl,4 2a @e,b 6 0 2d @s,b 7 0 2g @16,b 9 0 2j @1k,b 3 0 2m @1y,b 4 0 2p @2c,b 5 0 2s @34,7 3 0 @q5,4 2v @e,b 6 0 2y @e,c 1 31 @16,b 8 0 34 @1k,b 9 0 37 @1y,b 3 0 3a @2c,b 4 0 3d @2q,b 5 0 3g a 1e 12 @37,6 @36,4 2 1 0 2 @e,b 7 0 5 @s,b 8 0 8 @16,b 9 0 b @1k,b 3 0 e @1y,b 4 0 h @2c,b 5 0 k @e,c 1 n @34,8 @qm,5 t @e,b 7 0 w @e,c 1 z @16,b 9 0 @4o,9 @qm,5 @114,7 @1y,5 4 0 18 @2c,b 5 0 1b @e,c 1 1e @34,7 1 @hz,5 1k @e,b 8 0 1n @s,b 9 0 1q @16,b 3 0 1t @1k,b 4 0 1w @1y,b 5 0 1z @e,c 1 22 @34,7 2 @c5,5 28 @e,b 6 0 2b @s,b 8 0 2e @16,b 9 0 2h @1k,b 3 0 2k @1y,b 4 0 2n @2c,b 5 0 2q @e,c 1 2t @34,5 @c1,4 @184,4 2z @e,b 7 0 32 @s,b 9 0 35 @e,c 1 38 @1k,b 3 0 3b @1y,b 4 0 3e @e,c 1 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block018

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block019

def data : Exact.Certificate.CompactData.Payload := ⟨1592, "3 a 1f 12 a 0 2 1 2 3 0 2 2 1 3 6 0 0 @e,9 2 2 1 0 6 @e,b 7 0 9 @s,b 8 0 c @16,b 9 0 f @1k,b 3 0 i @1y,b 4 0 l @e,c 1 o @2q,b 6 0 r @34,7 3 1 @34,4 x @e,b 6 1 10 @s,b 8 0 13 @16,b 9 0 16 @1k,b 3 0 19 @1y,b 4 0 1c @e,c 1 1f @2c,c 0 1i @34,8 2 1 2 1 0 1o @e,b 6 1 1r @s,b 7 0 1u @16,b 9 0 1x @1k,b 3 0 20 @1y,b 4 0 23 @e,c 1 26 @2c,c 0 29 @34,6 1 1 2 1 3 1 0 2f @e,b 7 0 2i @s,b 9 0 2l @e,c 1 2o @1k,b 3 0 2r @1y,b 4 0 2u @e,c 1 2x @2q,9 @c2,4 33 @e,b 7 0 36 @s,b 8 0 39 @16,b 9 0 3c @1k,b 3 0 3f @1y,b 4 0 3i a 1g @ev,7 @h,6 1 1 @37,8 3 @8n,4 7 @e,b 7 0 a @e,c 1 d @16,b 9 0 g @1k,b 3 0 j @1y,b 4 0 m @e,c 1 p @34,7 2 @2s,4 0 v @e,b 6 0 y @s,b 9 0 11 @e,c 1 14 @1k,b 3 0 17 @1y,b 4 0 1a @e,c 1 1d @2q,9 @kb,4 1j @e,b 6 0 1m @s,b 8 0 1p @16,b 9 0 1s @1k,b 3 0 1v @1y,b 4 0 1y @e,c 1 21 @34,8 2 0 3 1 0 27 @e,b 6 0 2a @s,b 7 0 2d @16,b 9 0 2g @e,c 1 2j @1y,b 3 0 2m @2c,b 4 0 2p @e,c 1 2s @34,6 2 @q6,4 1 0 2y @e,b 7 0 31 @s,b 8 0 34 @16,b 9 0 37 @1k,b 3 0 3a @1y,b 4 0 3d @e,c 1 3g @2q,b 5 0 3j a 1h @al,7 2 @hb,4 1 0 5 @e,b 8 0 8 @s,b 9 0 b @16,b 3 0 e @1k,b 4 0 h @e,c 1 k @2c,b 5 0 n @37,7 @5y,4 1 0 t @e,b 6 0 w @s,b 8 0 z @16,b 9 0 @y0,7 @1k,5 3 0 15 @1y,b 4 0 18 @e,c 1 1b @2q,b 5 0 1e @34,4 @z5,4 @ca,4 0 1k @e,b 8 0 1n @s,b 9 0 1q @e,c 1 1t @1k,b 3 0 1w @e,c 1 1z @2c,b 5 0 22 @2q,b 6 0 25 @34,9 3 2 1 0 2b @e,b 8 0 2e @e,c 1 2h @16,b 9 0 2k @1k,b 3 0 2n @e,c 1 2q @2c,b 5 0 2t @2q,b 6 0 2w @34,8 @w2,5 32 @e,b 7 0 35 @s,b 9 0 38 @e,c 1 3b @1k,b 3 0 3e @e,c 1 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block019

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block020

def data : Exact.Certificate.CompactData.Payload := ⟨1592, "3 a 1i 12 a 0 2 1 3 0 2 2 2 1 3 5 0 0 @e,b 6 0 3 @s,9 2 2 1 0 9 @e,b 7 0 c @s,b 8 0 f @16,b 9 0 i @1k,b 3 0 l @e,c 1 o @2c,b 5 0 r @2q,b 6 0 u @34,7 3 1 @34,4 10 @e,b 6 1 13 @s,b 8 0 16 @16,b 9 0 19 @1k,b 3 0 1c @e,c 1 1f @2c,b 5 0 1i @2c,c 0 1l @34,6 @33,4 2 1 0 1r @e,b 7 0 1u @s,b 8 0 1x @16,b 9 0 20 @1k,b 3 0 23 @e,c 1 26 @2c,b 5 0 29 @e,c 1 2c @34,7 2 @68,5 2i @e,b 6 0 2l @s,b 8 0 2o @16,b 9 0 2r @1k,b 3 0 2u @e,c 1 2x @2c,b 5 0 30 @e,c 1 33 @34,5 1 1 2 1 2 3 1 0 39 @e,b 8 0 3c @s,b 9 0 3f @e,c 1 3i a 1j @ev,6 @1n,6 3 0 1 @e,c 1 4 @2f,b 6 0 7 @2t,9 3 2 1 0 d @e,b 8 0 g @e,c 1 j @16,b 9 0 m @1k,b 3 0 p @e,c 1 s @2c,b 6 0 v @34,8 @2w,4 0 11 @e,b 7 0 14 @s,b 9 0 17 @e,c 1 1a @1k,b 3 0 1d @e,c 1 1g @2c,b 6 0 1j @2q,9 @kp,4 1p @e,b 7 0 1s @s,b 8 0 1v @16,b 9 0 1y @1k,b 3 0 21 @e,c 1 24 @2c,b 6 0 27 @34,8 3 1 2 1 0 2d @e,b 7 0 2g @e,c 1 2j @16,b 9 0 2m @1k,b 3 0 2p @e,c 1 2s @2c,b 6 0 2v @34,7 @jy,4 1 0 31 @e,b 6 1 34 @s,b 8 0 37 @16,b 9 0 3a @1k,b 3 0 3d @e,c 1 3g @1y,c 0 3j a 1k @al,7 2 @5l,5 0 5 @e,b 8 0 8 @s,b 9 0 b @e,c 1 e @1k,b 3 0 h @e,c 1 k @2c,b 5 0 n @2q,9 @gf,4 t @e,b 8 0 w @e,c 1 z @16,b 9 0 @j5,7 @1k,5 3 0 15 @e,c 1 18 @2c,b 5 0 1b @34,8 @2w,4 0 1h @e,b 7 0 1k @s,b 9 0 1n @e,c 1 1q @1k,b 3 0 1t @e,c 1 1w @2c,b 5 0 1z @2q,9 @114,4 25 @e,b 7 0 28 @s,b 8 0 2b @16,b 9 0 2e @1k,b 3 0 2h @e,c 1 2k @2c,b 5 0 2n @34,8 @2u,4 0 2q @e,b 7 0 2t @e,c 1 2w @16,b 9 0 2z @1k,b 3 0 32 @e,c 1 35 @2c,b 5 0 38 @34,7 2 @13j,4 0 3e @e,b 6 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block020

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block021

def data : Exact.Certificate.CompactData.Payload := ⟨1606, "3 a 1l 13 a 0 2 1 3 1 2 2 0 2 3 8 0 0 @e,b 9 0 3 @e,c 1 6 @16,b 3 0 9 @e,c 1 c @1y,b 5 0 f @2c,9 3 2 1 0 l @e,b 6 0 o @s,b 8 0 r @e,c 1 u @1k,b 9 0 x @1y,b 3 0 10 @e,c 1 @52,a 3 2 5 0 16 @34,8 1 1 3 1 0 1c @e,b 6 0 1f @s,b 9 0 1i @e,c 1 1l @1k,b 3 0 1o @e,c 1 1r @2c,b 5 0 1u @2q,9 2 2 1 0 20 @e,b 6 0 23 @s,b 8 0 26 @16,b 9 0 29 @1k,b 3 0 2c @e,c 1 2f @2c,b 5 0 2i @34,8 2 0 3 1 0 2l @e,b 6 0 2o @s,b 7 0 2r @16,b 9 0 2u @e,c 1 2x @1y,b 3 0 30 @e,c 1 33 @2q,b 5 0 36 @34,6 3 0 2 @5u,4 3c @e,b 7 0 3f @s,b 8 0 3i a 1m 12 @19,b 9 0 1 @1n,b 3 0 4 @e,c 1 7 @2f,b 5 0 a @e,c 1 d @37,7 1 @91,5 j @e,b 8 0 m @s,b 9 0 p @16,b 3 0 s @e,c 1 v @1y,b 5 0 y @e,c 1 11 @34,5 2 0 2 @3a,4 0 17 @e,b 7 0 1a @s,b 9 0 1d @e,c 1 1g @1k,b 3 0 1j @e,c 1 1m @2c,b 4 0 1p @2q,b 6 0 1s @34,9 @ev,4 1y @e,b 7 0 21 @s,b 8 0 24 @16,b 9 0 27 @1k,b 3 0 2a @e,c 1 2d @2c,b 4 0 2g @2q,b 6 0 2j @34,7 @fc,4 1 0 2p @e,b 6 1 2s @s,b 8 0 2v @16,b 9 0 2y @1k,b 3 0 31 @e,c 1 34 @2c,b 4 0 37 @2c,c 0 3a @34,6 1 1 @9c,5 3g @e,b 7 0 3j a 1n @a7,7 @v,5 9 0 2 @e,c 1 5 @1n,b 3 0 8 @e,c 1 b @2f,b 4 0 e @2t,9 @nw,4 k @e,b 7 0 n @s,b 8 0 q @16,b 9 0 t @1k,b 3 0 w @e,c 1 z @2c,b 4 0 @jj,6 2 1 @tc,6 18 @e,b 6 0 1b @s,b 9 0 1e @e,c 1 1h @1k,b 3 0 1k @e,c 1 1n @2c,b 4 0 1q @2q,9 @tc,4 1w @e,b 6 0 1z @s,b 8 0 22 @16,b 9 0 25 @1k,b 3 0 28 @e,c 1 2b @2c,b 4 0 2e @34,8 @e6,4 0 2k @e,b 6 0 2n @s,b 7 0 2q @16,b 9 0 2t @e,c 1 2w @1y,b 3 0 2z @e,c 1 32 @2q,b 4 0 35 @34,6 @kc,5 1 0 3b @e,b 7 0 3e @s,b 8 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block021

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block022

def data : Exact.Certificate.CompactData.Payload := ⟨1620, "3 a 1o 12 a 0 2 1 3 2 2 0 2 2 2 9 0 0 @e,b 3 0 3 @e,c 1 6 @16,b 4 0 9 @1k,b 5 0 c @1y,7 1 1 2 2 1 0 i @e,b 8 0 l @s,b 9 0 o @16,b 3 0 r @e,c 1 u @1y,b 4 0 x @2c,b 5 0 10 @34,7 @4p,4 1 0 16 @e,b 6 0 19 @s,b 8 0 1c @16,b 9 0 1f @1k,b 3 0 1i @e,c 1 1l @2c,b 4 0 1o @2q,b 5 0 1r a 0 @30,6 @6z,4 0 1x @e,b 7 0 20 @s,b 8 0 23 @16,b 9 0 26 @e,c 1 29 @1y,b 2 0 2c @2c,b 4 0 2f @2q,b 5 0 2i @34,9 3 2 1 0 2o @e,b 7 0 2r @s,b 8 0 2u @e,c 1 2x @1k,b 9 0 30 @1y,b 2 0 33 @2c,b 4 0 36 @2q,b 5 0 39 @34,8 3 1 3 1 0 3f @e,b 7 0 3i a 1p @ev,4 @h,9 1 1 @19,b 9 0 4 @e,c 1 7 @21,b 2 0 a @2f,b 4 0 d @2t,b 5 0 g @37,9 @f9,4 m @e,b 7 0 p @e,c 1 s @16,b 8 0 v @1k,b 9 0 y @1y,b 2 0 11 @2c,b 4 0 14 @2q,b 5 0 17 @34,7 @9g,4 1 0 1d @e,b 8 0 1g @s,b 9 0 1j @e,c 1 1m @1k,b 2 0 1p @1y,b 4 0 1s @2c,b 5 0 1v @2q,b 6 0 1y @34,9 @cj,4 24 @e,b 8 0 27 @e,c 1 2a @16,b 9 0 2d @1k,b 2 0 2g @1y,b 4 0 2j @2c,b 5 0 2m @2q,b 6 0 2p @34,8 @cl,4 0 2v @e,b 7 0 2y @s,b 9 0 31 @e,c 1 34 @1k,b 2 0 37 @1y,b 4 0 3a @2c,b 5 0 3d @2q,b 6 0 3g a 1q 13 @37,9 @rs,4 2 @e,b 7 0 5 @s,b 8 0 8 @16,b 9 0 b @1k,b 2 0 e @1y,b 4 0 h @2c,b 5 0 k @2q,b 6 0 n @34,6 3 1 @6b,5 q @e,b 7 0 t @s,b 9 0 w @e,c 1 z @1k,b 2 0 @jx,7 @1y,5 4 0 15 @2c,b 5 0 18 @e,c 1 1b @34,5 @33,4 @s6,4 1h @e,b 8 0 1k @s,b 9 0 1n @e,c 1 1q @1k,b 2 0 1t @1y,b 4 0 1w @e,c 1 1z @2q,b 6 0 22 @34,8 @cj,5 28 @e,b 7 0 2b @s,b 9 0 2e @e,c 1 2h @1k,b 2 0 2k @1y,b 4 0 2n @e,c 1 2q @2q,b 6 0 2t @34,4 1 @146,4 @ye,4 2z @e,b 7 0 32 @s,b 8 0 35 @16,b 9 0 38 @e,c 1 3b @1y,b 2 0 3e @2c,b 6 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block022

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block023

def data : Exact.Certificate.CompactData.Payload := ⟨1606, "3 a 1r 11 a 0 2 2 1 1 1 2 2 3 2 1 0 3 @e,b 7 0 6 @s,b 8 0 9 @e,c 1 c @1k,b 9 0 f @1y,b 2 0 i @2c,b 6 0 l @2q,8 3 2 2 1 0 r @e,b 7 0 u @e,c 1 x @16,b 8 0 10 @1k,b 9 0 13 @1y,b 2 0 16 @2c,b 6 0 19 @34,7 3 1 2 3 1 0 1f @e,b 8 0 1i @s,b 9 0 1l @e,c 1 1o @1k,b 2 0 1r @1y,b 6 0 1u @e,c 1 1x @2q,8 2 1 3 1 0 23 @e,b 7 0 26 @s,b 9 0 29 @e,c 1 2c @1k,b 2 0 2f @1y,b 6 0 2i @e,c 1 2l @2q,9 @86,4 2r @e,b 7 0 2u @s,b 8 0 2x @16,b 9 0 30 @1k,b 2 0 33 @1y,b 6 0 36 @e,c 1 39 @34,6 2 @dn,4 1 0 3f @e,b 7 0 3i a 1s 12 @v,b 8 0 1 @19,b 9 0 4 @e,c 1 7 @21,b 2 0 a @2f,b 5 0 d @2t,9 @gf,4 j @e,b 7 0 m @s,b 8 0 p @e,c 1 s @1k,b 9 0 v @1y,b 2 0 y @2c,b 5 0 @j5,7 @ax,4 3 1 0 17 @e,b 7 0 1a @e,c 1 1d @16,b 9 0 1g @e,c 1 1j @1y,b 2 0 1m @2c,b 5 0 1p @2q,9 @j5,4 1v @e,b 7 0 1y @e,c 1 21 @16,b 8 0 24 @1k,b 9 0 27 @1y,b 2 0 2a @2c,b 5 0 2d @34,7 @87,4 1 0 2j @e,b 8 0 2m @s,b 9 0 2p @e,c 1 2s @1k,b 2 0 2v @1y,b 5 0 2y @2c,b 6 0 31 @2q,9 @rb,4 37 @e,b 8 0 3a @e,c 1 3d @16,b 9 0 3g @1k,b 2 0 3j a 1t @oo,7 @21,5 5 0 2 @2f,b 6 0 5 @37,8 @ly,5 b @e,b 7 0 e @s,b 9 0 h @e,c 1 k @1k,b 2 0 n @1y,b 5 0 q @2c,b 6 0 t @2q,9 @u4,4 w @e,b 7 0 z @s,b 8 0 @jj,8 @lj,4 9 0 15 @1k,b 2 0 18 @1y,b 5 0 1b @2c,b 6 0 1e @34,8 3 0 3 1 0 1h @e,b 7 0 1k @e,c 1 1n @16,b 9 0 1q @e,c 1 1t @1y,b 2 0 1w @2c,b 5 0 1z @2q,b 6 0 22 @34,7 3 0 @x8,4 28 @e,b 6 1 2b @s,b 8 0 2e @16,b 9 0 2h @e,c 1 2k @1y,b 2 0 2n @2c,b 5 0 2q @2c,c 0 2t @34,9 @15s,4 2z @e,b 6 1 32 @s,b 8 0 35 @e,c 1 38 @1k,b 9 0 3b @1y,b 2 0 3e @2c,b 5 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block023

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block024

def data : Exact.Certificate.CompactData.Payload := ⟨1592, "3 a 1u 12 a 0 2 2 1 1 2 3 0 3 2 6 0 0 @e,8 1 1 3 1 0 6 @e,b 6 1 9 @s,b 9 0 c @e,c 1 f @1k,b 2 0 i @1y,b 5 0 l @1y,c 0 o @2q,9 2 2 1 0 u @e,b 6 1 x @s,b 8 0 10 @16,b 9 0 13 @1k,b 2 0 16 @1y,b 5 0 19 @1y,c 0 1c @34,6 3 0 2 2 3 1 0 1i @e,b 7 0 1l @s,b 8 0 1o @16,b 9 0 1r @e,c 1 1u @1y,b 2 0 1x @2c,b 5 0 20 @e,c 1 23 @34,8 3 @5u,4 29 @e,b 7 0 2c @e,c 1 2f @16,b 8 0 2i @1k,b 9 0 2l @1y,b 2 0 2o @2c,b 5 0 2r @e,c 1 2u @34,7 @9f,5 0 30 @e,b 8 0 33 @s,b 9 0 36 @e,c 1 39 @1k,b 2 0 3c @1y,b 5 0 3f @e,c 1 3i a 1v 11 @2t,9 3 2 1 0 4 @e,b 8 0 7 @e,c 1 a @16,b 9 0 d @1k,b 2 0 g @1y,b 5 0 j @e,c 1 m @37,8 2 @h7,4 s @e,b 7 0 v @s,b 9 0 y @e,c 1 @4a,9 2 @h7,4 14 @1y,b 5 0 17 @e,c 1 1a @2q,9 @h7,4 1g @e,b 7 0 1j @s,b 8 0 1m @16,b 9 0 1p @1k,b 2 0 1s @1y,b 5 0 1v @e,c 1 1y @34,7 @2u,5 0 24 @e,b 6 0 27 @s,b 9 0 2a @e,c 1 2d @1k,b 2 0 2g @1y,b 5 0 2j @e,c 1 2m @2q,9 @mn,4 2s @e,b 6 0 2v @s,b 8 0 2y @16,b 9 0 31 @1k,b 2 0 34 @1y,b 5 0 37 @e,c 1 3a @34,5 @pt,4 @mn,4 3g @e,b 7 0 3j a 1w @tc,6 @v,6 8 0 2 @19,b 9 0 5 @e,c 1 8 @21,b 2 0 b @2f,b 4 0 e @2t,9 @gf,4 k @e,b 7 0 n @s,b 8 0 q @e,c 1 t @1k,b 9 0 w @1y,b 2 0 z @2c,b 4 0 @4o,9 3 @xm,4 18 @e,b 7 0 1b @e,c 1 1e @16,b 9 0 1h @e,c 1 1k @1y,b 2 0 1n @2c,b 4 0 1q @2q,9 @xm,4 1w @e,b 7 0 1z @e,c 1 22 @16,b 8 0 25 @1k,b 9 0 28 @1y,b 2 0 2b @2c,b 4 0 2e @34,7 2 @re,5 2k @e,b 8 0 2n @s,b 9 0 2q @e,c 1 2t @1k,b 2 0 2w @1y,b 4 0 2z @2c,b 6 0 32 @2q,9 @rb,4 35 @e,b 8 0 38 @e,c 1 3b @16,b 9 0 3e @1k,b 2 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block024

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block025

def data : Exact.Certificate.CompactData.Payload := ⟨1676, "3 a 1x 14 a 0 2 2 1 @2,4 3 2 4 0 0 @e,b 6 0 3 @s,8 2 1 3 1 0 6 @e,b 7 0 9 @s,b 9 0 c @e,c 1 f @1k,b 2 0 i @1y,b 4 0 l @2c,b 6 0 o @2q,9 2 2 1 0 r @e,b 7 0 u @s,b 8 0 x @16,b 9 0 10 @1k,b 2 0 13 @1y,b 4 0 16 @2c,b 6 0 19 @34,8 3 0 3 1 0 1c @e,b 7 0 1f @e,c 1 1i @16,b 9 0 1l @e,c 1 1o @1y,b 2 0 1r @2c,b 4 0 1u @2q,b 6 0 1x @34,7 3 0 2 3 1 0 23 @e,b 6 1 26 @s,b 8 0 29 @16,b 9 0 2c @e,c 1 2f @1y,b 2 0 2i @2c,b 4 0 2l @2c,c 0 2o @34,9 3 2 1 0 2u @e,b 6 1 2x @s,b 8 0 30 @e,c 1 33 @1k,b 9 0 36 @1y,b 2 0 39 @2c,b 4 0 3c @2c,c 0 3f a 1y @a7,8 3 1 @ev,4 1 @e,b 6 1 4 @s,b 9 0 7 @e,c 1 a @1k,b 2 0 d @1y,b 4 0 g @1y,c 0 j @2q,9 @ev,4 p @e,b 6 1 s @s,b 8 0 v @16,b 9 0 y @1k,b 2 0 11 @1y,b 4 0 @kp,8 @1y,5 0 17 @34,8 2 @ev,4 1a @e,b 6 1 1d @s,b 7 0 1g @16,b 9 0 1j @e,c 1 1m @1y,b 2 0 1p @2c,b 4 0 1s @2c,c 0 1v @34,6 2 0 2 @ev,4 21 @e,b 7 0 24 @s,b 8 0 27 @16,b 9 0 2a @e,c 1 2d @1y,b 2 0 2g @2c,b 4 0 2j @2q,b 5 0 2m @34,9 @ev,4 2s @e,b 7 0 2v @s,b 8 0 2y @e,c 1 31 @1k,b 9 0 34 @1y,b 2 0 37 @2c,b 4 0 3a @2q,b 5 0 3d @34,8 3 @tn,4 3j a 1z @uw,7 @h,5 7 0 2 @e,c 1 5 @19,b 9 0 8 @e,c 1 b @21,b 2 0 e @2f,b 4 0 h @2t,b 5 0 k @37,7 1 1 @oa,4 q @e,b 8 0 t @s,b 9 0 w @e,c 1 z @1k,b 2 0 12 @1y,b 4 0 15 @2c,b 5 0 18 @2q,9 @nw,4 1b @e,b 8 0 1e @e,c 1 1h @16,b 9 0 1k @1k,b 2 0 1n @1y,b 4 0 1q @2c,b 5 0 1t @34,8 @l6,4 0 1z @e,b 7 0 22 @s,b 9 0 25 @e,c 1 28 @1k,b 2 0 2b @1y,b 4 0 2e @2c,b 5 0 2h @2q,9 @12a,4 2k @e,b 7 0 2n @s,b 8 0 2q @16,b 9 0 2t @1k,b 2 0 2w @1y,b 4 0 2z @2c,b 5 0 32 @34,8 @12a,5 35 @e,b 7 0 38 @e,c 1 3b @16,b 9 0 3e @e,c 1 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block025

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block026

def data : Exact.Certificate.CompactData.Payload := ⟨1620, "3 a 20 14 a 0 2 2 1 2 2 1 3 0 3 2 0 0 @e,b 4 0 3 @s,b 5 0 6 @16,7 2 0 2 3 1 0 c @e,b 6 0 f @s,b 8 0 i @16,b 9 0 l @e,c 1 o @1y,b 2 0 r @2c,b 4 0 u @2q,b 5 0 x @34,9 3 2 1 0 13 @e,b 6 0 16 @s,b 8 0 19 @e,c 1 1c @1k,b 9 0 1f @1y,b 2 0 1i @2c,b 4 0 1l @2q,b 5 0 1o @34,8 1 1 3 1 0 1u @e,b 6 0 1x @s,b 9 0 20 @e,c 1 23 @1k,b 2 0 26 @1y,b 4 0 29 @2c,b 5 0 2c @2q,9 2 2 1 0 2f @e,b 6 0 2i @s,b 8 0 2l @16,b 9 0 2o @1k,b 2 0 2r @1y,b 4 0 2u @2c,b 5 0 2x @34,8 2 0 3 1 0 30 @e,b 6 0 33 @s,b 7 0 36 @16,b 9 0 39 @e,c 1 3c @1y,b 2 0 3f @2c,b 4 0 3i a 21 @az,9 2 @ev,4 1 @37,6 3 0 @6e,4 0 4 @e,b 7 0 7 @s,b 8 0 a @16,b 9 0 d @1k,b 2 0 g @1y,b 4 0 j @2c,b 5 0 m @e,c 1 p @34,7 1 @br,5 v @e,b 9 0 y @e,c 1 11 @16,b 2 0 @kp,7 @1k,5 4 0 17 @1y,b 5 0 1a @e,c 1 1d @34,5 @5t,4 @eh,4 1j @e,b 7 0 1m @s,b 9 0 1p @e,c 1 1s @1k,b 2 0 1v @1y,b 4 0 1y @e,c 1 21 @2q,b 6 0 24 @34,9 @ev,4 2a @e,b 7 0 2d @s,b 8 0 2g @16,b 9 0 2j @1k,b 2 0 2m @1y,b 4 0 2p @e,c 1 2s @2q,b 6 0 2v @34,7 3 @hz,5 31 @e,b 6 1 34 @s,b 8 0 37 @16,b 9 0 3a @1k,b 2 0 3d @1y,b 4 0 3g @e,c 1 3j a 22 10 @2f,c 0 2 @37,6 1 1 @c9,4 0 8 @e,b 8 0 b @s,b 9 0 e @e,c 1 h @1k,b 2 0 k @1y,b 4 0 n @e,c 1 q @2q,9 @tq,4 w @e,b 8 0 z @e,c 1 12 @16,b 9 0 15 @1k,b 2 0 18 @1y,b 4 0 1b @e,c 1 1e @34,8 @2v,4 0 1k @e,b 7 0 1n @s,b 9 0 1q @e,c 1 1t @1k,b 2 0 1w @1y,b 4 0 1z @e,c 1 22 @2q,9 @tc,4 28 @e,b 7 0 2b @s,b 8 0 2e @16,b 9 0 2h @1k,b 2 0 2k @1y,b 4 0 2n @e,c 1 2q @34,7 @ys,6 2w @e,b 6 0 2z @s,b 9 0 32 @e,c 1 35 @1k,b 2 0 38 @1y,b 4 0 3b @e,c 1 3e"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block026

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block027

def data : Exact.Certificate.CompactData.Payload := ⟨1620, "3 a 23 13 a 0 2 2 1 3 1 2 2 0 3 1 0 0 @e,b 6 0 3 @s,b 7 0 6 @16,b 9 0 9 @e,c 1 c @1y,b 2 0 f @2c,b 4 0 i @e,c 1 l @34,6 2 0 2 2 2 1 0 r @e,b 7 0 u @s,b 8 0 x @16,b 9 0 10 @1k,b 2 0 @52,7 @1y,5 4 0 16 @e,c 1 19 @2q,b 5 0 1c @34,7 1 1 1 3 1 0 1i @e,b 9 0 1l @e,c 1 1o @16,b 2 0 1r @1k,b 4 0 1u @e,c 1 1x @2c,b 5 0 20 @34,4 @5s,6 3 1 0 26 @e,b 7 0 29 @s,b 9 0 2c @e,c 1 2f @1k,b 2 0 2i @1y,b 3 0 2l @2c,b 5 0 2o @2q,b 6 0 2r @34,9 @8y,4 2x @e,b 7 0 30 @s,b 8 0 33 @16,b 9 0 36 @1k,b 2 0 39 @1y,b 3 0 3c @2c,b 5 0 3f @2q,b 6 0 3i a 24 12 @37,7 3 @91,5 1 @e,b 6 1 4 @s,b 9 0 7 @e,c 1 a @1k,b 2 0 d @1y,b 3 0 g @2c,b 5 0 j @2c,c 0 m @34,6 3 1 1 2 3 1 0 s @e,b 8 0 v @s,b 9 0 y @e,c 1 11 @1k,b 2 0 14 @1y,b 3 0 17 @2c,b 5 0 1a @e,c 1 1d @34,8 @cj,5 1j @e,b 7 0 1m @s,b 9 0 1p @e,c 1 1s @1k,b 2 0 1v @1y,b 3 0 1y @2c,b 5 0 21 @e,c 1 24 @34,5 1 1 1 2 @68,4 2a @e,b 7 0 2d @s,b 8 0 2g @16,b 9 0 2j @e,c 1 2m @1y,b 2 0 2p @2c,b 3 0 2s @2q,9 3 2 1 0 2y @e,b 7 0 31 @s,b 8 0 34 @e,c 1 37 @1k,b 9 0 3a @1y,b 2 0 3d @2c,b 3 0 3g a 25 @ev,6 @nu,5 3 1 0 2 @e,b 7 0 5 @e,c 1 8 @16,b 9 0 b @e,c 1 e @1y,b 2 0 h @2c,b 3 0 k @2q,9 @tq,4 q @e,b 7 0 t @e,c 1 w @16,b 8 0 z @1k,b 9 0 @4o,a @di,4 15 @2c,b 3 0 18 @34,7 2 @h7,5 1e @e,b 8 0 1h @s,b 9 0 1k @e,c 1 1n @1k,b 2 0 1q @1y,b 3 0 1t @2c,b 6 0 1w @2q,9 @az,4 22 @e,b 8 0 25 @e,c 1 28 @16,b 9 0 2b @1k,b 2 0 2e @1y,b 3 0 2h @2c,b 6 0 2k @34,8 @w2,5 2q @e,b 7 0 2t @s,b 9 0 2w @e,c 1 2z @1k,b 2 0 32 @1y,b 3 0 35 @2c,b 6 0 38 @2q,9 @14m,4 3b @e,b 7 0 3e @s,b 8 0 3h"⟩
def groups := bundles data
theorem accepted : groups.all DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundle.tested=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Block027
