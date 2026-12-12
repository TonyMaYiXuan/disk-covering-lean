module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router

@[expose] public section
namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block005

def data : Exact.Certificate.CompactData.Payload := ⟨230, "6 b 0 1 1 2 2 1 2 2 2 2 1 b 0 3 6 9 c f i l o r u 0 0 @q,6 2 @5,5 @q,m @1j,4 r 0 1 2 3 4 5 6 8 9 b c d e f h j k l m n o q s t u v w 1 0 0 d 4 b 24 2b 2c 2e 39 4c 4q 4u 4z 5n 5q 0 4 24 2w 39 3a 0 8 1y 24 2w 3a 4z 5h 5q 5t 0 4 1y 4z 5h 5i @28,a 2 1 2 u @28,7 7 @29,7 g h i @2a,5 p @2b,6 @3h,b @4x,o @4y,5 @5n,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block005

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block006

def data : Exact.Certificate.CompactData.Payload := ⟨175, "6 b 0 1 1 2 2 2 2 1 2 1 2 t 0 1 2 3 4 5 6 8 9 a b c e f g h i k l m n o p q s t u v w 0 0 @18,a 2 1 b 0 3 6 9 c f i l o r u @q,a 2 1 1 2 @q,o @1g,p 2 0 @1g,o 2 1 @2w,f"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block006

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block007

def data : Exact.Certificate.CompactData.Payload := ⟨157, "6 b 0 1 2 0 2 1 2 @1,4 b 0 3 6 9 c f i l o r u 0 0 @q,6 @r,6 @q,l @1i,5 @q,m @29,4 @q,n 2 1 @2w,j 1 1 @3m,k"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block007

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block008

def data : Exact.Certificate.CompactData.Payload := ⟨230, "6 b 0 1 2 1 1 2 1 2 2 2 2 t 0 1 2 3 4 5 6 7 8 9 b c d e f g h i k l m n o q s t u v w 0 0 @18,7 @19,5 @18,b a b c @18,5 j k l @18,i @2i,4 @18,g @17,5 @2g,j @2i,4 u @2g,i @3o,5 p @19,i 2 1 b 0 3 6 9 c f i l o r u @4f,7 2 0 @r,5 @q,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block008

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block009

def data : Exact.Certificate.CompactData.Payload := ⟨3703, String.intercalate " " [
    "6 b 0 1 2 1 2 1 1 2 2 2 2 b 0 3 6 9 c f i l o r u 0 0 @q,7 @u,4 3 w 0 1 2 3 4 5 6 7 8 9 a b c d e f g h i j k l m n o p q s t u v w @1b,c 2 2 m 0 1 2 4 5 6 8 b c e @14,5 o @11,6 f x8 0 0 0 0 n 0 0 x 0 0 1c 0 0 17 0 0 i 0 0 s 0 0 1r 0 0 12 0 0 1w 0 0 26 0 0 2b 0 0 1h 0 0 1m 0 0 21 7u b 3 j x 1h 25 34 4c 4l 4p 56 59 0 4 x 1c 1h 1j 0 4 j 18 1c 1d 0 6 8 18 4p 4s 59 5a 0 6 1 8 4l 4o 4s 4u 0 4 1 4l 4o 4p 8 8 8 h 1d 4p 4u 4w 5a 5b 0 4 8 e h j 0 4 3 c e f 0 4 c 4n 4w 4x c 8 1 3 f 4l 4n 4o 4x 4y @18,8 1 7 j 4l 4p 4r 4y 4z 0 4 1 4 7 8 0 4 4 4l 4r 4s c @28,7 5 @28,6 c 3 f j w 1j 4n 4p 4u 4z 52 5b 5c c 4 f p w x @20,4 p 4l 4n 4o 52 53 @38,a j x 4p 4w 53 55 c @38,5 c @38,5 c @38,f @28,7 @38,9 1 @38,5 6 @38,6 a 1d 1j 25 29 4z 55 56 5c 5d 5h 0 4 1d 1y 29 2a 0 a 1 8 @8,4 @62,6 @i,5 8 1 @h,6 4p 8 @y,5 8 8 1d 1k @x,4 5d 5e @w,8 @g,5 2c 34 35 @1u,7 e 8 h 1y 2c 34 35 4l 4p 4u 4w 5d 5e 5h 5i @7k,i 3 @7k,11 3 @7k,i 1k 4l 4n 4p 4u 4x 4z @3e,4 1k @34,4 a 3 f @8,4 4n 4p @9m,4 @i,5 8 3 @h,6 4q 3 @y,5 3 c 3 8 j @z,5 4q 4s @a6,4 @10,6 8 @1p,4 4p 4s 4u 8 @1y,5 8 i 1 j x 1h 1j @5d,4 4o 4p 4u 4z 59 5d 5e 5i 5k @ds,d a 1 j x 18 1d 1h 1j @76,5 @eg,4 8 @eg,5 @cm,4 18 4l 4p 4r 59 5a @cm,c d @cm,e @eu,9 4 @eu,5 4 @eu,5 4 @eu,5 4 @bm,11 4 @eu,r d @eu,5 d @eu,9 @38,a @eu,6 d @i2,5 d @i2,5 d @i2,5 @18,4 @eu,d a x 1h 1k 4l 4y 55 59 5c @cu,4 @6s,c @6r,6 @9g,5 @l8,c e 3 @p,a 4n 4p 4q 7 @m0,5 7 @m0,5 7 @1g,b 9 @mo,5 9 @mo,5 9 c 3 8 18 @as,7 @8c,4 @as,l c 8 h 1d @i,5 @n6,h a 3 8 c f h @cl,5 @nu,d 8 c @3o,5 4w 4x 4",
    "@ek,5 4 @ek,b @d4,7 @ek,9 @y,7 @ek,d @1i,7 @ek,g g @om,5 @21,6 @oq,5 7 @oq,5 7 8 @ow,4 @2e,4 9 @p6,5 9 a 3 p @2l,6 52 53 @32,g 7 @6a,5 9 e 3 @pp,4 @22,5 4q 4w 53 55 7 @t2,5 7 @t2,5 7 @5w,b 9 @tq,5 9 @tq,5 9 @5w,9 @1w,7 @5w,r @2u,7 k @2u,4 1j 2a 2c 35 39 4l 4n 4q 4w 4y 55 5c 5e 5k 5l 5q @w2,i e @w2,11 e @w2,i 2c @oi,6 5l 5m 0 6 3 f @o8,6 3 4n 4p 4q a 8 3 8 j @no,7 8 @ne,4 a 3 j 2e 4p 4q 4u 4y 4z 5m 5n 0 4 j 4u 4y 4z b i 1 3 7 1d 29 2a 2c 2e 39 4q 4r 4u 4z 5h 5l 5n 5q 5t @z2,7 8 @z8,4 @vg,5 @g,7 @vt,5 @3k,4 @w2,5 e @w2,b 5 @wk,5 5 @w2,h 8 h 1y 4p 4u 4w 5h 5i 3 @v0,5 3 @v0,5 3 @v0,f @zc,s @v0,f e @si,6 4l @sg,5 5i 5k 5 @166,5 5 @166,5 5 @se,x @11s,c @8y,f @se,28 e 8 1d 29 2c 4l 4p 4s 4u 4z 5b 5h 5k 5l 5m @140,8 @14h,5 @y8,5 @7y,e @12y,j @cm,7 8 @cm,5 3 @cm,9 3 @cm,7 @zt,5 @78,5 @yy,d a @s6,7 @e2,4 @zm,5 a @zm,5 @ee,4 18 @ra,5 a @ee,6 @z2,s @3e,d 4 @g0,9 4 @g0,6 c 3 1d 29 2e 4p 4q @60,4 5m 5n b @194,5 b 8 f j 1y 4q 4u 4x @18i,4 f 4q 4x 4y 3 @go,5 3 @4k,b b @xe,5 b @xe,5 b 4 18 4u 59 5a @1g,4 1d 4q 4u 4x @12o,4 @1g,4 4 @i4,5 4 k 1 3 j @i2,4 4c 4o @ir,4 5b 5k 5n 5q 5t 5u 63 5 6 7 j 4o @1e8,a 6 1 4 8 4o 4r 4u 5 c @ja,4 39 4o @j8,4 5q 5t @1f0,7 @j6,9 @1fg,7 a 1 4 @1et,5 @1c,4 @iq,6 6 j 1y 4u 4y 5h 5i @2c,n @9k,b @gs,d 6 7 18 4o @g2,a @3m,8 6 j 1d 4u 4y 5a 5b @4g,n e j 2a 39 3f 4o @5j,5 5q 5t 5u 5x @oe,6 2 8 @51,4 @4y,4 2 @nh,5 2 @40,7 @8k,i 2 @14i,5 2 @14i,5 2 @8k,5 2 @34,7 @8c,7 @1vc,8 2 1 1 3 v @1vc,g @1vb,p @1vc,4 p 0 1 2 @1va,5 @15,b @1wf,6 7 @1ve,5 2q 0 0 2v 0 0 2l 0 0 30 0 0",
    "2g 0 0 35 1g @1uq,d a 3 f w x 1h 4n 4p 52 59 5c 1 @1ri,5 1 @1ri,f 5 @1ri,9 1 @16w,5 1 @16w,5 1 @1n6,5 @18,4 @1uq,6 1 @18,6 e 1 x 1h 25 4l 4o 4p 4y 55 56 59 5c 5d 5k @1u,7 @2s,b 2 @1ua,5 2 @1ua,9 2 @2s,f 2 @14g,5 2 @14g,5 2 @1io,5 @18,4 @1ua,6 @18,7 @1fg,d @161,4 @1oe,i @5v,4 @156,4 4q 52 59 5c 4 @1xg,5 4 @18q,9 6 @1xw,5 6 @18q,b 5 @1ac,5 5 @1bs,f 6 @18q,f @1my,d @1em,b 6 @16e,5 6 @16e,5 6 @1em,f 6 @1t6,b @2u,n g 1 3 x 1h 2c 35 4n 4o 4q @1lb,4 5e 5l 5t 3 @ae,6 4 2c 4l 5l 5m 5 @ts,6 4 2e 4n 5m 5n 3 @f6,9 2 1 @dw,5 @297,6 d e f i @2ab,c 9 @29a,4 1 0 0 1 5 0 0 3f 0 1 a 0 0 3a 0 1 f 0 1 k 0 1 p 25 @e2,62 @c4,7 @e2,5g @pe,b 3 @pe,5 @2bc,4 @2gw,6 @f0,7 @2gw,9 @1hk,s @26,8 x 1h 2c @222,5 @ge,8 7 8 @s1,4 @m2,4 @1us,7 6 3 p @li,6 @u,5 a @1ts,5 @1to,i @1fi,5 7 @1ou,7 @18,8 x 1h 2e 4n @24m,4 5m 5n 8 @2e,9 8 @og,5 8 4 p 4q 52 53 8 6 f x 4q 4x 53 55 8 @18q,5 8"
  ]⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block009
