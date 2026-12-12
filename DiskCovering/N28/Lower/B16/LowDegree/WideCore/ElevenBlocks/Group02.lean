module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router

@[expose] public section
namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block010

def data : Exact.Certificate.CompactData.Payload := ⟨1255, String.intercalate " " [
    "6 b 0 1 2 @2,4 2 2 2 1 b 0 3 6 9 c f i l o r u 0 0 @q,6 2 0 @r,4 @q,l 1 @1i,4 @q,m 2 1 1 3 v 0 1 2 3 4 5 6 7 8 9 b c d e f g h i j k l m n o p q s t u v w @1a,c 2 2 p 0 1 2 @18,a h @15,5 @14,6 9 x8 0 0 0 1 14 0 1 19 0 1 1o 0 1 z 0 1 1e 0 1 1j 0 1 1t 0 1 u 38 b 3 8 h 25 34 4c 4l 4w 55 56 5c 8 c h 1y 24 25 2b 4s @c,4 5d 5h 0 6 1 8 4l 4o 4s 4u 0 4 1 4l 4o 4p 4 4 1k 4l 5d 5e 0 4 1k 2c 34 35 0 8 3 @7,4 4n 4p 4q 4 @g,5 4 g 3 8 h 1y 2c 34 35 4l 4n 4q 4u 4w 5d 5e 5h 5i 0 8 1 7 8 h 4l 4r 4w 4z 0 4 1 4 7 8 0 4 4 4l 4r 4s 2 @2a,7 2 @2a,5 2 8 8 1k 4l 4p 4s 4u @2e,a 8 @2l,4 4p @w,4 @2u,4 2 g 8 h 24 @2d,4 4p 4u 4w 4z 55 5d 5e 5i 5j 8 @2e,9 1 @2e,5 1 @2e,5 1 @4o,7 1 @4o,5 1 a 8 h 1k @1f,5 @4u,a h @51,4 4s @1i,4 @5a,4 1 @2w,9 @g,7 g 8 h 2b @2w,8 5c 5d 5e 5j 5k 8 @6k,5 8 @6k,5 8 c 24 2b 2c 35 39 4l 55 5c 5e 5k 5l 5q 0 4 24 2w 39 3a 0 c @66,4 @a,4 @6a,b 8 @6g,4 @u,5 @g,7 @17,5 4l 4r 4s 5 @1g,5 6 a 1 @u,5 @9e,4 @i,7 8 1 @h,6 4p @y,7 c 8 24 2c @2c,4 4p 4s 4u 5l 5m @2y,7 8 @2b,5 4p @1g,9 e 8 h 2c 2w @7m,6 5l 5m 5q 5r @7m,a 3 @a0,5 3 @a0,5 3 @ca,7 3 @ca,5 3 a 8 h 2c @91,5 @2e,4 h 4s @18,4 8 4p 4s 4u 3 g 1 7 1y 24 2c 3a 4p 4r 4u 4z 55 5h 5l 5m 5r 5t @bw,c 4 @e6,7 4 @e6,6 8 8 h 1y 4p 4u 4w 5h 5i @as,a 2 @d6,5 2 @d6,k a 8 h 24 @c6,5 @c4,13 e 8 1y 24 2c @ek,4 4z 55 5h 5j @70,4 @4g,4 4 4 3 @gy,4 a @gs,4 @go,4 5h 5i @5a,6 2 @5a,5 @2s,d @5y,5 1 @5y,5 1 c 3 1y 24 2e 4p 4q @22,4 5m 5n 4 k @ii,4 24 2c 2e 3a 4c 4i 4l 4q 4u 4w 55 5h 5n 5t 5u 60 @g8,a 7 @im,5 7 @im,5 7 @kw,7 7 @kw,5 7 6 1 3f 4l 4p 5u 5x 7 e 7",
    "24 39 3a 3f 4i 4r 4u 55 5q 5u 5x 60 63 5 @hm,5 5 @dq,9 6 @e6,5 6 a 1 4 @e5,5 4o 4r @da,9 7 2w 4o @1h,4 5r @be,7 6 1 4 8 4o 4r 4u 3 c 7 1y 24 @13,4 4z 55 5h 5r 5t 4 @c6,5 4 @s,7 4 8 7 1y @q,4 5h 5i @9o,7 @1g,7 2 8 7 24 @24,4 5i 5j @l4,7 @24,7 1 a 24 39 3f 4o 55 5j 5q 5t 5u 5x @h2,7 4 2w @36,4 8 1y 24 3a @2o,7 1y @26,5 24 @1o,4 @v0,9 2 1 2 t 0 1 2 @uz,e @uy,c 1 0 0 4 1 @t6,c 0"
  ]⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block010

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block011

def data : Exact.Certificate.CompactData.Payload := ⟨921, "6 b 0 1 2 1 2 @3,4 2 1 b 0 3 6 9 c f i l o r u 0 0 @q,7 2 0 2 2 2 @q,m 1 1 2 2 t 0 1 2 4 5 6 7 8 9 b c e f g h i j k l m n o p q s t u v w 1 0 1 23 4 b 3 8 h 25 34 4c 4l 4w 55 56 5c 0 8 1 7 8 h 4l 4r 4w 4z 0 4 1 4 7 8 0 4 4 4l 4r 4s @2a,a 2 1 2 o 0 1 2 @29,5 @28,6 k @25,9 a 0 1 3c 0 1 37 0 1 32 x8 0 0 0 1 2d 0 1 2s 0 1 28 0 1 2i 0 1 2n 0 1 2x 25 @2w,d 4 25 2x 34 3b 1 4 2x 3x 4c 4j 2 e @38,4 25 34 3b 3x 4c 4j @3e,b 8 @3k,4 @12,6 @3u,4 1 @g,5 @1c,5 @4a,5 2 a 4 @1f,8 4s @26,d c 1 8 @24,7 4o 4s 4u @2w,d a 1 @p,8 4p @3k,d g 8 h 2w 33 3x 4c 4j 4p 4u 4w 4z 55 56 5c 5l 5q 3 @7a,9 3 @7a,5 3 @7a,5 6 6 1 8 @2c,4 6 4 1 4l 4o 4p 6 8 8 2c 4l 4p 4s 4u 5l 5m 3 4 8 4p 4s 4u 6 e 8 h 2c 2w 4l @1w,5 5l 5m 5q 5r 4 @96,9 4 @96,5 4 @96,5 4 @1w,7 4 @1w,5 4 a 8 h 2c @1f,5 @1y,4 h 4s @18,4 @24,4 4 @24,4 33 @24,5 5c 5l 5m 5r 5s 5 @ba,9 5 @ba,5 5 @ba,5 5 @40,7 5 @40,5 5 @24,b 5 @24,5 5 @48,5 5 g @24,4 4c 4i @26,6 5m 5s 5u 60 7 4 33 43 4i 4j 8 c @dm,4 @a,4 @dq,4 7 @dq,5 7 @ac,5 @u,5 @e6,5 8 8 @17,5 4l 4r 4s @1g,7 a 1 @u,5 @9m,4 @1y,7 8 1 @h,6 4p @y,9 33 3f @2c,4 4p 5u 5x @2w,7 e 1 8 h 3f 43 4l @5o,4 5u 5x 60 61 9 @gy,9 9 @dk,5 9 @gy,5 9 @9o,7 9 @9o,5 9 6 1 3f @1u,4 9 e 7 2w 33 3f 4j 4r 4u 55 5c 5q 5u 5x 61 63 6 @ei,5 6 6 1 4 8 4o 4r 4u 6 8 7 2w 4o 4r 4u 55 5q 5r @9u,7 @o,7 4 8 7 33 4o 4r 4u 5c 5r 5s @8e,7 @1c,7 5 a 2w 33 3f 4o 55 5c 5q 5s 5u 5x 6 4 2w @1k,5 33 @12,4 @ke,a @o4,o @o5,4 @ou,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block011

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block012

def data : Exact.Certificate.CompactData.Payload := ⟨209, "6 b 0 1 2 1 2 2 2 2 1 1 2 t 0 1 2 4 5 6 7 8 9 b c d e f h i j k l m n o p q s t u v w 1 0 1 3h 4 b 3 8 h 25 34 4c 4l 4w 55 56 5c 0 4 25 56 5d 5k 0 4 1k 4l 5d 5e 0 4 1k 2c 34 35 0 @26,a 2 1 b 0 3 6 9 c f i l o r u 0 @q,a 2 0 2 @q,i 2 0 @1f,4 2 @q,n @4h,4 @q,n 2 1 @26,f"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block012

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block013

def data : Exact.Certificate.CompactData.Payload := ⟨236, "6 b 0 1 2 2 1 1 2 1 2 2 2 v 0 1 2 3 4 5 6 7 8 9 a b c d e f g h i j k l n o p q s t u v w 0 0 @1a,8 @1b,4 b 0 3 6 9 c f i l o r u @q,b 2 1 2 t @20,4 @1z,b h i k l m @1y,k 2 2 1 @1y,k @20,6 @3y,5 @3x,h @20,i @1c,5 3 w @58,m @3b,c"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block013

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block014

def data : Exact.Certificate.CompactData.Payload := ⟨3293, String.intercalate " " [
    "6 b 0 1 2 2 1 @2,5 2 n 0 1 2 5 6 7 8 9 b e f h k l m n o q s t u v w g x8 0 0 0 2 7 0 2 s 0 2 g 0 2 o 0 2 w 0 2 2 0 2 c 0 2 18 0 2 k 0 2 1c 0 2 1k 0 2 1o 0 2 10 0 2 14 0 2 1g 90 b 3 t y 1h 25 34 4c 4l 4p 56 59 0 4 t 18 1h 1i 0 6 8 18 4p 4s 59 5a 0 6 1 8 4l 4o 4s 4u 0 4 1 4l 4o 4p 9 a 3 p t 1i 4n 4p 4u 52 5a 5c d 8 1 3 p 4l 4n 4o 52 53 @s,7 8 1 7 t 4l 4p 4r 53 54 0 4 1 4 7 8 0 4 4 4l 4r 4s 4 @1s,7 6 @10,7 8 h y 4p 4u 4w 54 55 d 8 1 7 8 h 4l 4r 4w 4z 1 @1a,5 7 @1a,5 d a y 1i 25 29 4z 55 56 5c 5d 5h 0 4 1i 23 29 2b 0 4 y 1y 23 24 0 c 1 8 y 1i 1y 24 29 2b @3w,6 @q,b a 1 @p,8 4p 9 @1e,5 9 @1e,5 9 a y 1i 1k @1d,5 5d 5e @1c,e @o,7 2c 34 35 @2q,d e 3 @p,a 4n 4p 4q 8 @3i,5 8 @3i,5 8 @1g,b a @46,5 a @46,5 a g 3 8 h 1y 2c 34 35 4l 4n 4q 4u 4w 5d 5e 5h 5i 0 @5y,9 @78,c e @78,g 1k 4l 4p 4s 4u @48,4 1k @3q,4 8 8 @7,4 4p 4s 4u 9 @g,5 9 i 3 p t y 24 @2f,5 4p 4u 4z 52 5d 5e 5i 5j 2 @a4,1p 2 @a4,l 2 @be,e e @3a,4 1k @37,6 55 @4c,9 a 3 p @4k,4 4n 4p @di,4 @4u,6 3 @h,6 4q 2 @5a,5 2 c 3 8 t @z,5 4q 4s @e2,4 @10,6 @5u,f @1g,9 4 @6q,5 4 e 3 8 h y @1h,6 @ek,4 @7c,8 h @20,4 4s 4w 4z @2i,7 @7s,h 1 t y 1h @c8,4 4o 4p 4u 4z 55 59 5d 5e 5j 5k @j0,7 8 1 @j7,4 @ea,5 @jg,4 @i2,4 18 4l 4p 4r 59 5a @au,r @ju,b e @ju,9 @iu,8 @ju,8 @ik,c @ju,o e e 8 h t y 1h 1k 4l 4p 4w 55 59 5c @ha,4 @44,6 @na,4 @60,5 @nk,6 c 3 @h,8 @gu,5 @o4,4 8 @10,9 a @ok,5 a c 3 8 18 @y,5 4q @oq,4 @98,v 8 @a4,5 a c p t @2v,5 4q @pg,4 @k,7 @c6,b @1i,o @c6,c @ba,7 @c6,1b @3k,8 24 2b 2c 35 39 4l 55 5c 5e 5k 5l 5q 0 4 24 2w 39 3a 0 c @rg,4",
    "@a,4 @lm,b 8 @t0,4 @u,5 @g,7 @17,5 4l 4r 4s f @1g,5 f a 1 @u,5 @to,6 @1y,4 6 8 1 @h,6 4p 9 @2e,5 9 c 8 24 2c @2c,4 4p 4s 4u 5l 5m @2y,7 8 @2b,5 @n0,5 @10,5 g @n0,4 2c 2w @my,6 5l 5m 5q 5r f @x2,1p f @x2,l f @my,j 2c @my,7 5l 5m 0 6 3 p @mo,6 3 4n 4p 4q b 8 3 8 t @m4,7 8 @ro,5 @m,4 4 a @le,4 @la,8 h 4s 4w 4z b @u,6 c 3 t y 2e 4p 4q 4u 4z 53 55 5m 5n 0 4 t 4u 53 54 4 i 1 3 7 1i 29 2b 2c 2e 3a 4q 4r 4u 54 5h 5l 5n 5r 5t @9g,c @10m,6 @9w,a @10w,5 @l4,6 a 4 @111,7 @9y,4 @11q,4 f @11q,5 f @11q,d 6 @12g,5 6 @12g,5 6 @11q,o 8 8 h 1y 4p 4u 4w 5h 5i @7m,11 c @xu,5 @xq,5 @xo,c @ny,1g @xo,12 @t6,5 4l @t4,6 5j 5k 6 @1c2,5 6 @t2,p @cs,r @1cw,b @fu,a @54,17 e 8 1i 29 2c @15q,4 54 5c 5h 5k @iu,4 @1a2,c @1c3,7 @162,5 @9o,b a 3 @1cr,6 @fi,4 @1aq,5 b @1aq,5 b @f8,4 1y @196,4 5h 5i @f8,f @9q,c @ha,7 @go,6 2 @ha,9 4 @ha,n 2 @ha,5 2 @i4,6 a @11t,4 @8k,6 @116,8 @x2,5 @3u,5 @wy,4 @ji,4 18 @we,5 @io,7 @k4,7 p t 1i @vk,5 b @3i,d @ks,a @3i,e 1i 29 2e 4n @7k,4 5m 5n c @1g6,5 c @1g6,5 c a p t y 1y 24 4q 4u 52 5h 5j 0 4 p 4q 52 53 2 @kw,6 8 t 1h 2b 4u 54 59 5j 5k c @11m,5 c 4 18 4u 59 5a c @38,9 c @18,5 c @m4,6 k 1 3 t @m2,4 4c 4i 4o 4q 4u 53 54 5c 5k 5n 5t 5u 60 @1ow,1g 5 @1ow,l 5 @f2,f 1 y 3f 4l 4p 4z 54 55 5u 5x 0 4 y 4z 54 55 5 e 7 24 39 3a 3f 4i 4r 4u 55 5q 5u 5x 60 63 @180,7 @z0,9 @ty,7 a 1 4 @zf,5 4o 4r @yk,9 t y 2w 4u 4z 53 5q 5r 6 6 7 t 4o @19m,a 6 1 4 8 @12,4 8 7 y 4o 4r 4u 4z 54 55 @o,f e 7 y 1i 29 2b @21,4 4z 55 5h 5r 5t @34,c @so,4 @3k,c @so,4 @iy,7 c 1 4 @1tr,7 @3m,5 @s0,b 8 7 1y @2w,4 5h",
    "5i @3k,g t y 24 4u 4z 53 5i 5j @4g,1b a 24 39 3f 4o 55 5j 5q 5t 5u 5x 3 @170,5 3 @6i,9 @y6,7 @8o,5 3 a @5j,5 @5g,5 3 @wq,5 3 @wq,5 3 4 1y 4z 5h 5i @1g,4 @3i,6 @eq,7 @a4,5 2 @263,9 2 1 2 r 0 1 2 3 @264,8 g h i @266,5 p @267,6 5 0 2 1s 0 2 1w 0 2 28 0 2 20 0 2 24 v b p t y @259,4 4n 52 56 5c 0 e @1f4,4 25 29 4l 4q 4u 52 56 5c 5e 5h 1 @1fq,5 3 g p t 1i 29 @1xm,4 4q 4u 52 5c 5d 5e 5h 5k 0 a p 1h 1k 4l 4q 52 @1jm,4 1 @1j6,5 1 @1jm,9 3 @1j2,5 @1ik,7 4u @uo,4 @1w,5 @1hm,d @1y4,8 @1tr,5 4q 52 53 @2w,7 @1t8,6 4u @1ne,4 @1g,8 2c @39,5 54 5e 5l 5t @4c,5 29 2c @3o,5 @u6,4 @lm,4 1i 29 4u 59 5h 5k 4 @1ls,5 4 @lm,5 4 @ou,9 @mu,6 4 @17q,6 @o6,b 2 @1k,9 2 @zu,5 2 @n6,5 2 @1k,f @oe,6 @9i,b 2 1 b 0 3 6 9 c f i l o r u 0 0 @2gb,7 2 0 2 2 2 @q,m 1 1 2 2 u @ay,9 a b c @b0,5 j @b1,c @19,b @c7,d @19,8 k @16,b"
  ]⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block014
