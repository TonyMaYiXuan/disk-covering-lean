module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router

@[expose] public section
namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block020

def data : Exact.Certificate.CompactData.Payload := ⟨1053, "6 b 0 2 1 1 1 1 2 @1,4 u 1 2 3 4 5 6 7 8 9 a b c d e f h i j k l m n o q r s t u v w 0 0 @19,6 2 1 2 2 1 3 w 0 @1a,f g @1b,8 p q @1b,h 2 2 r @2k,b @18,5 @2i,6 @2h,5 b x8 0 0 0 4 0 0 4 s 0 3 3g 0 4 4 0 4 c 0 4 8 0 4 g 0 4 o 0 4 k 0 3 3c 2c b 0 t y 1h 25 34 4c 4m 4q 56 59 0 4 t 18 1h 1i 0 8 2 18 4m 4o 4q 4u 59 5a 0 4 2 4m 4o 4q a 8 p t 1i 4q 4u 52 5a 5c 0 4 0 4l 4m 4n 4 8 0 2 p 4l 4n 4o 52 53 @w,8 2 7 t 4m 4q 4r 53 54 0 4 7 4o 4r 4u 3 @1i,6 a 2 7 y 4m 4q 4r 4u 4z 54 55 1 e 7 y 1i 25 29 4o 4r 4u 4z 55 56 5c 5d 5h @2g,7 c 2 t 1h 1i 29 @2z,5 5h 5k @3g,9 @3n,4 @3a,4 @3w,5 @2k,4 18 4m 4q 4r @3w,4 @2k,b @42,9 a @42,f @w,8 @42,8 1 @42,c c 0 t 1h 1k 4m 4n 4u 54 59 5c 5d 5e 5 @6k,5 7 8 @6q,4 1k 2c 34 35 @g,7 c p t 18 @g,5 4q 52 59 5c 4 4 @q,4 4 8 p @h,6 53 6 @g,5 6 i 0 2 7 t 1i 29 2c 35 4n 4q 4r 53 5c 5e 5h 5k 5l 5t @6y,d @60,d 3 @9g,5 3 @60,p @4i,d @60,1m 2c @60,6 5l 5m @60,8 @5k,4 @5g,6 p @56,4 e 0 @4y,4 2d 4n 4u 53 5c 5h 5k 5m 5n 2 4 0 2c 2d 2e 2 6 0 2c 2e 3d 4c 4e 2 c @ax,4 2d 3d 4c 4e @ay,4 @7u,8 0 @81,4 2c 2d 2e @8a,7 a @g,6 @1c,4 @8s,8 18 @1f,6 5a 8 @26,5 8 @26,7 8 c p t 1i @25,4 @fo,5 4 @2y,5 4 @2y,7 4 8 p @q,5 @98,4 @3m,4 6 @3m,7 6 8 t @3j,5 53 54 9 @4a,5 9 @4a,7 9 g 2 7 1i 29 3d 4e 4q 4r 4u 54 5c 5h 5k 5n 5u 63 @cy,d 4 3d 4m 5u 5w 2 6 2 3d 3f 4q 5w 5x 2 4 2 3d 3f 3h 2 @nf,7 2 1 @nf,19 @ng,5 @nf,c c @oo,8 @nf,7 1 0 0 e 1 b 0 2 7 25 34 4c 4r @jr,4 @1m,9 @qe,4 s @1m,e @rk,9 @1n,8 j @1n,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block020

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block021

def data : Exact.Certificate.CompactData.Payload := ⟨250, "6 b 0 2 1 1 1 2 2 2 2 1 2 s 1 2 3 4 5 6 7 8 9 a b c e f g h i k l m n o q s t u v w 1 0 0 o 1 b 0 2 7 25 34 4c 4r 4z 55 56 5c 0 @1n,6 3 1 2 1 2 2 b 0 3 6 9 c f i l o r u 0 @q,6 2 0 @2e,4 @q,l @35,4 1 3 w 0 @34,c d @35,5 j @36,5 p @37,6 @1b,c 2 2 t @1a,i @4f,b @2j,9 @2,4 @2j,10"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block021

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block022

def data : Exact.Certificate.CompactData.Payload := ⟨3952, String.intercalate " " [
    "6 b 0 2 1 1 2 @2,4 2 2 l 1 2 3 4 5 6 8 b c e h i k l o q s t u v w i x8 0 0 0 4 14 0 4 1g 0 4 20 0 4 10 0 4 1s 0 4 1o 0 4 1w 0 4 2k 0 4 1c 0 4 2o 0 4 18 0 4 w 0 4 1k 0 4 24 0 4 2g 0 4 28 0 4 2c 7n b 0 j x 1h 25 34 4c 4m 4q 56 59 0 4 x 1c 1h 1j 0 4 j 18 1c 1d 0 8 2 18 4m 4o 4q 4u 59 5a 0 4 2 4m 4o 4q c c 0 c f j 1d 4l 4m 4q 4u 4w 5a 5b 0 6 0 c 4l 4m 4w 4x 0 4 0 4l 4m 4n 6 8 0 2 f 4l 4n 4o 4x 4y @18,7 8 2 7 j 4m 4q 4r 4y 4z 0 4 7 4o 4r 4u 4 @1u,6 a f j w 1j 4q 4u 4z 52 5b 5c 0 4 f p w x 0 8 0 @7,4 4l 4m 4n 5 @g,5 7 8 0 2 p 4l 4n 4o 52 53 @38,7 a 0 c f x 4l 4m 4q 4w 53 55 d @36,7 6 @36,f @2k,7 @36,9 1 e 7 1d 1j 25 29 4o 4r 4u 4z 55 56 5c 5d 5h 0 4 1d 1y 29 2a 0 8 2 @7,4 @5k,4 @g,5 @5q,6 1y @5q,5 5h 5i @5q,1h c 0 f j 1k 4m 4n 4q 4u 4x 4z 5d 5e 0 4 1k 2c 34 35 0 8 f @7,4 4q 4x 4y 3 @g,5 3 i 0 2 x 1h 1j 2a 2c 34 35 4n 4o 4q 4y 59 5d 5e 5i 5k @9w,d a 2 j x 18 1d 1h 1j @48,5 @ak,4 c @ak,5 @8w,4 18 4m 4q 4r @ak,4 @36,d @aq,b @7k,15 @aq,n @aa,9 @aq,n @c4,8 @aq,15 c 0 x 1h 1k 4m 4n 4y 55 59 5c 5d 5e e @ga,5 e @ga,5 e a @6d,6 @82,4 g @gy,5 g @gy,5 g e c f j 18 1d @8p,4 4n 4q 4w 59 5b @90,8 c @i,5 @dm,4 @9g,4 6 @9g,g c f w @23,5 4q 4y @5i,b @ge,4 @2o,4 @g8,8 p @1g,5 52 53 e @bc,5 g c c f @v,5 4n @ga,5 @bw,5 d @2w,w i c f 1j 2a 2c 35 39 4l 4n 4q 4w 4y 55 5c 5e 5k 5l 5q @fc,1l 2c @fc,6 5l 5m 0 4 f @f2,4 6 0 2c 2d 4n 5m 5n 0 4 0 2c 2d 2e 0 6 0 2c 2e 3d 4c 4e 0 8 j 2d 3d 4c 4e 4u 4y 4z 8 @o,5 f @o,7 a i 2 7 1d 29 2a 39 3d 4c 4e 4q 4r 4u 4z 5h 5l 5n 5q 5t @k6,8 7 @kd,4 @o2,5 @km,4 4 @km,t",
    "@fm,1h e 2 j @jm,4 @sq,4 4z 59 5i 5k 4 @te,5 4 @te,5 4 @ji,x @ho,d @ji,38 g @u8,4 1j 2a 2c @ua,4 5c 5i 5k @ao,4 c @gq,5 @au,5 8 @po,4 4y 59 5i 5k h @zc,5 h @zc,5 h a @ie,5 @ia,5 d @1a,d f w 1j @hg,c 4 p 4q 52 53 h g 0 j x 1d 1j 29 2c 2d 4n 4u 53 5c 5h 5k 5m 5n 8 @vk,5 8 8 0 @vk,4 @cm,4 @w0,5 f a @g,6 @cw,5 @wi,5 @2v,4 1y @ds,4 4q 4u 4x 5h 5i @ei,g f @q,5 @ug,4 @f6,4 @fk,4 @f6,4 3 @f6,o e @bp,5 @fy,5 @bq,4 8 @154,5 8 @154,5 8 a 0 @v8,6 @3w,5 @vw,4 f @vw,5 f c @o,8 @44,6 @vy,4 a @vy,5 a 8 18 @i0,5 59 5a @i0,f @16o,4 @4y,7 5a 5b 6 @jg,5 6 @jg,7 6 @4y,1d @170,4 @73,6 @we,h 2c 2d 2e @wu,7 a @g,6 @7o,4 @re,9 @7u,5 52 53 @mc,g @dk,4 39 3d 4e 4m 4q 4x 53 5c 5k 5n 5q 5t 5u 63 6 6 2 f 4m @kg,y @nw,5 4m @nu,5 5q 5t 1 @17y,5 1 @ns,w 8 f j 1y @c8,5 @2s,13 @n8,20 8 f j 1d @am,6 @64,z 0 g f j 2a 39 3d 4m @1b6,4 5b 5k 5q 5t 5u 5w @vy,7 4 j 4u 4y 4z b 8 @us,4 @6s,4 b @u4,5 b @5w,a @12,c a @sf,5 @sc,5 b @sc,5 b @sc,5 b 4 18 4u 59 5a @1g,4 @40,7 @2i,c g 2 @3c,4 3f 4q 4u 4y @3c,5 5w 5x 0 4 2 3d 3f 3h 0 8 2 j 3d 3f 3h 4u 4y 4z 2 @g,5 9 c 2 @yf,5 3f 3h @ai,4 2 @xe,5 2 @1ig,6 @u,4 @nc,5 9 a 2 j 1y @1h,5 5h 5i 3 @1y,5 3 @1y,g @wy,7 @2i,4 @wy,4 2 @wa,5 2 @wa,5 2 @1gg,8 @28,5 @ro,4 9 @ro,5 9 8 2 18 @3u,4 59 5a @3u,7 a 2 j 1d @4b,5 5a 5b @2u,n @1vl,9 3 1 2 v 0 @1vm,6 7 8 9 a b c d e f g h i j k m n o p @1vv,6 0 0 @1wv,8 2 1 1 3 @1a,h @19,4 l @1a,m 2 2 o @1y5,9 @16,5 k l n @1y8,7 8 0 4 3g @1yb,5 38 0 4 3c 0 4 30 0 4 34 0 4 2w 0 4 2s 1u @1xe,c 1 8 f w x 1h 4q 52 59 5c 1 @1ei,5 1 @1uq,9 4 @1ei,5 5 @1uq,9",
    "1 @10i,5 3 @1uq,b 7 @1uq,n 2 @n4,5 2 e 2 x 1h 25 4m 4o 4q 4y 55 56 59 5c 5d 5k @1s,6 0 @34,9 @2o,9 @34,n 3 @34,1c @1n4,d @1uo,7 c @66,4 @1if,5 @36,b @t4,4 @1jx,4 @6a,8 @1ks,8 @1m8,8 @1ks,c 7 @1n8,5 7 @1no,p 2 @1m8,5 2 g @1x4,4 2c @1x1,5 55 59 5c 5e 5l 5t @26c,6 @6m,1f 1h 2c 4m 4n 53 59 5c 5l 5m @8a,h @18g,5 @y,5 2d @y,4 @1la,h @6k,5 @z1,6 @9q,f 2c 2d 2e @a6,7 @10g,b @72,9 @10g,7 @18a,g 1h 4e 53 59 5c 5n 5w 63 0 6 2 3d 3f 4q @pg,9 @iy,9 2 0 3 u @iy,i @ix,n 2 1 2 n @2h2,a f @13,6 @2h4,6 a 0 5 4 @2h7,4 5 8 0 5 0 0 5 s 0 5 w 0 5 c 0 5 g 0 5 k 0 5 o 26 @j2,12 @2e8,9 @j2,d 0 @2ds,b @2gy,e @16,4 @2b8,c 0 @2b8,a e 7 @2jl,4 4o 4r 4z @jc,c 2 @mg,9 2 @cq,5 2 @26g,9 @g,9 @2h6,7 @la,7 @2h6,b 2 @29m,7 2 @29m,5 @16,4 @jc,q @24k,6 7 @jc,d 6 @e8,5 6 @244,9 7 @d8,5 @244,a @1g,8 @244,c @20,7 @270,f 7 @2gg,9 @2w,7 @jc,h @om,7 @t2,9 3 @fs,5 3 @1tk,9 @g,9 @py,p 3 @2d2,7 3 @2d2,5 @16,4 @2d2,6 @r4,7 @2d2,4 2c @2d2,6 5l 5m 8 @vy,9 8 @cw,5 8 @1t0,5 8 8 c f x @29m,5 8 @1vi,5 8 @26c,5 8 @1m,5 2d @2eo,5 5m 5n 4 @1qo,5 9 @1qo,7 5 @l8,j 4 @1lo,9 9 @c2,5 9 @1lo,h @l8,a @26,f a f x @1p9,6 53 55 @2w,f @1uw,9 @3k,f"
  ]⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block022

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block023

def data : Exact.Certificate.CompactData.Payload := ⟨859, "6 b 0 2 1 1 2 1 3 1 2 1 2 w 0 1 2 3 4 5 6 7 8 9 a b c d e g h i j k l m n o p q r s t u v w 0 0 @1b,6 2 0 2 2 2 2 s @1a,9 b d e f g h i @18,5 @17,7 2 0 5 10 0 5 14 d b 0 y 1i 29 3d 4e 4q 4u 5h 5n 5t 0 8 t 1h 1i 29 4u 59 5h 5k 1 4 t 18 1h 1i 1 4 18 4u 59 5a 1 8 p t 1i 4q 4u 52 5a 5c 1 4 p 4q 52 53 1 4 t 4u 53 54 1 g 2 7 @1l,5 4r 4u 54 5c 5h 5k 5n 5u 63 0 4 7 4o 4r 4u 0 4 2 4m 4o 4q 0 4 3d 4m 5u 5w 0 6 2 3d 3f 4q 5w 5x 0 4 2 3d 3f 3h @4c,8 @4g,4 2 r @4c,a c @4d,6 j k l o q @5i,e 1 2 1 1 3 v @6t,a @17,b @6t,5 @1a,h 2 2 q @2g,e h @6r,6 @7x,5 6 x8 0 0 0 5 1c 0 5 1o 0 5 1k 0 5 18 0 5 1g 1g b 0 2 1y 24 2b 34 4c 4o 4u 5d 5h @56,6 2 a 2 7 1y 4m 4q 4r 4u 4z 5h 5i @5u,6 4 8 7 24 4o 4r 4u 55 5i 5j 1 @g,6 c 7 24 34 39 @i,4 5d 5j 5l 5q 0 4 24 2w 39 3a 0 8 7 @7,4 @1a,4 @g,5 4 8 7 2w @1g,4 5q 5r @1g,9 1y 24 @v,4 4z 55 5h 5r 5t @2g,7 @34,h @2o,7 @34,h 2 1y 24 2d 4o 4q 4z 55 5h 5j 5l 5n 2 4 0 2c 2d 2e 2 6 0 2c 2e 3d 4c 4e 2 i 2 @2h,4 3d 4e 4i @4y,4 55 5h 5n 5t 5u 60 @4m,7 4 3f 4o 5u 5x 3 @ai,5 5 g 2 7 24 39 3a 3d 3h 4i @43,4 5u 5x 60 63 1 @52,5 1 @52,19 @2g,8 @52,17 3d @52,6 5u 5w 2 c 2 1y 39 3d 3f 4q 4z 5h 5q 5t 5w 5x 3 @8k,5 3 8 2 @8r,4 @4g,4 @90,5 5 8 2 2w 3d 3f 3h 55 5q 5r @52,7 @6w,4 @v,4 @8k,5 2 @g4,5 2 8 2 1y @i,4 5h 5i @62,7 8 2 24 @1g,4 5i 5j @6i,7 @fu,9 2 1 @lc,c @h0,7 @em,b 0 0"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block023

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block024

def data : Exact.Certificate.CompactData.Payload := ⟨633, "6 b 0 2 1 1 2 2 2 0 2 2 2 s 1 2 3 4 5 6 7 8 9 b c e f g h i j k l n o q r s t u v w 0 0 @17,8 @1c,4 @17,k m n o q @17,5 1 0 0 t 1 b 0 2 7 25 34 4c 4r 4z 55 56 5c @1n,a 2 1 2 m @2u,6 8 9 c e f h i k @1h,8 6 0 5 1w x8 0 0 0 5 28 0 5 24 0 5 1s 0 5 20 16 @1w,d 4 25 2x 34 3b 0 4 2x 3x 4c 4j 0 a 7 25 34 3b 3x 4c 4j 4o 4r 4u 4 @o,5 4 @o,5 4 e 7 2w 33 @n,6 55 56 5c 5l 5q 1 4 7 @y,5 2 4m 4o 4q 2 4 2d 4m 5l 5n 2 4 0 2c 2d 2e 2 6 0 2c 2e 3d 4c 4e 2 e 2 7 2w 3d 4c 4e 4q 4r 4u 55 5l 5n 5q 5r 0 @1c,6 8 7 33 4o 4r 4u 5c 5r 5s @g,7 c 7 33 4c 4i @i,4 5l 5s 5u 60 0 4 33 43 4i 4j 0 8 7 @7,4 @3k,5 @g,4 4 8 33 3f @g,4 5u 5x 3 4 2 3d 3f 3h 5 8 2 33 3d 3f 3h 43 4i 4j @g,7 c 2 7 3d 3h 43 4r 4u 5c 5u 5x 60 61 @2w,7 4 3f @1c,a g 2 7 2w 33 3d 3h 4j 4r 4u 55 5c 5q 5u 5x 61 63 @10,8 @58,5 a 2 7 2w 4m @4m,4 @4k,q 2 2w 33 3d 4o 4q 55 5c 5q 5s 5u 5w 2 6 2 3d 3f 4q 5w 5x 2 @3w,5 2 8 2 2w 3d 3f 3h 55 5q 5r @4c,d 5c 5r 5s @4s,7 @ec,8 @ed,4 b 0 3 6 9 c f i l o r u @dv,a @f8,4 t @f2,b d @cb,4 @dv,6 p @dw,6 @f3,7 3 1 @df,4 2 v 0 @gb,8 a @19,5 @f5,a @gd,8"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block024
