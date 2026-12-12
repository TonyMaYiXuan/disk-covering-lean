module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router

@[expose] public section
namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block015

def data : Exact.Certificate.CompactData.Payload := ⟨157, "6 b 0 1 2 2 @3,7 b 0 3 6 9 c f i l o r u 0 0 @q,8 2 0 2 2 @q,n 1 1 @q,o 2 0 @1g,k @23,4 1 @26,l @2t,4 2 @26,g"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block015

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block016

def data : Exact.Certificate.CompactData.Payload := ⟨436, "6 b 0 1 2 2 2 1 1 2 1 2 2 w 0 1 2 3 4 5 6 7 8 9 a b c d e f g h i j k l m n o p q s t u v w 0 0 @1b,9 2 1 2 b 0 3 6 9 c f i l o r u @q,9 @s,5 u @21,4 5 6 @1z,x @2,5 p @3a,4 @18,6 e h i @33,c 4 0 2 2c 0 2 2o 0 2 2g 0 2 2k q b 1d 1j 1k 29 34 4c 4n 4q 4u 5e 5h 0 4 1d 1y 29 2a 0 8 1d 1k 1y 29 2a 2c 34 35 2 @g,5 2 8 1k 1y 2c 34 35 4z 5h 5i 0 4 1k @m,4 c 18 1d 1k @v,4 4u 4z 59 5i 5k @k,7 8 18 @r,4 4u 59 5a @g,8 1d @17,4 4z 5a 5b @w,8 2a 35 39 5b 5e 5k 5m 5q 3 4 2e 4n 5m 5n 1 c 1d 29 2a 2e 39 4n 4z 5h 5m 5n 5q 5t 3 @3c,5 3 4 1y 4z 5h 5i 3 8 18 1d 2a @2i,5 3 4 18 4u 59 5a 3 4 1d 4z 5a 5b 3 a 1d 29 2e 4n 4z 5b 5h 5k 5m 5n 1 @4m,5 1 @1a,5 1 @1a,9 1 @1a,5 1 @1a,5 1 @8m,8 2 0 2 @9c,n @bg,4 @a2,e"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block016

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block017

def data : Exact.Certificate.CompactData.Payload := ⟨195, "6 b 0 1 2 2 2 @4,4 0 2 b 0 3 6 9 c f i l o r u 0 0 @q,6 2 0 @u,4 @q,l 1 1 2 1 2 u 0 1 2 3 5 6 7 8 9 b c d e f g h i j k l m n o p q s t u v w @19,a @1b,4 @19,16 @3y,o 2 0 @3y,h"⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block017

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block018

def data : Exact.Certificate.CompactData.Payload := ⟨1889, String.intercalate " " [
    "6 b 0 1 2 @1,4 1 1 1 2 b 0 3 6 9 c f i l o r u 0 0 @q,9 2 0 @q,i 3 1 2 @2,6 v 0 1 2 4 5 6 7 8 9 a b c d e f g h i j k l m n o p q s t u v w 1 0 0 9 1 b 3 8 h 25 34 4c 4l 4w 55 56 5c 0 b 0 2 0 2 1 @3a,6 @36,g @q,4 2 @41,5 q 1 2 3 4 5 @2f,5 @2d,5 @2c,5 @2b,6 b x8 0 0 0 3 8 0 2 3g 0 3 0 0 3 4 0 2 34 0 2 38 0 2 3c 0 2 2s 0 2 2w 0 2 30 52 b 0 t y 1h 25 34 4c 4m 4q 56 59 0 4 t 18 1h 1i 0 a 0 6 9 18 4l 4m 4q 4s 59 5a 0 6 0 6 4l 4m 4s 4t 0 4 0 4l 4m 4n @22,4 9 4l 4n 4o 4t 4u 0 4 2 4m 4o 4q 3 a 9 i w y 1i 4q 4u 52 5a 5c 0 4 i s w y 0 4 9 p s t 0 a 0 9 i p t w y 4l 4m 4n 8 @o,5 9 @o,5 a 8 0 2 p 4l 4n 4o 52 53 @1s,6 5 8 2 7 t 4m 4q 4r 53 54 0 4 2 5 7 9 0 4 0 4 5 6 0 4 4 4l 4r 4s 2 @3e,7 2 @3e,5 2 @3e,9 2 @3e,5 2 c 0 6 9 h y 4l 4m 4q 4u 4w 54 55 1 4 6 c h i 1 6 0 c 4l 4m 4w 4x 1 @4s,5 1 a 0 2 7 9 i 4l 4n 4r 4x 4z 1 @2m,5 1 @2m,5 1 @2m,5 1 @60,7 @18,7 e 6 y 1i 25 29 4n 4s 4t 4z 55 56 5c 5d 5h @6u,e 4 @6u,f 4 a 0 9 1k 4m 4n 4q 4t 4u 5d 5e 0 4 1k 2c 34 35 0 i 0 2 9 t 1h 1i 29 2c 34 35 4n 4o 4t 59 5d 5e 5h 5k @98,7 8 2 @9f,4 4m 4o 4q 6 @9o,5 7 8 2 7 18 4m 4q 4r 59 5a @6q,i 3 @a4,7 3 @a4,f 3 @a4,h @9g,d @a4,x 5 @a4,f 2 @a4,5 2 @a4,5 2 @a4,12 t 1h 1k 4m 4n 4u 54 59 5c 5d 5e @5k,8 @fe,4 @70,4 @60,7 c 6 9 18 @7f,4 4n @fq,5 @7q,6 8 6 @i,5 @5u,4 @86,4 3 c @fh,4 @8g,4 4t @5g,h @fj,6 @98,4 @fk,e p @9r,4 4q @5g,4 @30,4 5 c 6 9 t @2u,7 @5k,4 @2u,4 2 @2u,9 @g,7 i @e0,4 1i 29 2c 35 4n 4r 4t 54 5c 5e 5h 5k 5l 5t @gu,i 4 @k8,7 4 @de,f 4 @de,6 c 2 @cu,4 4m 4o 4q 4u 59 5h 5k @ca,9 @cq,n 3 @jg,5 3 @jg,5 3",
    "@cq,4e g 0 6 @7v,4 4m 4q 4s 4u 54 5c 5h 5k 5l 5m 0 4 6 4n 4s 4t 4 a @ji,5 4q 4t @6m,b 6 9 18 @cs,5 3 @y,5 3 8 @rt,4 @c8,h 4 p @bg,4 8 6 9 t @b6,7 @26,4 2 c 0 1i 29 2c 2d 4n @2q,4 5m 5n 0 4 0 2c 2d 2e 0 6 0 2c 2e 3d 4c 4e 0 8 9 2d 3d 4c 4e 4q @a2,4 @o,4 4 @o,7 4 c @n3,4 @r,4 @aa,c 0 @h7,4 2c 2d 2e @n0,7 a @g,6 @20,4 @i,8 9 18 @27,6 @au,4 @2w,4 3 @2w,7 3 @2w,9 @o,f e @xe,5 @3o,5 @ne,p 2c 2d 2e @o2,d c @o,8 @5e,4 @io,f @5q,5 @o4,4 @6e,4 5 @6e,7 5 a 9 t @6f,6 @oe,4 @74,4 2 @74,7 2 @74,9 @o,f g 2 7 1i 29 3d 4e 4q 4r @bd,5 5n 5u 63 4 @102,5 4 @102,5 4 6 0 4 6 4m 4r 4t 4 6 2 9 4m @iu,a 8 9 3d 4m 4q 4t 4u 5u 5w 4 4 9 @9e,4 6 2 3d 3f 4q 5w 5x 4 4 2 3d 3f 3h 4 @17n,7 @17o,5 @17n,b c @1a1,8 @17n,7 3 0 3 o kf @17q,4 k g b 0 9 i w @16z,4 52 56 5c @11h,6 2 8 6 h i w 4n 4w 52 55 0 @12b,5 0 @12b,7 @173,6 0 @12b,b @14x,i @18b,e 0 e 0 i w 25 4l 4m 4n 4t 4z 52 55 56 5d 5k @15j,7 4 1k 4l 5d 5e @qx,7"
  ]⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block018

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block019

def data : Exact.Certificate.CompactData.Payload := ⟨3547, String.intercalate " " [
    "6 b 0 2 0 2 1 2 2 @4,4 q 1 2 3 4 5 7 8 9 a b c f h i j k l m n o q s t u v w 5 0 3 s 0 3 w x8 0 0 0 3 10 0 3 14 10 b 0 9 i w 25 34 4c 4m 52 56 5c 2 4 0 4l 4m 4n 0 8 6 h i w 4n 4w 52 55 0 4 6 c h i 0 6 0 c 4l 4m 4w 4x 0 @u,6 a 0 2 7 9 i 4l 4n 4r 4x 4z 0 4 2 5 7 9 0 4 0 4 5 6 0 4 4 4l 4r 4s 0 6 0 6 4l 4m 4s 4t @18,7 e 0 i w 25 4l 4m 4n 4t 4z 52 55 56 5d 5k 1 @2o,5 1 @2o,9 1 @2o,5 1 @2o,7 @u,7 @2o,b 1 @2o,5 1 @2o,5 1 @2o,5 1 @2o,7 @18,8 i w 1k 4l @2l,4 5d 5e 3 4 1k 2c 34 35 4 c @58,4 @a,4 @5c,4 3 @5c,5 3 8 @5i,4 @u,5 @5s,5 4 8 c @x,6 4x @1g,7 a 6 @u,5 4n 4s 4x 4z @1y,7 8 6 @h,6 4t @2e,7 @9p,9 2 1 2 s @9p,b e f g h i @9q,5 p @9r,6 3 0 3 1c 0 3 18 x8 0 0 m @9l,i @6x,a @9l,2f 4 1k 4l 5d 5e 1 @7d,5 1 8 0 2c 35 4m 4n 5e 5l 5t @s,8 2c 4l 5l 5m 1 6 0 2c 2d 4n 5m 5n 1 4 0 2c 2d 2e @e,4 2e 3d 4c 4e 1 @fw,5 2 1 @69,5 b 0 3 6 9 c f i l o r u 0 0 @q,7 @gp,5 n @gm,5 @6w,6 @gl,5 @gj,7 d kf @gd,4 2c 0 3 20 0 3 1o 0 3 24 0 3 1s 0 3 1w 0 3 28 0 3 1k 0 3 1g 0 3 2g 0 3 2k 0 3 2o 8o b 0 18 1d 1j @h7,4 4q 56 59 0 a 0 6 9 18 4l 4m 4q 4s 59 5a @fp,e 9 8 0 2 9 4l 4n 4o 4t 4u 0 4 2 4m 4o 4q 3 c 0 6 9 h 1d 4l 4m 4q 4u 4w 5a 5b @ib,k 2 @ib,t 2 @ib,7 9 @2m,f 2 @2m,5 2 a 9 i w 1j 4q 4u 4z 52 5b 5c @kh,6 @in,1w @30,7 e 6 1d 1j 25 29 4n 4s 4t 4z 55 56 5c 5d 5h 0 4 1d 1y 29 2a @6y,4 @8,4 @mf,6 @i,5 8 0 @h,6 4n 9 @y,5 9 c 0 2 9 @z,5 @7a,6 @10,6 2 @1p,4 4m 4o 4q 5 @1y,5 6 e 0 9 1d 1k @i,4 4n 4q 4t 4u 5d 5e @22,8 @k,5 2c 34 35 @30,7 e 6 h 1y 2c 34 35 4l 4n 4t 4w 5d 5e 5h 5i @r5,k 4 @r5,t 4 @8u,n 4 @bg,5 4 c 0 9",
    "i 1k 4m 4n 4q 4u 4x 4z @3o,4 @o5,4 0 @nj,b @i,7 @nj,9 9 @px,5 9 i 0 2 9 18 1d @4n,4 4n 4o 4t 4z 59 5d 5e 5i 5k @do,6 8 8 2 7 18 4m 4q 4r 59 5a @uz,i 3 @co,n 3 @fa,j 2 @xl,5 2 @xl,7 @yf,6 @fa,c 2 @xl,5 2 @xl,5 2 @fa,1b a @fa,5 a @10l,9 a @xx,5 a @10l,7 @u,7 e 9 i 18 1d 1j 1k 4l 4q 4x 55 59 5c 5d 5e 8 @wt,5 8 c 6 9 18 @7v,5 @l2,5 @7w,m c 6 h 1d @8e,5 4t @ku,a @xt,9 @g,8 @xt,8 2 @wv,5 2 @xt,b @i,7 @2e,h i w 1j @2e,4 4t @ko,4 b @ba,5 c @10r,d b @wi,5 b @10r,9 c @o8,5 c @10r,9 @1g,7 i 6 h i 1j 2a 2c 35 39 4l 4n 4w 4x 55 5c 5e 5k 5l 5q @17p,k 7 @17p,t 7 @pe,n 7 @s0,5 7 @gk,4 2c @gk,6 5l 5m 0 6 6 i @ga,6 6 @g0,4 @xs,7 0 @xs,5 0 @xs,7 0 8 9 2d 3d 4c 4e 4q @1u,4 @yg,4 7 @yg,7 7 i 2 7 1d 29 2a 39 @s,4 4r 4u 4z 5h 5l 5n 5q 5t @1bn,d a 0 2 4 6 7 @ob,5 @1cb,d 8 @q1,5 4l 4r 4s @oc,7 @qa,b @pu,7 @qa,t @pu,7 @qa,g @y0,5 1y @y0,5 5h 5i @1aj,7 @1dn,7 4 @ny,5 @p6,c 4 @y0,5 4 @y0,5 4 @p6,11 2 18 1d @tb,4 4u 4z 59 5i 5k 8 @ni,f 3 @x6,5 3 @x6,5 3 @ni,35 0 @12s,f 0 g 0 6 9 1d 29 2c 4m 4q 4s 4u 4z 5b 5h 5k 5l 5m @zs,8 @109,5 @tk,5 @9i,5 8 6 h 1y 4n 4t 4w @xk,9 4 c 4n 4w 4x 4 @eq,7 4 @eq,6 a @ui,4 4q 4t @6u,5 8 6 9 18 @nw,5 3 @fi,6 8 6 h 1d @nc,5 @sw,7 @1s,5 2 @gi,7 2 @gi,6 c 0 1d 29 2c 2d 4n @3s,4 @go,4 @3s,6 @13k,5 @gy,4 @48,6 a @g,6 @h8,5 @4q,6 c @140,5 @hi,7 @ds,8 @1i,8 @fq,9 @1i,9 @ea,8 9 i 1y @iy,5 4u 4x @13g,4 @jo,e i @jo,4 4t 4x 4z 9 @1i4,5 @kq,4 @1i4,4 9 @kc,9 4 @1is,5 4 @1is,7 4 c 18 1d @3k,5 @ds,7 @1jk,4 8 @1jk,7 8 a 9 18 @lt,6 59 5a @26,o 3 @1ky,5 3 @1ky,7 3 c 9 i 1d @4a,7 @11a,4 @ny,4 2",
    "@ny,7 2 @4a,x @1c,f i 9 i 2a 39 3d 4e 4m @179,4 5b 5k 5n 5q 5t 5u 63 7 8 @1qz,4 4m 4r 4x 4z 7 @15k,5 7 @15k,5 7 6 0 4 6 4m 4r 4t 9 6 2 9 4m @sg,a e @qe,6 4m @qc,5 5q 5t 5 @14c,5 5 @14c,5 5 @qa,b 6 @uw,5 6 @uw,5 6 a 0 4 @1g5,5 @26,4 @fw,6 a @1fn,6 @2g,4 @pc,n 8 9 i 1y @ay,5 4 @4e,9 @om,d @4e,f @1de,6 0 @o8,16 @66,f @1bc,6 0 8 9 i 1d @9y,6 @7o,9 @1am,d @7o,7 0 @7o,7 @1s4,6 0 g @9g,5 @9f,7 5q 5t 5u 5w 0 4 i @fg,5 9 @za,4 c 9 @yv,4 4q 4t @8g,5 @wy,8 @1mq,5 @im,b @6m,9 @1m,b 4 8 18 1d 2a @tu,6 6 9 18 @fk,6 @2a,4 3 @4m,a @2w,b 0 c 2 2a 39 3d 3f 4q @3m,4 5w 5x 7 4 2 3d 3f 3h 7 c 2 @12b,5 3f 3h @bw,6 @a2,b 3d 3f 3h @ai,9 1y @x,5 5i 4 @1g,5 @x8,6 3d 3f 3h @x8,8 3d 3f 3h 8 8 2 18 @i,4 @x8,5 3d 3f 3h 3 8 2 1d @2d,4 @1jg,4 @2w,4 2 @22y,8 @2jo,4 r @22y,a d e @2jl,g @232,5 34 0 3 38 0 3 2w 0 3 30 k @2jl,c @20g,7 @2jl,9 @2e9,6 @13a,8 @2hr,7 c 0 @2ic,5 4x @2ib,5 @1mk,7 @1e,u 8 w 1k 4l 4x @2h1,4 @1hs,7 @2h1,j 4 @2h1,9 @g,8 @2h1,8 @2b4,7 @29w,6 @29x,6 @29w,e"
  ]⟩
def specs := DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.decode data

theorem accepted : specs.all DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router.checked=true := by native_decide

attribute [irreducible] data

end DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenBlocks.Block019
