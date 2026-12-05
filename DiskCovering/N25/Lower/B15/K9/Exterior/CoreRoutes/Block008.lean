module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block008

private def payload : CompactData.Payload := ⟨8123,
    "3k 0 1 2 1 3 2 1 2 3 2o 0 f g h i j k l m n o f 0 @1,d 2 3 2 4 2 5 3 6 2 6 2 7 2 8 5 4 5 6 d u 11 20 2d 2j 2q 2u 34 36 3d 3e 3l 40 0 1 3 0 @1w,1e \
      6 2j 3a @1p,5 2 1 @3l,1f 9 u 11 2j 2u @3h,6 2 2 @3h,1m 1 @1,3 @1p,1f 2u 2v 36 @6v,6 @1n,4 0 3 2o 3 g f n m l k j i h @1p,h 6 2 5 2 4 3 4 2 3 2 2 \
      2 1 @1p,4 5 11 2j 3d @1o,9 1 2 @1o,19 c @af,a @1v,4 @ca,8 9 i h @1x,7 @1v,h 8 2 7 2 6 3 @21,5 2 3 5 6 7 8 7 1c 1u 2n 3h 3p 3r 42 @c4,a @1q,18 6 \
      2o 39 3h 3i @1p,3 @c4,9 @1p,18 5 1c 1u 3h @1o,4 @c0,8 @3d,1f @c0,a @1p,18 3 @3b,4 @bx,9 o m n @do,7 @1m,h 1 2 2 2 3 3 4 @ds,4 2 6 5 2 3 4 6 29 \
      2x 32 3g 3s 3y @by,a @1p,1a 2n 32 3p @1p,4 @1m,4 @5,3 2p @h0,m @1j,4 @6,3 4 2 5 @dv,5 @o2,m 2 1 @1w,1u 3 0 @1w,1f 6 2d 2j 34 @h9,3 @ag,4 @1p,1e \
      g 2d 2f 2h 2j 2k 2q 2r 2u 2v @3n,5 3o @l3,7 @5,3 2p @l3,m @ca,4 @6,3 5 2 4 @oo,5 @l3,7 @vi,g @q,3 @1x,4 2p 7 @eb,8 i @1w,d 8 2 7 @n1,6 @41,5 3 2 \
      2 5 5 6 7 a 21 2a 2g 2t 2w 35 37 3n 3q 41 @99,4 @1t,1q @7g,7 2 2p q @em,8 m @1t,d 1 2 2 @u0,6 @5o,5 6 2 7 5 3 4 5 c p 10 21 2g 2i 2p 2t 33 35 3c \
      3m 3z @10,4 1 3 3 0 3 2q @9c,k @6y,4 @9c,8 @7l,4 @1,4 5 2 4 @i7,9 @1p,6 1 2 @1p,19 4 29 32 3s 3y 1 1 @1n,1g 5 29 32 3k @jt,5 @3d,6 2q 6 @1m,7 f \
      g @1o,b @l6,5 @e6,8 @1o,7 4 6 6 a @cc,5 34 @jq,7 @1t,1s 2 @5c,6 @1t,1l 3 @75,7 @1t,1k @1r,5 @1t,1d 8 2d 2k 2r 34 @lc,4 @1q,4 @1r,1e 6 @1q,4 \
      @1p,4 @cc,8 @jc,k 3 @jc,b @hl,4 @1p,5 0 7 7 3 30 3j 3v @17v,5 @168,4 2q @j5,k @jx,5 @j5,7 @3j,4 @1m,5 1 3 3 6 2v 3a 3e 3j 3r 3w @1p,6 @y,3 \
      @1p,19 5 17 1p @1o,5 @1m,4 @1o,4 r @ry,7 g f @1o,b @4r,7 @ru,6 @8f,b @1jx,6 @1cz,7 1 2 2 3 2r @1i7,u @o7,8 @vq,4 @ds,e @1d2,4 @1t,1d @1p6,c \
      @3i,1p @1d7,4 @3i,1k @1d7,5 @1p,1d b 2d @12o,4 @3i,4 @12l,6 2 @75,4 2r @1no,u @yu,8 @12l,4 6 @1pc,b @ak,5 @1o,19 @1w6,b @15y,5 @4,3 2r @1ih,u \
      @j4,8 @1ih,4 8 8 8 @1p9,4 3i @1pa,9 @1r,1c @1pa,d @3g,1o @af,4 @8n,3 @1kd,u @l0,8 @1kd,4 @13v,a @1p,6 @8o,3 @1p,1a @1m2,6 @133,4 @5,3 3 2s @dv,b \
      e @1h,a @dr,6 @aj,7 @dt,4 2 4 4 7 29 2m @178,7 @at,4 1 @1o,19 a 20 29 2d 2n 2q 32 34 @3f,8 2 0 @1r,19 8 29 2d 2f @1p,5 1 @x,4 @3g,1b g @1p,3 2m \
      2n 2q 2r 2x 2y 32 34 3g 3k @3m,7 @c8,5 2s h @tk,6 n m l @1x,9 @gy,5 2 @8w,8 7 @c8,4 @v9,4 a p 17 1p 2p 2w 33 3e 3j 3n 3w @8s,7 3 2 2s l @vc,7 n \
      m @1r,9 @ir,7 @e3,a @af,6 @8s,f @1o,19 @8s,f @c6,4 2 2s @10h,b @1r,8 @75,7 @e,7 @1l9,6 1 3 3 4 @123,3 @50,5 @8n,4 @1l,18 @6r,l @1r,16 7 2e @1p,3 \
      @1o,7 1 3 0 2 3 2t @v2,i @1m,8 @15d,a @du,h @1r,6 1 1 @1r,1a @8k,f 1 3 2 0 @1t,1a @o5,7 @hc,4 @3i,1e @he,j 3 @22,6 2t a @1ho,8 @ys,9 @1s2,8 \
      @1hl,a @2h,4 5 5 7 @215,e @rx,4 @3s,4 p @1ct,8 @3s,a @ux,5 @26x,5 @fw,b 5 3 5 5 d @1zc,a 3i @1zd,4 @aw,6 2 2t @1ge,i @cl,6 @15z,8 @n4,8 @cn,f \
      @7d,5 @1q,1a b @g4,9 @1ia,3 @aw,7 @1u,1a @1ln,a @pl,5 3 2u @s9,i @1b,5 @sb,5 @2dw,b 3 4 @73,h @u4,5 @1u,1n @1sm,4 @1u,1c g 2b 2e 2g 2i 2o 2p 2s \
      2t 2z @1w,5 3t 3z @2hk,6 @1,3 2u @1db,b @1x,c @vn,5 @2hi,b @2dt,g @2hf,5 @1r,3 @1wa,b @1r,c @tz,5 @2fk,b 6 7 8 9 u 1c 1u 2u 36 @1bk,7 @1q,1d b \
      @1q,3 2n @1r,4 @1bl,4 @74,6 0 3 2u @19w,b @1s,c @lx,d 2 6 5 1 2 3 5 1e 2w @fz,4 @8r,7 2 2u @ua,i @1m,5 @14t,9 @ua,7 2 3 4 8 @qt,3 @qs,3 @2xk,b \
      2v @2s3,15 @la,j @2mj,7 @1w,1o @2xk,8 @1w,19 5 10 2i @2o7,3 @2xj,9 @1o,19 @fz,n @5,3 2v @2xj,15 @ui,f @2xg,8 2v @2vn,15 6 8 @g3,i @1s,1b @g5,d \
      @2xg,8 2v @2xg,15 @175,4 @el,9 @w,4 @y0,4 2w @2u0,q @18w,t @1ti,5 1 @1r,1a @18w,d @1t,4 2 0 @1t,1a @18w,9 @3i,1g @18w,m @22,4 2w @18w,i 0 0 3 5 \
      @2aw,8 @9d,a @18w,i @18v,4 @3s,3 @18w,i @1t,5 @1os,h @i6,4 a @lp,4 2t @ln,6 @at,7 2 2w @2p7,q @18t,r @7a,7 @1q,1a @18t,d @at,7 @1u,1a @18t,8 \
      @xx,5 @w,3 2x @au,m @1ag,g @268,g @wf,4 @4,3 @1q,19 @g2,f 3 @1u7,4 @1t,19 @26c,b @3k,1g @g4,o 3 2 2x @g4,m @1p,6 @1z,7 @g4,m @1u,7 2x e @1s,8 \
      @36t,c @1qr,h @2kd,6 a @sq,9 @sp,3 @au,6 2 2x @ck,m @105,8 @1t,5 @24w,f @77,7 @1n,1a @24y,c @ar,7 @1t,1a @jk,b @1ar,5 3 2y @4p9,w @ar,9 @3og,h \
      @1t,1s @5a,4 @1t,1c @35d,b @1p,1e @35d,g @3,4 2 2y @4t1,w @1af,9 @33p,j @3,3 2y @4m6,w @1cd,6 @33p,l @1r,1c @4sz,e @3g,1m @8r,5 0 3 2y @4o2,w \
      @1s6,9 @33p,c @1p,5 @8o,3 @1p,1a @4pr,8 @1s8,5 3 2z @1mr,q @1f9,8 @18d,7 @4gf,h @1t,1q @fs,7 @1t,1b g 2a 2e 2g 2l 2m 2s 2t 2w 2x 35 37 3f 3g \
      @4ie,9 3 2 2 2z @1qd,q @1mo,8 @2d,5 1 @4ie,i @3t,7 2 2z @1on,q @1sa,e @4x7,p @1w,1r @1v,5 0 3 2z @cx,m @2jd,e @cx,5 3 4 5 6 2g 2i @5h,4 @486,4 4 \
      @5,3 2 30 @p4,o @1j,8 @5jo,9 @i2,4 2c 2o 2z 38 @jt,6 2 1 1 4 0 3 2 30 1 @92,8 @4bn,b @1r,5 @56,7 3 @3bq,7 @1dw,d @1p,4 @3g,4 @1p,18 4 @48c,3 \
      @37x,7 4 0 3 30 5 @sd,n @cf,8 @5le,9 @le,d @1r,6 30 b @ou,n @20y,8 @5eg,9 @4pn,i @1t,1e 4 11 3d 3e @4ph,5 @1n,1e 6 @42v,3 @4pd,7 @55,1p @2tb,7 \
      @1t,1b 5 2k 3d @4nl,5 @56,1g 7 2j @1p,3 @14e,5 @h2,5 @do,3 m @vq,n @it,8 @5lh,9 @14e,d"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block008
