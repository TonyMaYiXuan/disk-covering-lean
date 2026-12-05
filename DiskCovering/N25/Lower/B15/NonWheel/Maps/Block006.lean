module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block006

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5372,
    "4g 71 i 2 0 0 0 j k l m n @8,3 4 4 5 5 6 6 7 7 8 1 1 71 4s @g,3 f h i @r,5 o f 0 2 0 9 2 3 2 9 3 4 3 9 4 5 4 9 5 6 5 9 6 7 6 9 7 8 7 9 8 9 8 -1 1 \
      5 7 9 a d e 7j 1r c 0 m 0 @1,4 j k l @27,6 5 7 6 7 @w,4 6 8 a b @w,3 4 1 i @w,5 l k j 0 4 3 4 3 5 @10,4 @w,a 34 c @t,4 g h @1s,6 1 2 2 @1w,5 \
      @w,a 37 4 1 @w,4 n m @1s,4 5 1 7 @4x,8 7 -1 @x,7 28 @5s,5 0 k l @20,4 2 @v,4 1 1 ey 14 a 1 l k 0 h g 0 n m 0 0 5 1 2 2 @1i,7 5 -1 2 9 b d ey 14 \
      e 0 0 g @79,8 5 1 @7a,9 5 -1 7 @v,4 2w @2b,4 @v,8 4 4 6 @83,8 ey z @2f,n 1 7 ey z @2b,n 1 2 10 1l @5f,5 0 0 @5f,5 @83,b 2 @5e,4 c e 10 2j d @u,4 \
      @ai,6 0 6 2 3 @85,8 @10,c 69 0 0 f 1 @bh,8 d 0 8 @bh,4 @bf,l @1e,9 2x @2e,6 @43,5 0 4 @9j,6 @2a,c 2w @9l,n @38,d n @38,9 c @34,n @36,a 78 1l 6 \
      @6g,6 @2b,4 0 4 @26,4 6 8 @28,4 1 5 7 @w,5 2r @ej,6 @v,5 0 4 3 @34,9 @w,8 m @ii,n 78 4w @f6,9 @3t,4 1 2 1 9 2 @ic,o @21,4 7h @a9,o @gk,5 @w,3 36 \
      @3t,a j 0 5 @a5,8 @3v,6 @y,6 n @1u,5 @x,6 @3v,c 7h 4x @3v,15 @21,6 75 0 0 n 0 0 @90,5 d o a @8y,h 9 8 9 1 e 7v 31 @4u,5 @a1,6 0 6 3 4 @z,3 @hg,7 \
      @21,3 4 7 9 a c e 7v 77 @3d,5 @e9,8 @3d,5 @pq,5 @66,5 @3f,e @1e,7 28 @5f,4 i @m1,8 @a7,4 @2z,3 66 2 0 g @2y,8 o b 1 @1t,5 @5a,g 1 1 8p 2h @42,9 \
      0 n @qe,4 @76,5 @3y,5 6 8 a d e 8p 23 5 @v,3 @bu,6 3 @dn,4 @9s,4 7 8 1 4 8p 59 @jv,a n o d @u9,t @23,7 88 @61,4 0 5 @1e,6 9 1 @18,h 1 4 8y 31 3 \
      @b2,9 i @80,6 @36,8 @1z,6 9 b e 8y 7g @80,9 0 0 o a @80,c @27,7 @37,7 @18,4 28 2 1 @bb,4 @hz,4 3 0 2 @62,4 @2t,3 2m @s5,8 @c1,4 3 @6p,6 1 1 8y \
      2i a @7f,5 @8l,5 0 3 1 3 @2a,4 1 e 8y 24 @6g,8 0 0 d 0 4 2 3 2 @85,5 @p,3 6c @9t,c a @9t,k 1 1 h3 2l @9r,8 0 m @9r,8 @yb,5 @4g,4 d e h3 2a @am,l \
      @v,9 @3g,b @v,3 @3g,8 @v,9 5a @ar,13 @1d,8 hc 1x @k4,6 @mp,4 n 0 3 1 2 1 8 @3w,4 3 7 a b @t,3 20 0 0 f 0 @t,9 0 2 0 @t,c 22 3 @qa,b 5 @jb,a @x,9 \
      1q @5m,5 0 0 @6h,5 2 @6d,6 @r,6 hv 28 @wv,8 @5i,4 @16f,5 @r,3 @41,5 n 1h @1i,8 9 m n 0 1 @wj,6 7 a b c e n 1g 7 @re,6 0 n m 9 @q,4 1 8 23 7c \
      @4h,4 @aa,7 o a @10a,4 @6n,a @6l,6 9 -1 2 @h8,4 b d e 23 1q 9 @1s,6 h @14y,4 2 2 8 @t,c 2d 1l @1aj,5 @ah,7 @1bf,b @x,6 e 2d 2w @1bf,7 @w,5 5 1 3 \
      @102,4 @y,e 2x @ix,6 @1d8,4 i @mv,c @w,8 2j @jt,r @10,8 69 1 1 @4e,4 @z,4 h @12u,4 @cf,n @1c,9 6h c 0 l @46,8 @l5,8 @1e,d 9 1 e 2f 1k 1 @ky,4 c \
      0 @2d,4 0 @55,7 1 b 2f 6r 1 1 g @kv,4 @30,5 9 @1o,f 9 8 9 @7x,6 9 b d e 2f v 0 0 @170,5 a m n o 0 8 @47,a @16t,9 4 6 8 @14,f f 0 8 0 2 0 3 0 7 \
      @1c,4 @ir,5 @6f,7 @14,4 @3f,3 h @3f,9 @28,b @3d,h 7a @b8,8 @3e,4 7 @11,8 @x6,7 9 2o 6b @ku,c a @20,a @8d,6 @13,4 @24,5 @103,5 2o 6b @7b,5 @9o,7 \
      a @6k,8 @17,a @3d,7 @19,6 14 9 0 l m @9l,5 8 @1kd,5 1 7 @1d,4 6 7 6 @z,4 a e 2o 24 @1gh,4 @v,4 0 0 b @1q2,4 @ep,6 1 c 2o 7h @4y,7 0 @16c,4 @g8,4 \
      @2m,4 9 1 e 2o 7h @3j,4 0 m l 0 j i 3 @p,b 2 2y @23,b m @23,a @3w,7 b c e 2y 6e @55,6 7 0 @55,4 @1lv,6 @77,7 @11,b @dh,6 m 0 8 @dh,9 7 8 1 9 2y \
      28 5 @n,3 @kx,5 0 j @l0,b @2h,i f 6 @bx,a @11,c 60 6s @fb,5 @1s,4 @bw,4 @fb,b @3o,5 @15,3 3 5 @1tk,4 @15,5 @2x,7 i h o 7 @b1,9 @13,g 2j @11w,7 \
      @xw,5 @9m,4 @ia,8 e 60 7p @r,3 @um,4 @r,4 o @i6,d @h5,9 @1y,6 75 1m @th,8 @vy,4 @1ny,f b d e 75 1n @vv,h @s,a 74 4 1 j @p5,8 o @1mz,p @16,4 k \
      @1p0,n 77 1m @1rh,f @1ao,9 @1ok,4 d e 77 1n @w,8 @19j,4 @19g,5 @s,a l @1ni,n 77 4v @jw,4 @1fi,12 @23,6 8j @zi,10 @1gq,5 b @19,6 @1ot,8 n o @15,h \
      @gc,4 @17,8 9c 28 @ia,5 @jp,4 0 m 0 2 @1dj,4 @t,5 @eo,5 9c 7j @pf,c 8 @bn,g 7 @15,5 @13,3 5b @k5,a n @1hv,c @eq,8 @35,7 @2c,6 14 b @bs,4 @od,4 a \
      0 @1cl,5 8 @jj,6 9c 7g 0 1 0 n m a @10y,4 0 @31,i 1 b 9z 1m @14n,f @1af,6 @2j,4 5 @5o,5 9z 72 e @6v,4 @9j,5 c @tf,c @1ll,9 9 1 d dm 15 8 1 j i \
      @2ca,7 @2cb,5 @ia,4 @2dv,5 3 5 9 d dm 2q @j7,p dm x @1m,n 1 7 dm x a @5x,4 @78,6 @r,d b dm 8p 8 @1g3,6 @t,4 @7x,m 1 1 dm 7x @8y,8 @a1,4 @11,m 9 \
      gm @i2,m 7 -1 4 @f6,5 gm @i1,i @r,9 55 @1m2,16 @1d,5 r @2ci,o 2 @29l,6 r @2ci,o @w,8 47 @134,c @kg,t @1e,8 28 e @1ly,9 d @1ly,6 1 c r @2ij,b 6 0 \
      4 1 7 @n4,7 5 r 66 @6f,4 @5t,6 d o b @2ia,j @29c,5 r 8z @2c,8 @lk,5 @2bl,7 @269,c 2 3e 27 @gj,6 @v2,7 @5m,b 4 5 @xv,4 3e 2i @15w,a @1wj,6 @w,f \
      2z @ib,9 @2c3,8 @1ka,c @10,6 3e @ry,13 @an,3 @1d,6 6s @rx,4 3 i 0 @54,5 7 @rx,5 @21i,a 2 3e 1n 6 @1ss,7 0 h i 0 2 @n7,4 @30,9 b9 5j @ga,6 @5s,5 \
      @2ig,7 @34,4 @uw,i 3 @1dp,5 b9 7p @1zo,7 8 @1c,4 @16b,6 @81,c 7 1z 2c @69,t 6 @1x,4 1z 2d @2xl,8 @1ft,4 4 @l9,5 @2v7,6 @w,7 7j @1e8,7 @1hr,8 \
      @1j0,e @bz,5 @18,9 23 @2j2,5 @2cf,5 @gr,4 @1wd,7 1 e 1z 25 @1x,a 3 0 5 @30c,a 1 2 1z 6p @1bs,4 d @1u3,8 @1sr,j @2s,5 1 e 4e 1n @4p,5 @1eo,4 l m \
      0 2 @4l,4 @1bi,5 6 @wq,4 4e 6k @26a,5 @2yv,8 @323,c @8t,c @1d,b 1n a @21x,j @t,8 @5c,6 @38c,9 @16k,8 3 4h 1m @2wl,f @28c,6 @1m,6 8 b c e 4h 74 \
      @163,5 @2uz,7 @163,5 @ff,g @19,b k @2jn,5 @24,4 4 @2v,e @4d,o @1i,5 6l @6j,a d o a @6h,j 9 1 e 5o 1n @a9,5 @1g9,4 i h @h3,4 3 5 @1u,5 8 @67,4 5o \
      6u @8d,j @k8,c @2aa,9 @1d,8 v 1 @15r,8 h @21k,j 7 @15,5 @13,3 74 @3mv,6 @21m,5 @20f,g 7 9 1 b 5x 7a @gc,c @39,b @37,7 @1mh,7 a c e 5x 2d @mf,5 \
      @ao,4 h i @19m,6 @ja,7 @w,7 24 b 1 @23b,6 @2qj,7 @gj,6 1 c aq 1l @fa,8 @3f6,5 @bm,a 1 @1oy,5 c e aq g @1m5,n aq m @b2,n aq 7p 4 1 @3m7,4 @54,6 \
      @29t,4 @193,5 3 5 3 6 @11,6 @2l,b @17,c @2b0,7 @e9,d @17,a bj 1p @4o,6 @1sr,i 3 7 8 9 @w,3 2p 0 @ci,5 k j @29,4 3 @3uc,6 @u,a 1t @u,7 0 @1cl,4 \
      @u,4 3 3 @u,b 38 6 @1tn,5 @16r,7 @3ag,b @w,6 cc 23 @24r,a c @26u,b b cc 2i @31c,7 @1y7,5 @31c,4 @7v,5 cc 27 @n,6 @b4,5 @n,3 @8i,7 en 28 c @at,4 \
      @gy,4 @2se,5 @3n,7 4 6 9 d e eo 24 @s,5 @bl,5 @2yo,5 @bl,6 @w,6 8 @w,3 14 5 @13t,4 @1yu,4 @y,3 @vr,6 @2d,5"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block006
