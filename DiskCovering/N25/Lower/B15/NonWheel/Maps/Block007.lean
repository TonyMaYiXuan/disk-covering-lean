module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block007

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5420,
    "4g g5 1l d 0 @1,5 j k l m 0 4 4 5 4 6 5 6 6 7 7 -1 5 7 9 b c e g5 2r 0 0 f @u,8 0 4 0 7 4 5 @v,d 2w @1o,5 i @v,4 d 0 4 3 5 @v,6 1 e 1b 7a @2f,5 h \
      @q,5 o 9 2 3 2 9 3 4 3 9 @v,6 6 9 7 9 8 -1 2 4 @1v,5 1b 7g 3 @1t,7 n 0 0 o a @12,6 4 9 @14,7 8 7 9 8 @18,b 24 3 @3w,9 1 @4t,a 1 2 1b 2i @33,5 3 \
      i 0 @s,4 3 3 @3q,6 2 1b 6g 1 1 h 0 n m l k j i 3 o b @3q,6 @2m,6 5 9 @2o,8 @13,3 28 5 1 0 0 @15,4 0 0 6 0 2 2 8 7 8 1 7 1b 2m 5 @2b,4 @47,4 h 3 \
      0 3 2 8 6 7 @n,3 4 1e 2f @61,b 0 6 2 3 @29,5 @3r,5 @4n,6 a c e 1e 4a 1 1 0 @3b,7 h o d @71,a @3d,e @61,8 @1e,4 28 1 @93,4 0 k l @2l,4 2 @5c,4 1 \
      e 1e 2m @1z,4 0 m l k 0 i 3 @5x,a 1e 6c @5x,c a @5v,m 1e 6q 1 1 g 0 d @3n,7 c 1 2 1 9 @4r,4 @3p,f 9 @2t,3 8f @5q,5 @3e,4 m n @bt,7 @x,6 @4k,7 1 \
      -1 1e 8z 9 1 0 k 0 i @39,5 @z,9 @5j,b 1 7 1e 95 6 1 @x,6 0 l k @1y,l 4 1e 95 a 0 0 @99,4 @30,4 @z,l c 1e 95 b 1 0 l k 5 @21,5 @z,l 9 1e 2i 8 \
      @7o,4 3 @3w,5 @ba,b @6n,3 h @6n,9 @dl,7 @6l,i 3k 2g @9e,8 j i h @cd,4 2 4 @8t,4 @cd,8 5 8 a c e 3k 2d @ae,a h 0 4 2 @ag,7 @w,a 7j @ka,c a @2z,e \
      @kc,a @18,6 23 d 1 0 0 @32,4 @1f,4 @30,5 @ff,4 @3t,3 6m @bj,13 5l v 1 1 @ga,9 0 @32,b @p2,5 @g5,8 3 @32,5 @18,c f 0 a 0 2 0 3 0 7 0 8 @ir,6 \
      @1c,6 @18,a 7s b 1 @7b,7 n m o c @m2,m @2k,c 21 @7q,5 b @1f,6 5 @l3,a 1 c 5l 28 b @r,3 @8e,5 0 d 0 2 @8h,4 @l,3 6t 0 0 @do,4 @t5,5 @b5,4 @65,i 8 \
      9 1 e d 1r 7 1 k @ub,5 @cv,4 4 @t,3 7 @4n,7 5 8 9 b d e d 37 @v4,a n 0 5 @v4,8 @y,c 70 @wx,5 @y,6 o c 0 8 0 @oc,m @1c,8 k 1o @z3,6 @tl,4 n @36,e \
      7 9 a @w,3 33 @36,c 6 3 @yc,9 @10,c 65 @38,4 @65,6 n o d @38,4 @69,j @3a,7 @1e,5 m 71 @7j,4 @xn,4 9 m n l 6 @tu,8 6 8 @2e,7 a b d e m 1g @4a,7 0 \
      9 m n 0 1 7 8 1 8 m 1k @z4,6 @mw,4 1 0 2 4 5 @l,3 2 @24,4 @13n,6 @24,4 7 0 6 0 8 @14m,9 @26,b 7h @c0,4 @1o,7 o @d7,5 @u,3 9 1 e m 4m @wt,6 0 \
      @gj,5 @jk,e @dy,7 9 @1x,4 8 @1y,4 w 1o 4 @1z,5 @mr,5 @12p,4 @8g,6 @2u,4 6 @xk,4 w 68 @7e,7 8 @7e,4 a @7e,b @78,d @18,5 12 1r 4 1 @lk,5 @lt,4 \
      @lp,4 @9m,6 @w,5 8 a b @w,3 c 0 m @1aj,8 @30,f @w,5 37 c @t,4 g @ag,5 0 5 1 3 @k9,8 @y,a 70 c 0 l @y,8 o b @nq,6 @sq,f @40,6 @1a,4 13 22 @qx,4 \
      @19,5 @8,3 5 1 2 @2a,8 @73,4 6 8 @19s,4 13 71 4 1 j @il,5 a k j @c7,i 6 8 9 @10,3 1g @83,7 0 a k j 0 1 4 5 1 b 13 1k @9v,9 4 3 @c7,8 13 74 @c7,8 \
      a @c7,m 6 8 @36,4 7h 3 @26,4 @1o,6 @c7,b 5 13 4b @c7,11 @54,6 1g 85 9 1 @vq,7 @11l,4 @1g4,g @17,5 4 @de,6 1g @hi,i 1q 7a @lf,7 7 @d1,4 7 @cv,8 \
      @1bn,a 6 @nd,4 1q a @1j,6 @11,4 0 0 2 @w,4 1 6 1q 28 2 @4m,4 0 m l 0 0 3 @l,7 4 1q 7p @k,3 h i @1fw,6 f 7 @wo,a @6y,7 4 @51,4 d 1q 4l @1f9,7 0 0 \
      i h o @u,3 @16l,4 @wa,a @4y,4 @14,5 e 1q 7x 7 1 0 j i h g @1an,5 @di,e @hi,c @2f,7 v 0 0 1 h @5o,7 @39,4 @16,6 @5r,8 1 8 1w 2f @s1,f @hl,8 @4c,7 \
      @9c,4 1w 7d @ff,9 l m @gp,g @16e,c @1a,6 7k 5 @1ph,6 @zl,4 @bv,7 @ao,9 @92,d @18,3 21 @1q1,7 @1n3,5 5 @vj,a 1 2 1w 28 @sd,5 0 @1rh,6 2 4 @l,6 2m \
      @f4,7 l 0 j 5 0 3 @l,4 @9v,4 1w @1qa,b 7 @1qa,7 6 1w @1qa,m 1w 6f @1mo,c @16j,7 @xo,i 1 2 1y 26 @zv,s 4 6 @yh,4 1y 2n @8u,v @10,4 6p @1d9,4 \
      @1sf,9 @1d9,n @c5,8 @1e,8 @4j,8 h @4j,q @1c,9 22 1j @91,7 7 7 m n 0 2 3 4 @3i,5 6 8 a c @s,9 5 6 @s,5 @kh,4 4 2b 1l e @25w,k @fo,6 a c d 2b 7p 5 \
      @1qm,5 @za,5 @1oo,8 @3h,c @16,a d @22,4 @ew,7 @1i7,4 @1d3,j @18,9 36 e @16s,5 @dn,9 @fv,7 @lf,7 @y,4 n @26,4 @ek,7 @1m7,6 @ej,6 2n 7h @9y,7 \
      @ct,4 o @fa,4 @jl,7 @ly,5 @19e,5 2w 1o @10e,5 @2n,6 @126,d @x,3 a b e 2w 33 @11a,c 6 @z2,a @10,c 68 @af,7 8 @af,4 @nq,o @16,4 2x 81 a @go,5 \
      @4t,5 @v5,k @an,4 7 @q6,4 2x 24 @mz,8 0 0 c 0 4 @3c,8 1 b 2x @5w,9 a m n o @4x,4 @hj,6 9 2x 1w @p,8 @236,4 @hj,4 9 @zp,4 @sl,9 @2f,6 82 c @u,3 \
      @6n,6 a @x0,7 @zv,9 @2l,f f 4 @vl,4 @et,4 1 9 39 1k @o,4 @22s,5 c n @1pp,4 @73,6 @1db,4 e 39 1g 6 @156,7 c l k 0 1 5 6 1 d 39 7h @1yl,7 @1c,4 o \
      4 @7m,4 5 6 6 9 1 b 39 82 6 1 @128,6 c l k m @l4,5 4 7 @m4,6 1 b 3q 1z @5e,t @2m3,4 d e 3q 1n 6 @31,6 @26r,5 2 2 3 2 8 @t,b 6s @17x,4 3 @110,6 o \
      7 @1qu,5 @pm,b 3q @yd,6 6 @1h2,4 f @s1,4 @11u,c 1 7 @v,c o 0 7 @11n,8 @2b1,8 3q 6s @dj,6 0 0 @sh,4 6 @dh,8 @2j,6 3w 2f @277,f @s7,a @89,6 a c e \
      3w 7k @2aw,5 @20t,7 @239,e @2je,b @18,6 28 @26b,5 0 @26b,6 2 3 4 4 6 1 e 3w 2m @284,8 0 l b 0 @i1,6 6 1 c 3w 21 @yl,5 @26v,6 @ma,8 @ul,4 @1e,3 \
      6f @21c,c c @u8,n 9 @15,3 28 b @9g,8 0 9 @9j,6 1 a 3w 2m @23n,4 @185,4 0 n d @34,4 2 8 3 4 1 c 4i 1u @1iz,6 @vd,5 0 @6e,5 @xn,6 @ax,3 @ex,4 a d \
      e 4i @1oy,5 4 @2vz,7 @288,9 1 3 4i 4h @2qs,9 0 @1hs,4 @3x,j @1y,b 88 @6m,4 @1z,7 o 9 @19,i 1 5 4k a @1fe,4 @1ss,5 4 0 @1mc,4 5 6 1 3 4k a @4h,6 \
      c @2u,4 @l,7 d 4k 4f @i,3 f h @1t2,5 n o 9 0 2 0 @29,c 9 8 9 a @3c,7 b d e 4n 2b @6a,h @1q7,6 @4c,7 9 c e 4n 71 @1w7,6 @z,5 @328,8 @5l,l @19,4 \
      1g @1km,7 @5o,4 @1rh,5 3 4v 68 8 1 k @9n,6 m l @el,a @1u,6 @2fa,a @1mc,5 4v 24 @1aq,4 @98,7 @29p,a 1 3 50 6n @28i,16 3 @9f,5 50 23 @23,o 23 \
      @2hb,5 @41,4 @vl,4 @jl,8 1 d 50 6n @1af,16 @2s,6 52 1u @11w,6 @22a,7 @lo,a @7l,4 @9t,6 52 72 @245,5 @22b,7 @2q1,7 @1bi,g @148,5 @1d,8 m @fs,4 \
      @cx,4 @4h,4 @4f,5 @d3,6 52 4h @2z,a n @2u0,g @d5,6 @1y,b 88 @2qz,4 @1z,7 @14a,4 @17,g 1 b 57 7h @qx,7 @bg,4 o @59,6 @3w,a @392,5 58 26 @rw,h \
      @29i,b 3 6 @qo,4 58 2n @sw,s @10,7 6p @ce,18 @1e,4 5a 1o @2e,5 @bs,7 @bp,9 @w,6 9 b e 5a 33 @4a,v @10,4 65 @cw,18 @1e,8 @1nb,12 @1c,6 5r @13a,5 \
      @24a,7 o 8 @60,7 @14,9 @lz,5 @14f,5 5r 6s @3v,6 @v7,5 o 8 @3v,b @15,g @ml,5 6 @3ez,f @mj,f @2b,9 @145,8 h o @150,6 @29,m 0 k @1d1,4 @25g,4 \
      @3u0,d @342,c 7 9 d e 5w @16,5 l @16,7 @14l,c @3h,d 5 7 a @18,3 24 @n8,n 66 1r @6h,4 @1,4 @c8,5 @1ji,8 @40,6 @36w,4 66 7a @c9,7 9 @53,d @1sb,9 \
      @2o,4 @12,3 4l @16n,8 @1ep,4 @2ad,9 @1et,b @27,8 a @fc,6 @26,4 0 @38c,5 4 1 a 66 @38x,5 j @38x,b 4 1 c 66 @3ct,7 @3c,5 @2co,k 69 1r 9 0 @38r,6 \
      @3c,4 @hf,d 5 7 8 b e 69 37 @hf,c @3c2,7 @hf,4 @y,9"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block007
