module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block004

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5523,
    "4g b2 7d 7 1 0 0 i h g 0 n m l o 9 1 2 1 9 2 3 2 9 3 9 6 7 6 9 7 8 7 9 1 e c1 7a c 0 @1,3 g h i j k @z,c 4 4 5 5 6 5 9 6 9 9 -1 1 3 6 8 a b d e \
      c1 24 2 0 0 0 @14,4 @1e,4 4 3 4 3 5 @11,4 1 1 c1 2i @1w,5 2 h 0 @s,4 3 2 @1o,5 1 1 cx 7x @2h,7 0 l m n o b @2j,a 3 9 4 9 6 7 @3k,4 8 9 8 @2n,3 5 \
      9 b d e cx 24 5 0 0 0 k l m n 0 0 4 0 4 5 6 5 7 @10,4 1 3 cx 8t 8 1 k @5h,9 c @5h,a @4g,5 @5l,7 8 9 1 5 33 1l @3q,4 @1x,8 @1u,9 9 -1 2 4 5 7 \
      @2r,4 33 1n 6 @x,6 n 0 h i 0 2 2 3 2 @t,c 6s 0 0 f 0 3 i 0 @4u,5 7 0 8 0 @88,c 2 33 7n 6 @2h,5 m @1o,4 o a @3m,k @24,b v 0 0 1 h i 6 8 @23,4 0 7 \
      @ac,8 @4p,7 7 @v,c f 0 7 0 2 0 3 @6,3 8 2 3 @6p,5 7 6u 1r 7 1 k @4o,6 m l @5k,a @8a,3 5 8 @2m,4 6u 37 @t,5 @ax,4 m n 0 5 @au,6 @y,e 70 @5o,4 \
      @y,7 o c @5o,5 @ae,4 5 4 @4z,e @1c,9 a @d6,4 @6y,5 @co,4 @3r,5 1 7a a @8d,6 7 @m,5 @l,6 6 7a @16,l 39 4 1 0 h @4v,5 7 j @e8,4 @n,5 8 7d 1o @n,3 \
      @1,4 m l k j 0 @gh,6 7 6 7 @3a,4 6 9 a c e 7d g @w,5 n @v,5 @w,6 @28,6 7m 1i @p,4 @3,3 m l 8 j 0 1 6 7 1 9 7m 9 8 @39,8 j @3c,9 86 7a @7d,7 \
      @4j,4 o 7 @gp,h 4 6 @65,4 86 @5k,k 86 @5k,k 86 28 2 1 @f1,4 m l 0 0 3 @l,7 4 86 7d @14,4 h @2t,7 @jm,j 1 8 9h @hl,o 1 @eo,7 9h 2r 2 @80,4 @ke,8 \
      2 8 @6i,6 @x,b 5d @2t,6 @y,5 @gu,o @19,9 6h 2 0 g @e7,8 o a 1 @q5,5 @d6,4 @lp,b 1 9h 6g 3 1 i @9p,6 6 i o 8 @mm,h 1 ca 23 d @pr,8 0 b 0 4 1 2 1 \
      3 2 3 3 4 1 c ca 7r @o,7 @ji,5 @qf,r @cl,5 ca 7p @1a,5 0 0 @1a,5 8 @1a,5 @2w,c 7 ca 7s 0 1 f n @cq,5 h g o c 0 1 0 2 @i8,4 1 2 2 @27,5 @15,9 9 \
      ca 7t @3c,14 7 a c e d8 21 @vo,7 @wg,5 5 2 3 2 4 @xg,6 1 1 d8 2f e @c3,7 k l c @r,4 @80,5 6 @r,3 d d8 28 @xv,5 0 @xv,6 2 3 @1c,6 6t d 1 n 0 l k \
      j @v8,4 @3d,f @mq,7 8 9 1 e d8 8z 0 1 0 @14,4 @wc,4 @11p,c @10o,6 @z,3 d db 23 @3d,8 @g7,4 4 @45,8 @ys,5 8 9 d e db 88 a 0 0 m @12m,7 @12l,c \
      @2y,6 @13k,4 du 80 2 @v,6 @d9,5 @3x,7 @dd,a @ce,8 eq 2z @sk,c 6 @14f,7 @hj,8 2 4 @11v,5 eq 27 @11,6 @ig,7 @6m,4 @x,f 2i @1y,7 @lk,5 @4s,4 @x,g \
      83 3 @ie,8 0 g @7v,b @uf,g @1b,6 eq @hg,3 @sn,6 k j i o c @73,4 @18q,b @ho,b eq @12k,u eq 6x @jg,9 j i o b @xn,l @1y,7 n @1y,9 6 @1u,a @t,3 2 fe \
      84 0 0 f @95,8 @hj,5 @hh,6 @98,5 @22,6 @17,4 @6j,4 6 7 9 a d e fm 87 @1d,8 0 0 n o b @1d,a @ei,b @6j,5 5 8 c @1a,3 1j b 1 0 0 k j i 4 3 0 n 0 2 \
      @2d,4 1 1 g4 @so,m 7 -1 @qg,6 g4 2w @14o,n @x,9 36 @14n,5 @1fq,4 @x,4 0 7 @x,h @ug,m @v,9 4q @s,3 n @6s,8 d @jp,g @7z,a @1d,9 75 4 1 j 0 0 @pr,4 \
      k 6 o a @6q,4 @9z,h 5 dj 3w a 1 @6i,4 @1hd,5 @1hc,b @7p,9 @2c,8 3 5 7 b c e gh 7g 3 @6c,9 0 o a @3l,a @3j,c 4 7 9 b c e h1 2h @7l,9 @mn,4 @be,6 \
      6 @5r,3 4 6 8 a d e h1 23 @1le,a 3 @1le,b 4 h1 59 @rk,9 @6g,w @22,7 88 @uz,4 0 5 @1d,6 9 1 @17,h 1 4 h @cc,m 8 -1 2 @8b,6 h @cd,o @y,a @ce,3 g \
      @ce,a 1 @ce,9 @y,a 6y 1 1 h @k7,7 h @m8,5 @14r,9 @52,c @1c,d @1rq,5 @1c,5 d @ss,e @1e,m 6h @nt,6 @6h,6 b @1kp,a @6l,d 2 27 2g @u6,j @v,3 8 @4t,5 \
      4 6 8 b c e 27 7j 3 @1i6,9 i @co,m @18,a 2d @28,8 0 @ug,7 5 5 @6x,6 @w,7 59 @19o,8 k l m @5l,8 @c5,j @2a,b 23 3 @97,7 @1l5,4 @14w,7 6 7 @57,3 25 \
      @47,a 5 0 5 @p,8 @ev,4 27 6m @71,c @1rq,p 1 2 42 7a @63,c @11,b @19i,a @1xm,5 c e 42 7g d 1 @1q7,5 i h @jx,4 @51,e @4z,a @18,6 24 d 1 0 @18n,5 \
      @273,7 @19x,7 e 42 31 @1oi,6 @v1,6 5 @1gq,8 4 5 @r,3 6g @231,6 @4z,4 d o b @n,4 @4x,g @1a3,4 42 2i @4x,5 d m @p4,4 0 @xv,6 7 @n,3 28 b @24t,8 0 \
      a @24w,6 1 9 42 2m @wq,4 0 @4y,4 n d 0 3 @l,4 @1jq,4 bn @28v,o bn 8z 8 1 0 @1i4,4 @2ec,b @1i2,e 6 bn 90 8 1 k @z,9 @si,6 @13m,k 3 bn 94 @24,4 \
      @2az,i @1j7,7 @1kc,a cf 23 @1y7,6 @1yx,4 2 @1zv,a 1 1 cf @1p2,o cf @1lq,8 @s4,6 @g3,i @1lu,h cf 88 2 0 0 @2hf,5 @1fu,4 @4y,5 @18i,g f3 1n 6 \
      @23m,6 @1jr,5 2 @vx,4 @15u,4 7 @tw,4 f3 5e @s,4 @5n,6 k o a @6t,6 @on,g @18,8 39 6 1 0 @dz,4 @18,4 @1gp,a @2p,3 74 @1wr,4 @ag,7 o 8 1 @1c4,h f4 \
      1h 9 @3m,6 @2w,4 0 1 @158,4 2 6 a c d e f4 1g @23l,6 0 @nm,4 @p,4 1 1 ff 2i @j,5 @o5,6 0 3 @o4,6 @n,3 27 @n,6 @24s,6 3 @1j7,6 1 1 gi 1o @1al,n 4 \
      @1db,5 gi 2v @1lo,l @v,9 53 @12b,16 @1d,5 7r @11c,o 1 @w,3 b @w,3 @1bv,m @w,a 2w @65,7 @w,6 @ra,9 1 7r 51 @3u,13 @23,a 8d @b2,4 @ca,8 @2sx,q -1 \
      7r 8x @15,12 d 7r 8x e @hp,5 @2an,6 @15,q 7 8s 2j @uy,b @1w7,e @2hc,5 8 a b e 8s 1l @24a,5 @1dk,7 @30n,9 @w,a 2x @1w,6 @uj,6 @1ee,9 @w,a 7e \
      @1qy,c f @1qy,c @2qr,l @1i,6 1v @2lo,8 @1dv,6 @z8,m @2ls,5 1v @tm,b @1h3,d 1v 2d a @uy,9 m @25a,5 8 3 4 @15y,7 @1l,5 @21a,6 5 @i2,6 @i1,8 4 2u \
      2c 1 @1j,4 @11i,7 6 @4o,5 @1fi,7 @1n,5 @q4,4 2u 2d @8o,8 0 @6s,7 @1fe,8 @w,7 7j @5a,c @1al,b @1xk,8 @5c,7 @18,5 @v0,b @18b,5 @v0,7 2 2u 25 @1x,a \
      d 0 5 @bh,a 1 e 2u 24 @vr,n 2u 6p @190,13 36 1n @lc,8 @pq,4 2 @pn,4 @368,6 8 b d e 36 6u @1jd,c @g0,7 @2pi,i @1d,e @1m2,a b @1m2,c @1b,l @381,7 \
      @4l,4 f 0 8 @381,a @r9,8 2 4 @13,g o @v,4 @jn,6 @8y,8 @13,9 74 4 @29r,4 @2t8,6 @2t7,j 5 9k @6k,k @2vy,4 @1q,4 9k 5e @q8,6 @2x7,x @19,5 6k @2x7,z \
      9k @40,w 9m 1m @153,8 @133,5 @328,e @140,4 9m 6l 2 0 f @2v,a @ck,4 @2v,i 9m 5f @55,14 a d e cm @35f,p 3 @1vu,6 cm 7p @v0,5 @ss,7 @tr,4 @1le,7 4 \
      7 @2o6,9 @17,k @38i,7 @3d,d @17,b 17 6 1 @1as,9 0 @1at,l 1 5 cm 1e 6 1 @ye,7 0 @11,8 @3xy,d @x6,4 cm 1f @11,a f @32v,7 7 0 8 @2k1,7 @k9,a 7 cm \
      8p @1e0,x 1 d gk 1m @7j,f @219,6 @17h,4 @dj,4 gk @fl,i @r,9 54 @19l,17 @1d,4 p 1o @q3,4 @17v,7 @1zu,a @26b,5 @20q,4 p 1o @el,f @254,9 @w,7 2v \
      @1s,5 @1ll,6 0 4 @431,6 @1s,c 4d @xb,4 n @1uz,5 h @1yr,f @29b,c @18,5 53 @254,16 @1e,6"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block004
