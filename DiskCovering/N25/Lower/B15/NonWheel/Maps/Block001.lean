module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block001

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5633,
    "4g c5 7i 2 0 g 0 0 j k l m n 0 o a 1 9 4 5 4 9 5 6 5 9 6 7 6 9 7 8 7 9 8 9 1 1 gx 2c 0 @1,4 i @12,6 6 3 4 4 5 @z,3 7 6 7 @x,3 -1 4 6 9 a c e gx \
      2u @z,7 0 @z,4 4 @z,3 6 @v,d 23 1 @1t,7 @12,4 @v,3 3 5 @1w,4 1 e gx 24 3 @q,3 f n m @p,3 5 0 4 0 7 0 8 @1k,4 1 4 f2 1m @29,5 0 0 @38,5 4 5 6 6 7 \
      6 8 7 8 8 -1 1 2 7 8 b d e f2 88 3 0 0 i @u,6 g f 7 0 3 0 6 @1p,4 @14,4 @3b,4 @12,6 f2 5f 6 1 0 0 h g 0 n m l k o a 1 2 1 9 2 @66,f @29,a 72 \
      @7e,z hx 28 @43,4 h 0 j k 0 0 d 0 2 2 4 4 5 1 e hx 28 2 1 0 0 n 0 l @l,3 4 0 2 5 6 6 8 1 3 ih 15 0 1 @3a,4 j i h 0 0 0 7 2 3 2 8 @8o,6 @4g,4 5 \
      -1 5 7 a c ih x @z,r 1 e ih x 2 0 h @ac,7 @v,i 3 ih 8t 0 0 f @x,4 @aa,4 o c 0 8 0 9 @z,3 9 3 4 3 9 4 @50,c @15,3 2 1 @76,5 0 j i h o c @79,5 \
      @15,k e ih 8c 0 0 f g @2a,8 f 0 1 @2c,4 @1b,p -1 ih 8u @1b,18 5 ih 8u 2 1 g @dl,5 @3r,4 @1b,w c ih 8v @2m,18 7 ih 8v @2m,18 a bg 1l @ex,4 @1,3 \
      @ao,4 @gu,d 3 7 8 a c e bg 7p @s,3 g h @hq,6 f 9 0 1 0 2 @gw,6 1 @db,4 7 @16,o o @37,6 9 @28,5 @gx,a @16,7 75 @gx,z c0 2q 5 @49,5 @ew,5 0 @md,5 \
      @4b,6 @r,3 12 d @2y,4 @eq,5 0 0 7 1 2 1 7 2 3 @eq,8 5 -1 6 8 a e c0 13 d 0 n @fp,7 @hh,j 1 8 a c c0 w @z,r 1 e c0 y @2t,r @3o,3 11 @v,s c c0 8p \
      @v,3 @7i,4 @w,4 @og,8 @6f,d 9 1 6 c0 17 @1w,5 @10,6 0 @11,m e c0 8a @21,a n @j9,7 @8h,k -1 c0 8h @15,12 3 c0 8j @15,12 8 c0 8l @15,12 c c0 8n \
      @97,4 @5m,8 @15,q 1 c0 8r d 0 n f @15,8 d @ih,7 @17,k a c0 19 @bj,b o d @ji,9 @2e,j d6 23 5 @10f,8 0 4 @jo,4 @13m,6 1 3 d6 8z 0 1 @wf,6 i h g \
      @ib,7 @20,4 @1u,6 @1o,4 d d6 94 @z,4 @l8,4 @z,4 @t0,a @2t,h ie 23 @z5,5 i @z5,6 4 2 3 2 @15o,4 5 1 e ie 23 @z9,5 @1v,4 @3i,6 @iv,7 3 7y @14p,p 4 \
      @12g,5 7y 1n @w,8 0 @w,3 2 5 @nh,6 @s,7 54 @32,8 @aj,4 @72,r @1e,a @14m,10 7y @17w,b 2 @17w,g 1 1 cs @4y,m 9 @qh,3 5 @2t,5 cs @4z,i @t,b 74 4 1 \
      i @qa,7 6 o 8 @8z,h 5 d4 28 @bs,5 @1n,4 @17j,5 @bo,5 d4 8z 6 @k,7 g h i @bo,d @i0,9 d4 90 6 @19k,4 @z,7 @14o,e @6d,4 @15,8 b d4 94 @24,4 @1e1,5 \
      @15,d @3u,h fv 14 c 1 m l @dv,4 0 n 0 0 5 1 2 2 3 3 @t7,7 2 4 b d fv 14 1 @jy,4 @19t,7 @v,4 @u2,9 2 9 @v,3 7h 8 @wr,4 @1fy,5 a o 4 @v,3 @2h,5 1 \
      9 fv 24 @i1,a 3 @i1,b 4 fv z @29,n @r,3 @25,c f 4 0 2 @ul,4 @p,3 9 hs @k6,o 81 2j @1ol,h 4 6 @13h,9 4 @12b,5 81 @15j,p @w,7 2x @1w,6 @dm,7 3 \
      @3z,7 @w,a 7e 3 1 h 2 @131,6 i o c @a7,6 @gi,k 81 @158,10 he 1l @go,f @1tf,8 3 7 9 b d e he 3h @vc,5 @kt,7 f @dc,h @26,d @1h,8 8w 2c @1tc,4 \
      @4i,7 @7a,i 6 8 9 c e 8w 2u @10,7 0 @10,4 @q8,5 @o6,8 @w,6 7f @3d,c d @3d,a @3b,e @o6,6 @1e,6 @rx,b @de,5 @rx,7 4 8w 25 2 @69,4 @1ph,7 @1bj,d 8w \
      24 @u2,n 8w 2i a @7q,5 g @cs,4 0 3 1 @18g,5 @n,3 @22y,10 bz @f2,o bz 2d @3t,8 @kb,4 3 @3t,5 8 @1c,3 8z b @1wa,4 @12z,6 @1i6,8 @2h,9 @zv,5 bz 90 \
      b @o4,6 @z,5 @152,r dk 7z @8n,j @by,a @1ki,e 5 7 a d e fc 83 @1qc,4 @j7,7 o d @1p1,7 @de,f @a1,7 2 6 8 @1e,4 @5j,m gj 31 @l8,p 7 -1 4 7 @28y,4 \
      gj @289,o gj 28 @29n,5 0 @29n,6 2 @l0,4 1 e i9 @wk,k gg @j4,o 4 @hn,5 gg 2r 2 0 @23t,4 @am,7 2 @298,9 @v,7 51 @14s,13 @1d,8 gn @r5,q @z,4 @pc,4 \
      gn @r4,m @v,9 @r3,m @v,8 ha 1v @2p,s 5 @a8,4 ha 1v @nj,h @6v,b @z,6 88 @j0,8 @60,4 a @cf,4 @5w,g @17,8 i6 @zt,b @im,d i6 3u @24t,6 @s,5 @23i,h \
      @rv,i 5 @80,4 63 1l 1 @71,6 @2e9,5 4 @h8,5 5 4 5 8 -1 2 3 5 7 9 c e 63 2u 8 @u,4 m @1m7,5 @o1,5 8 3 4 @rr,4 @w,8 2j @o8,7 @p0,5 5 1 2 1 3 @1ws,6 \
      1 e 63 4j @bw,13 @25,a 7e d @2i4,8 g 0 @tw,c @jv,g @2l,3 8p @tp,6 @54,5 o a @1bo,l 9 63 8q 2 1 h @11,v 7 63 8r 2 1 h f @11,8 b @2jl,b @13,c 5 63 \
      8z 4 1 0 @25,8 o 9 @z,j 2 63 8n @33,y e 63 6x @to,4 @7q,6 d o b @rh,c @23d,8 @13,4 8q 2q @gn,p @10x,6 a c e 8q 1y @10,f @2y8,6 @10,f @ho,j \
      @1bl,a @10,6 2q @io,p @10,a 13 b 0 m @wp,7 @2e0,n 8q 14 @ys,5 @z,8 @2d1,e 7 @21,7 8q 1b @11,5 @33a,6 o b @22f,n e 8q 1b 7 1 j i @pf,7 @13,p 4 8q \
      w @46,r 1 c 8q z @42,r @2t,3 19 @1q,b @hb,o @2ei,6 8q 89 @kk,4 f @jw,7 e 0 1 @12b,i @2em,a 8q 96 @r1,c c @15,p 1 f5 1x 9 1 0 k j @vw,6 @13d,5 \
      @ab,6 2 6 a b d e f5 20 9 1 l 0 @u,a @d5,8 @u,7 1g 9 @qh,6 @u,5 1 @1e5,4 fq 23 a @j,3 @n1,5 0 c 0 @1to,4 @1e7,5 1 b fq 61 @pu,9 @2gd,9 @il,j \
      @2k,4 5 7 b d e hl 3m @1md,1a 6 9 b c e hq @166,k hq 3n @22,1b @25p,4 i4 3s @1h,1b @u4,4 gd 1r @3ai,4 @1,4 @147,5 @1az,8 7 -1 4 8 @yw,4 gd 1r 7 \
      1 k @15y,8 @19z,d @v,6 34 @nf,7 @3mi,h @v,6 @3gd,7 @1dk,4 3 0 2 @1dg,6 gd 4z @yo,7 @37h,5 @rz,a @1ae,e @1s,5 hh @2d9,m @1v4,4 @6p,4 hh @2d7,i \
      @r,9 3k @1xc,1b @1h,4 1l 2c @2zm,4 @2qp,8 6 @lv,6 @u7,6 8 -1 2 @1bs,6 1l @24m,o @w,8 2u @1w,7 @50,4 @17d,5 @mw,5 @w,a 46 @189,4 @14e,7 @15q,v \
      @1e,7 6o 1 1 g 0 d @1e,7 b @1qz,8 @ob,g 1l 23 e @1xv,l c @1s,4 h @1s,9 @a8,7 @1q,h r 6 1 @v,3 @49,5 h o e @1q,4 2 8 @28x,m 4 -1 7 8 a 1l @2a5,4 \
      @2w6,6 @2a5,t 2 1l s @2h,15 3 -1 4 a d7 15 @3b7,b @wq,g 6 -1 3 5 8 a e d7 12 @1eo,a @3ex,n d7 x @1z,r 1 1 d7 x d 1 @1f4,8 @zk,j d7 y @2p,r 1 3 \
      d7 11 @v,s e d7 17 @e8,9 n o 0 @a8,6 @xv,h d7 8p @fa,a @lh,8 @3cd,h"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block001
