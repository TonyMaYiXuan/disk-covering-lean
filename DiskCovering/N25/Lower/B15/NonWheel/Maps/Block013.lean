module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block013

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5534,
    "4g ck 7i d 1 n 0 0 k j i h g 0 o a 1 2 1 9 2 3 2 9 3 4 3 9 4 5 4 9 5 9 8 9 1 e ct 1j 0 @1,3 h i 6 7 7 m n 0 2 2 3 7 8 7 -1 1 3 a c d @r,7 3 4 \
      @r,6 1 7 8 1 5 cv 1j 9 1 0 0 6 i h 2 1 n m @1a,b b c e @r,7 4 3 @r,5 @1a,5 cw 7w 0 0 f g h i j k l m n o f 0 1 0 8 0 9 1 2 @3p,d 6 5 9 6 7 7 8 7 \
      9 8 @20,3 5 9 c d e cw 1h 2 @3c,4 0 0 l m n 0 0 2 @u,4 1 1 dw 1w 7 @j,4 @i,4 h i o 6 @1v,5 9 @1j,5 @1l,6 6 b d e dw 7h @10,8 2 h i o 4 @10,4 \
      @y,4 1 1 dy 5q @n,3 g h i 0 @3s,5 c @7d,9 @3i,7 6 @21,d a d e dy 81 2 @1b,5 @3m,5 o 8 @1c,6 3 @4o,8 9 1 1 eb 81 @61,5 0 0 8 @29,4 9 @61,9 @25,9 \
      @7p,4 4 b c e eb 1w 5 @5m,6 @3k,4 o 6 @22,5 @11,6 @32,5 4 9 b c e ed @25,8 @4e,5 a @25,a 5 6 @4c,9 @18,4 8 b c e 49 6h 0 0 f 0 @9e,8 c @16,4 2 3 \
      @98,6 @5o,c 9 -1 2 3 5 7 9 b d e 49 36 0 0 g 0 0 0 @1d,5 0 5 1 7 @15,4 @5l,4 @z,b 6y 1 1 g 0 n m l k j 4 h o b @4k,4 @be,a @7w,a 2 @1a,7 n @5t,4 \
      4 @28,6 0 4 @27,8 1 3 4c 6r @4b,5 @5j,7 9 @4b,5 @1x,d @36,6 8 a c e 4c g 2 1 0 @36,7 @1w,e 1k @i5,5 4 @1w,5 0 3 @n,7 5 5q 1n 1 1 @eq,5 k 0 i h \
      @hi,4 3 5 @40,3 @5,3 9 b e 5q 74 c 0 l @jm,5 j k l o @kh,e @3h,4 @56,4 @16,7 1m @1y,8 j i h 0 @f3,4 4 3 4 4 @22,a a0 1m c @hk,6 @22,4 0 @s,5 4 6 \
      5 6 @ak,3 4 5 8 a @w,3 1n @w,8 0 @w,3 2 3 5 @s,b gr 78 0 0 n 1 0 i j @hr,4 o 6 @3m,5 @8q,7 7 -1 4 6 a b d e h5 2s @2l,7 @gm,5 @2n,4 @66,5 @v,4 7 \
      b c @v,3 3 @4e,4 n m @4f,4 @3i,6 5 @v,b 18 22 3 @cm,9 0 0 5 @4b,6 @1s,4 @5b,3 4 7 @2o,4 18 6a @ez,c e 0 7 @f1,c @cv,f @1g,c n @gf,a @1a,n @1c,b \
      1q @76,6 0 k @o6,5 @4h,4 @s,9 3l @8v,m @dy,3 @83,5 @x,3 74 1 1 h @lp,4 @ao,4 @bu,k @17,b k e @cz,8 c 0 @bv,4 @7j,5 6 1 d 3l 1n 6 @2t,6 @52,4 \
      @ei,4 2 @jt,4 @1i,8 6l 1 1 f @gn,6 i 3 o a 0 @v9,j 1 2 @11,4 @ku,7 @11,4 1 @11,l 3x 6k @4r,4 @11,6 h o b @xd,m @3d,5 @6z,5 3x 1n @cc,5 0 0 l 0 j \
      i 0 2 @d7,4 @t,b l @hj,4 c @23,5 @5o,d 4j 2w 4 @1i,4 g @2v,5 @pn,h 6 @mh,4 4j 2h 4 @a6,5 @dy,4 @j7,4 8 @x,h 45 @2l,4 @1u,6 h o a 2 @cd,j @19,b \
      7p b @11e,6 @qm,4 o 8 @ah,a @yf,7 3 5g 1z @ma,5 m l 0 0 i h @12d,8 @xa,8 2 3 5 @xa,4 6r 1l @eb,8 @jr,5 5 6 5 7 @43,6 1 @un,7 6r d @ed,8 m n o 0 \
      a @eg,5 @43,h @19,9 7p 6 1 @8k,4 @5f,5 o @9x,6 @tx,f @17,9 14 8 1 k j 0 @cc,5 0 0 5 1 @tz,9 6 -1 3 @x,4 6r 3 2 @3b,8 @ma,4 @9y,6 @18d,6 6r @xg,o \
      6r z @2c,n 1 5 6r 12 4 1 @p,6 @x,3 @r,d e 83 22 @1f7,6 @ko,4 @r,3 @uh,8 @sv,6 7 @sv,4 83 1q 6 @ep,6 n 0 l k 0 2 5 6 6 @mg,3 @s,9 @uf,l @s,5 aa \
      @g9,k 1 @g9,7 aa 74 e 0 @5l,4 @ly,5 o 8 @yu,f 9 1 d 0 @m4,4 @r1,7 0 0 6 @h6,8 @va,6 1 2 @85,4 0 @1eq,4 @z,o @y,5 e 0 10 a 1 @j1,6 n m @z,f 1 5 \
      5j 21 @f6,7 @x,5 @t,7 @wb,6 @11k,6 b c e 5j 2o @10,8 @14e,4 @kx,4 @1r,5 @w,a 3f @w,3 n @nx,8 d @nx,i @fb,8 @42,3 @1e,5 5j 3v @51,4 @x2,8 @1d,t \
      @2q,6 9t 2m @11o,7 @93,5 @12j,9 @14e,5 @jo,4 9t 27 @ap,9 m d 0 @4g,7 1 e al 2p @jf,5 @143,6 @n,3 @1j,5 @1h,5 6 a c e al 1t @u,7 @1i,4 @1h,8 @u,a \
      3d 3 @yl,4 @5y,6 @4k,s @1e,9 g 1p @f8,8 @8a,4 @nd,9 @1gp,6 c d e g 38 @1iy,6 @o9,7 1 7 @168,9 @w,7 4o @sb,9 @93,u @1e,9 j 1i @1xs,5 @2a,4 b n 0 \
      1 5 6 1 a j 3x @jv,a n o a @1fi,j @u8,4 5 7 9 @1zk,4 z 1u @xd,5 @lw,7 5 @1o3,5 @50,9 6 8 a @y,3 75 @1ac,4 @sd,8 @1pb,5 @1a8,n @1c,7 88 @3i,4 \
      @pm,7 o 9 @xr,i 1 5 11 37 @mn,5 @212,6 0 5 1 3 @i9,8 @48,4 6 @16g,5 11 70 c 0 @1up,5 @z,4 @1y7,b @14i,e @5l,5 @1d,7 a @5l,6 @13p,4 0 0 2 @13j,6 \
      19 @b4,p 4 @8u,5 19 76 @64,c @ne,4 @66,q @1e,a n @1e,9 b @1gc,r @1a,5 @ds,p @w,6 1c @ce,i 1c 3y @ce,10 4 @ce,6 1h 1h @14p,8 9 @2by,6 @1iy,7 c e \
      1h 1g 7 @6y,6 0 n m 9 @q,4 1 8 1u 2e @lm,7 @3x,5 6 @aa,6 @7l,a 6 @41,4 1u 79 @7l,17 @1e,9 @7l,11 @1a,5 1x @2gv,6 i j 7 7 @6p,4 3 4 1 a 1x 40 \
      @6p,11 6 @6p,5 24 @2hd,5 j i @2hd,6 2 3 4 @58,5 @ea,4 c @s,7 6 5 @2i5,a 4 2t 25 @6r,u 7 a d e 2t 7i @kg,14 @1c,6 2v 82 c @1gx,5 @1e,5 @1cv,7 \
      @1ms,h 6 @15q,5 35 6e @63,6 7 @1zz,4 @1h8,a @1nt,a 9 a c e 35 28 b @191,5 @2ho,5 @1rz,b @t,6 @27x,6 i @2hh,5 0 3 2 3 @14j,5 7 3n 82 a @2gw,5 \
      @8n,5 @1vb,g @4y,4 @1tt,6 @108,4 3s @3o,10 40 1w @23t,8 0 j i @25n,e @11,7 b @11,3 29 @1wo,6 @1q0,4 i @3w,4 2 8 @1pz,5 @v,8 @2x,9 a m n o @1fm,4 \
      @2q6,7 1 9 40 7h @2n,8 8 j i l @14s,6 8 7 8 @p,f o @p,4 9 7 8 8 9 1 9 47 1h @2c8,8 7 i h 0 1 2 3 @an,4 5 6 9 b e 47 1g 9 @l0,7 @2z,4 @q,3 1 8 4b \
      6j @2m9,18 a c e 4b 6c @2la,c @30l,5 @dr,j 3 @18,6 0 @2jc,n 4b 81 6 1 j 4 h 0 0 d @s,3 o 7 @yw,8 @1uj,6 1 5 4f 82 4 1 @1zx,4 @1g8,5 @bn,4 @41,f \
      @1xg,7 @2r,4 4l 37 @20l,v b e 4l a @3q,4 @294,5 4 @ym,8 3 4x 25 @1ix,h 3 @14y,5 @1i1,6 @2k,5 4x 7i @6j,4 @10,7 @11k,8 @kg,h @6n,5 @1c,9 h @1c,9 \
      @27a,j @1a,d 53 1u @1rs,6 @155,7 @3m,a @y,5 @55,4 53 75 @3k,16 @1c,8 @3k,12 @1a,5 88 @1o7,4 @2a1,7 @9x,a @1tt,b b 6a 7c @29,c @mj,7 @bv,c @28c,a \
      6g 1s @1r9,l @x,4 4 @x,6 5o 5 @2pc,6 @35m,5 @3gd,6 @4b,f @19,b 1j @26,4 d m l 9 8 5 h 0 1 6 7 1 6 6g 43 @2ca,11 @1s,7 14 9 @ro,4 g h 5 j k \
      @23x,4 2 @ew,8 1 4 6h @2j,i 6h 40 @2j,13 7 a c e 6i 1i @1s,5 @306,4 @1s,4 4 5 1 6 6i 3y @1s,14 9 c e 6j @1s,i 6j 3x @1s,15 b e 6l 2e @jd,t 4 \
      @4k,4 6l 79 @eh,13 @1a,9 @h3,a d 1 2 1 3 @h5,q @1e,5 6m 1p a @uf,8 j k @2pv,6 @3o,4 @w,6 9 @w,3 38 @2a,5 @38a,8 @1pg,8 @w,a 76 @4g,15 @26,7 f \
      @26,a @11a,4 @26,d 6n @3y,t b e 6n @3y,t @w,6 @2o,q @w,3 4o @pz,9 @29b,u @1e,9 6s 1l @26z,6 @kw,6 @2du,9 @2po,8 c e 6s @34f,4 @2s4,12 @19,3 \
      @4d,5 @19,b @3g,i @19,b g @3zh,4 @2ra,8 @2r8,b 6s m @13g,n 82 @2pq,o @2ne,4 @2o6,4 d e 82 1g @1zf,7 @tq,4 @1uz,5 d 8d @42d,9 b @2x,4 1 1 8d \
      @1pa,i 8d 56 @1pa,z 1 @1pa,7"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block013
