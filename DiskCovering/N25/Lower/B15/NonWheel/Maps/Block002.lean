module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block002

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5713,
    "4g d7 1e 0 0 g h i 0 k l m 0 o 0 a 1 2 1 9 2 3 2 9 3 9 5 6 5 9 6 7 6 9 7 9 1 e d7 1f @11,a j o c @11,7 4 2 9 3 4 4 5 4 6 5 6 @15,k o f c 0 1 0 2 \
      0 6 0 7 1 2 @2c,e @15,3 8o 0 0 g @16,7 n @2a,9 @3b,c 8 7 9 8 9 1 5 d7 97 0 @2b,9 @15,s -1 d7 98 @15,12 3 d7 99 @15,12 a d7 9a @15,12 c fw 1i b 1 \
      0 0 8 0 0 h g 0 n 0 1 1 2 1 1 fw 63 @1o,5 0 j @1o,b 9 4 5 4 @1o,f 8 -1 1 2 4 8 c d e 2a 2q 0 @1,4 i @1c,5 0 6 @9k,a 7 8 8 -1 2 4 6 8 a c e 2a 1y \
      @10,f 3 5 4 5 @10,h 3 1 0 0 0 n m l k j i @20,6 @bi,5 8 @10,d 1 @10,4 @z,5 h 0 6 2 3 @12,6 5 7 6 7 @10,b d @30,4 h @31,5 @10,4 2 4 @24,8 @10,a \
      44 @z,a n o d @7w,5 4 3 @6e,l @1e,8 14 9 0 l m @9g,4 j k 0 @ev,4 1 7 @3i,8 6 7 7 @12,6 e 2a 1b 7 1 j i @5g,6 0 o b @2b,m 1 4 2a 1b @24,5 @3k,5 0 \
      o b @3i,l 9 1 c 2a 1b b 0 m n @8m,6 @26,q e 2a 18 @26,4 n @26,7 c @46,4 @15,l a 2a 1d @15,12 c 2a 18 @5j,4 h @5j,7 c @7y,o 1 6 2a 1b 5 1 i h \
      @b4,6 @5l,q 2 2a 1d @28,12 4 2a z @9x,r @48,3 1f @20,9 0 f o c 0 2 0 3 0 7 0 8 @5l,7 @20,a 8 2a 16 @35,a f o g @15,8 0 9 @6s,m @5l,3 16 @7v,a \
      @1d,10 a 2a 1a @1d,g 6 @1d,8 @65,k @58,3 1c @43,1a 4 2a 1c @43,1a c 8f 2c @p4,h @m2,6 @n4,4 1 4 6 9 a c e 8f 2u @10,7 @2j,5 @m0,4 @p0,7 @w,8 23 \
      @nz,4 @hd,5 @1,3 @w,3 @q0,6 1 e 8f 6o 3 1 h @pp,8 @dm,8 @2p,5 @fu,c 1 @13,4 @lc,7 j i o a @4p,6 @11,g hf 3i @wt,6 @ot,6 f @wt,9 @i6,l 7 -1 3 7 9 \
      b c e ia 3v @1h,1a 5 8 b c e 41 2z @ur,h @wr,c 5 7 9 d e 41 2i @10,7 0 @10,4 @tn,6 @w,d 27 @w,6 0 @1w,5 @uj,8 @w,b 6g 0 0 f @uj,a @bo,q @1e,d \
      @d4,6 @1e,4 b @18,l @vt,5 @1a,6 31 a @c4,5 @lx,6 5 1 2 1 3 @lw,6 1 e 74 1h @q,5 0 0 k 9 m n 0 1 @co,5 5 7 a b c e 74 1g 7 @51,4 @60,5 9 @q,4 1 8 \
      8u 14 @um,5 @1y,4 a 0 0 5 2 3 2 8 @1y,4 7 8 6 @e5,4 8 c 8u 7h 2 @1c,4 j k @12,4 o @8a,4 @3s,5 1 1 8u 7h @81,a 5 @p,b 4 8u 24 @11h,8 0 0 d 0 4 \
      @12h,8 1 e 8u 2i @4z,7 @ga,4 0 3 1 @4v,7 @2q,d l @b0,5 @15p,4 @2q,f @p,b 4 8u z @50,n 1 e di 15 8 @nk,4 g @1i,4 @r,3 @1if,4 @r,3 7 7 8 4 @e4,3 d \
      di x @u,n 1 7 di x a @2c,4 @9b,4 @r,f b di 5p @a0,9 @1fa,d @bj,8 @1dm,a 3 5 7 b d e di 8p 8 @1al,4 @25,6 o @1oh,a @we,5 @ku,8 di 8s 8 0 @oe,5 \
      @11,5 @2d,e @lz,c 7 8m 7d @1as,c @11p,f @j7,4 @3g,7 4 6 8 b d e 8m 21 @9v,5 5 @ry,6 5 @k9,a 1 4 8m 2f @a0,7 @q,4 @r,4 @1fr,8 1 1 8m 28 5 @fj,4 \
      @193,5 3 0 2 @kp,4 @1c,3 8z 3 1 0 @8b,5 @qd,4 9 1 @6p,h 1 1 9e 2f @nd,r 1 4 6 7 9 c e 9e 7k @8u,c @7i,7 @16,5 @8q,c @18,7 28 0 1 0 0 @35,4 0 0 2 \
      0 2 @oj,4 @2t,3 28 @1ix,4 @fp,4 0 0 b 0 2 @fr,4 1 c 9e 2m @ye,8 0 m d 0 @171,6 7 1 e 9e 21 5 @kh,5 @42,5 @6c,e 9e 2m d @r,4 @4p,4 g 0 @hq,a 38 \
      1m 6 @lv,6 @1ae,5 4 @10b,8 9 @o8,5 8 a d e 38 6o 1 1 @140,6 6 i h j 8 @jz,4 @6e,4 4 7 @tt,a @14,6 4i @1ok,4 @1y,5 i h o a @1ug,k @2d,b 88 @d0,4 \
      0 4 6 @b1,4 j 7 @2b,e 1 5 9s 2i @13k,p 5 9 b d e 9s 2z @15g,t @10,6 27 @10,6 @1yk,5 0 4 3 @1ug,9 @w,8 6x @14r,c @1ha,7 @1kn,j 1 @15,4 @14t,a \
      @1o0,o 1 bf 1n @95,8 0 l k 0 2 @zx,6 1 3 @6n,5 bf @9x,m @w,a 39 @w,3 i @w,9 @4s,8 @2d,3 5k @241,11 @21,a 74 2 @da,4 @6s,6 o 8 1 @4m,h br 7r \
      @180,c d @180,i @nm,b 3 @1do,5 if 3w @se,11 @198,4 @sd,4 1i 1m @131,8 @af,5 @23v,c 7 @pt,4 1i 1n @w,8 @oe,4 @ob,5 @s,a 6v 1 1 @oh,4 @24n,5 @4d,8 \
      @b9,k @1e,d @il,6 @1e,4 @cl,p @1c,a 23 e @13w,9 c @13w,b d 76 1o @272,5 @tb,6 0 @qw,9 @18a,5 @1f7,4 76 1o @ci,f @5z,8 @w,8 j 4 @sq,9 0 @1s,4 \
      @ci,8 76 82 6 1 j 4 @r,7 o 8 @9x,8 @2kv,a 76 82 d 0 n @3e,8 @x,8 @1dd,a 1 e 76 4u @2gp,8 @ap,4 9 @2gp,b @e6,a @3p,6 8n 2g @lz,j @4p,9 @10h,4 \
      @10,3 2d @u1,a @nv,6 @1js,7 @w,8 7j @yb,b @1pn,8 @50,e @18,a 23 3 @8i,8 0 2 @8l,a 1 1 8n 25 @1x,a 5 @13a,e 8n 6p @on,13 92 1k @14f,4 @sj,7 @yq,4 \
      @9c,6 92 7h @t7,a d o @1vv,4 9 @p,3 9 1 e 92 @1jd,9 8 l @1ed,9 @1g,4 @1jd,5 a c 92 @11j,k @26,d k @1y1,5 @pn,4 1 e ae 7a @7b,c @19u,n 5 @14k,4 \
      ae 24 @120,4 @16p,5 @1,3 @9d,5 @6m,4 @1v,3 2u @1kf,l ae @1uh,6 d @1uh,6 @14q,9 dn 2q @1qo,p dn 8a @r,3 @1ey,7 k @oy,q 1 -1 dn 8h @15,12 d dn 8i \
      @15,12 1 dn 8j @15,12 3 dn 8k @15,12 5 dn 8l @15,12 7 dn 8m @15,12 9 ej 23 c 1 @1co,5 @gn,4 @r8,4 @2an,6 @xt,4 4 @20a,4 ej 2c @1dl,8 h g @1qy,5 \
      @9m,a h8 @18o,q 7 -1 @17r,6 h8 @1aj,m @v,9 @19i,m @v,9 3e @12n,c @2an,x @1h,6 bo 7q @1h,c @6y,b @142,k b c e bo 28 @p3,5 @30c,5 @1me,4 @oz,5 gu \
      7a @63,b @jl,k @32,3 6 @32,4 gu 24 @1rw,5 @o6,6 @1b0,a 1 4 gu @6y,6 5 @6y,6 3 @6w,6 1 4 h0 @v9,q @2b,4 @t4,4 h0 @uc,y @17,9 @wf,m @v,9 @uh,q 1a \
      1l @19l,f @1g4,8 2 4 7 @60,4 1a 2u 8 @2ph,5 @2zc,6 @163,4 8 @w,e 4j @1ps,8 @19p,5 @3cc,u @1e,6 6x @19p,a 3 o b @33i,n 2 1a 8n e @2iw,5 @1is,6 \
      @1s9,l @11,3 8p @1ah,6 @11,s 7 1a 8q @22,y 9 1a 8r e 0 n f @11,8 b @31n,7 @13,g b 1a 8z c @2n3,6 @14,4 o @3yq,h @z,3 e 1a 8o e 0 n @3ry,z 4 1a \
      8s e @3t3,11 d 2h 2c @2uh,t 6 8 9 c e 2h 1l @zd,6 @1hy,6 @1hv,9 @w,a 2u @2vd,p @w,6 6o @2uh,4 3 @2e8,8 @2uf,4 @38p,j 2 2h 46 @2s,8 @3q3,11 @2h,4 \
      23 2 @24x,8 @m1,6 @28a,7 4 2h r a @3c5,18 4 -1 6 8 9 @1g,c n o e @i6,4 @18,h 8 @1ki,6 @1c,6 7e @1li,4 1 @4w,6 @3ks,o @c5,4 2h s @3x,19 3 -1 6 c \
      @1f,c @3w,v @1b,4"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block002
