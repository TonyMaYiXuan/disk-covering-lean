module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block010

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5412,
    "4g 32 65 1 1 h 0 n m l k j i 3 o b 2 9 3 4 3 9 4 5 4 9 5 6 5 9 6 7 6 9 7 8 7 9 1 2 32 6c 0 0 n 0 h i j k l c d o 9 2 3 @13,d 9 8 9 1 e 32 6j \
      @22,4 d @22,5 h o a 2 3 @24,g 7 9 1 e 3t 1z 0 @1,4 i j 0 0 m n o 6 @x,5 @2r,5 8 9 8 -1 2 4 5 7 b d e 3t 6s @43,6 0 0 @43,4 6 @1z,7 @3t,7 6z 1l d \
      @1u,5 0 j k l m 0 4 4 5 4 6 5 6 6 7 8 -1 1 5 7 9 b c e 6z g 2 @t,7 n @8,3 @w,3 @u,4 7 8 1 1 6z 2w @3e,7 @r,3 d 0 4 3 5 @r,6 1 e 7u 1o @29,6 0 \
      @1g,5 4 5 6 5 7 @1e,4 @2a,3 4 7 9 a d e 7u 2v @1l,6 @w,7 3 @2a,7 @w,a 53 @v,4 @7v,5 m n o d @6w,i @90,6 @69,4 @1e,7 a6 @79,s 1 @79,6 dx 1z 7 \
      @10,4 @5i,4 h i o 6 @2e,5 @10,a 3 5 6 b c e a h 2 1 0 @cc,7 0 0 5 3 @6m,9 5 -1 7 8 a c a 6z @v,4 @w,7 o 9 @v,4 @43,f -1 3 5 @15,4 e a 1l 6 @16,4 \
      @18,6 @77,4 @y,3 8 @6b,4 @w,8 @8r,c 0 4 @2x,8 1 e a g @3m,9 4 @a6,c 3 t @1f,6 0 7 @aw,5 2 @l,5 6 t 4k 1 @1a,6 0 @f6,e @84,b 9 -1 2 5 6 8 9 b d e \
      u 1u @dk,a n 0 @by,5 @bd,8 @z,3 @y,5 72 0 0 f @47,7 n o c 0 8 0 @ah,m @1c,9 88 1 0 0 h @29,7 o 9 2 9 @2c,5 @3h,b 1 e 15 68 @2b,4 h i j 8 @2b,4 a \
      @2b,4 @kr,7 @27,f a c e 15 1h @6c,7 @1b,4 0 2 @14,4 1 9 15 62 8 0 0 l m 0 0 g @m,3 o a 1 2 1 9 @6f,f @6b,6 7 @1u,5 49 1 1 f @7k,9 b @30,4 @7m,n \
      @1b,5 16 1p @l7,f @7m,6 @41,5 7 @w,4 38 4 1 i @fp,5 l k j @ki,a @w,a 42 @an,7 @pt,5 @ix,t @1e,7 1o 1p @1e,4 @m3,4 j i h 0 4 2 3 2 @e4,5 @43,3 4 \
      7 8 @oe,4 1o 1h c @43,6 i j k a 0 2 @t,4 1 b 1o 4c @2w,6 @1i,5 @sp,f @5x,a @1u,8 r 6 1 @2l,4 n m a k o l @45,c 6 @47,4 @i1,4 @47,4 8 9 3 @k4,3 \
      1p @40,m @u2,4 7 8 9 c e 1p 38 6 1 j @js,a @t7,6 @fm,5 @w,7 1p @rv,f @ko,8 @w,8 3z @qz,15 @1e,7 2j 1l @ed,a k @42,e @jr,4 e 2j 2r c 0 m @v,8 \
      @w,4 @n0,5 @b8,4 @w,7 47 @36,17 @1e,6 28 @oj,5 0 l k 0 0 3 0 2 5 6 6 8 1 4 2j 2w @aw,5 @hh,4 k a 0 4 1 3 @2x,6 1 b 2j 6i c 0 l @p,7 l @i8,8 \
      @14s,e 1 e 2j 66 @16s,11 2j 8z 1 1 @3d,6 @d4,4 @j1,b @16s,a 2l 1w @yi,p @dv,4 6 7 @p4,4 2l 7h @11,8 a m n o 4 @11,4 @2p,5 9 2l v 0 0 1 @ot,7 f 0 \
      8 0 2 0 3 0 7 0 8 @4x,4 @cn,4 7 @1u,4 @1s,4 @13,b o @v,4 @3s,6 @z,5 9 8 9 @13,9 24 @mn,4 @6y,4 0 0 c 0 4 1 2 @7q,6 1 b 3b 1k @ac,6 0 k a m n \
      @qh,4 @ea,6 5 7 8 c e 3b 1k @jg,8 6 i h @s,a @iz,5 3c @fy,m @61,4 5 @el,5 3c 6d @u6,6 6 @ct,5 b @58,4 @r8,7 @96,b @2z,5 @1a,5 1h 4 @jx,6 m l k 6 \
      @cp,5 7 1 5 3c 4c @4c,8 @w1,5 @1p,g @95,8 @34,7 r a 0 @3v,4 @36,4 o j @fx,4 4 @7f,4 @n0,b @1f,7 3 -1 8 9 3j 1v @151,a n 0 6 @13,6 @m8,a 5 8 a d \
      e 3j 1v 3 @182,a @10,6 @12u,b @10,7 6m 1 1 g @ue,a @gi,j @10p,a @1e,a @gv,8 h o c @kk,p @1c,9 6t @93,4 3 @15k,w 1 2 4d @17n,o @83,3 3 @16c,6 4d \
      6w @z8,c b @4q,8 @9e,h @1b,8 @1ml,4 0 4 @1mn,7 @1cg,b 4g 6l @17d,7 @d7,7 @6s,9 @22,c @20,6 8 b d e 4g 29 @4a,8 @1j6,4 3 @s3,4 @46,8 @v,4 4o 82 4 \
      1 i h @e3,5 8 j k 6 @24,5 @59,7 @3w,7 a c e 4o 1h @1j3,5 0 0 l 8 @1gd,4 1 3 4o @19t,9 4 j 8 @h,3 9 4o 5x @1z,4 g @1z,4 0 j o 9 @az,5 @19n,d a \
      @25,5 @18d,5 4o 48 @1h8,9 h h o 7 2 @19g,d @14,b 4p @19h,m @47,6 @178,4 4p @47,9 @1kk,4 2 @x,4 1 3 4p 41 @9z,9 0 @16b,4 @xt,j @1u,a 7p 22 3 \
      @1wj,b 5 @i0,c 1 4 7 a b d e 7p 1q @oa,8 @8v,4 2 @8t,4 @s,a 1g 9 @3k,6 @pz,5 1 @1y3,4 7p 50 @11h,15 @1x,7 84 32 @t8,8 k @3n,4 1 2 @1cr,a @y,3 \
      @ry,5 84 @1cr,k 84 62 a @1w4,8 j k @1cr,o @1u,8 85 @2t,o @3r,5 @qp,4 85 @1bk,o @w,8 @1bk,o @w,7 8x 24 @1a3,9 0 @w,3 @5h,c @1tx,6 8x 7g @3m,8 l 0 \
      0 @1ov,c @16n,a @19,b 2i @gw,6 g @6r,4 0 3 1 @18j,6 e 8x 65 e 0 n @1x,7 c o b @5j,5 @9s,e @16j,4 d 8z @16j,s 1 @16j,7 8z @16j,o 8z 28 @8c,5 \
      @1r,5 c 0 2 @3g,4 1 b 91 @1a,9 @d4,4 5 @15x,a @29,7 a d e 9n 14 b @b4,4 @12s,5 0 0 5 2 3 2 8 @90,6 6 @z,3 8 a c 9n z @w,n 1 e 9q 82 @1oa,4 @al,5 \
      a k l @101,7 @15f,8 @29y,4 8 b c e 9q @145,9 a k 6 0 0 1 5 9q @ev,9 6 k a @h,3 b 9q 5x @1q9,6 @185,5 @1ee,7 @ep,d a @25,6 @eq,4 9r @18i,o @y,6 \
      @x,3 @178,k a8 21 @13q,r @1m,4 a d e a8 2o @10,8 0 j i @2aq,5 @ga,9 @w,5 ao 1p @2ci,f @10p,8 1 3 5 7 9 c @x,3 b @u,4 @ze,j ao 1h @104,5 @252,4 \
      @2bu,9 1 b0 @12y,q @2ho,4 @dn,4 b0 @11n,o b0 m @6c,5 @tp,6 @p,b 1 b0 @2ao,y b1 @120,m @38,4 @120,4 b1 2 @2hb,n @p,3 @4u,9 @38,d bm 32 3 0 4 5 \
      @wc,b @9m,b 3 6 @7t,4 bm @74,k c6 28 @op,5 @3s,4 0 @1mr,4 @ol,6 3 @nc,6 c6 21 @nc,7 @pl,5 5 @1o9,8 @ng,4 c6 7k 0 1 0 n c @10n,5 g o 8 @14i,6 \
      @nc,8 @2qi,6 @1yd,5 c6 6q 0 1 f 0 @14,4 i h g o c 0 1 0 9 @oo,k 1 d @15,4 g @15,9 b @2gg,d @13,b c7 23 @1sc,n c7 81 @1mr,6 @2it,5 o @1uz,5 \
      @2gv,a 8 9 1 9 ce 21 @73,5 @82,7 @81,b 1 1 cl 1p 0 @gk,6 @3g,4 @2d,a @7d,5 @2t3,5 cl 7u @vy,9 @13s,4 @4d,e @36c,7 @td,8 @1f,8 1h @i0,5 @40,5 9 \
      @2mt,7 a cl 7s 0 1 f n m l 9 @8m,5 @7i,4 2 @1lh,4 1 2 @1c6,e 7 @1y,5 c e dl 2h @26l,9 0 l @48,4 @am,5 6 @ks,6 @16m,4 dl 23 @5w,4 @105,6 @2xb,5 \
      @2ln,6 1 1 dl 83 c @go,4 @27i,7 @4x,h @18p,c @23,8 6n @2cg,5 @1e,7 c @ao,l @3cp,5 dl 88 @e2,4 @1f9,4 i h 2 @27x,b @e4,9 @3i,3 @24,3 @2b0,a @cs,o \
      e e7 @b6,q e7 @tm,b 5 @r,d 4 fi 85 0 0 f g h @z4,4 m n o 9 0 1 @8y,7 @388,a -1 1 2 5 @5v,4 fi @1gh,i ft 71 9 1 @2iu,5 @1yx,4 f 6 @ap,5 7 0 8 1 2 \
      @2ad,6 @1i,4 ft @1i,j 7h 8 @j,4 @1h,5 9 o @aw,4 @165,6 a ft 3a 9 1 0 k j h @q,5 @1au,7 4 @lk,7 @cs,9 @2f,7 4t 9 1 0 f @gx,5 n m @1vc,4 @30y,e \
      @1jr,9 @1a,6 72 2t @1iq,8 @25g,7 @2ys,8 @r4,5 5 @1r5,5 72 0 @sr,n 14 22 @1in,f @qf,8 @2z3,5 @13y,4 14 1q @13y,8 0 k j @1rv,5 @319,6 @s,5 2b @s,6 \
      @yf,6 @3b,7 @2u5,7 @1q,8 @1xb,8 @tz,4 @tw,5 @s,a 71 @33v,6 @1q,5 o a @23p,k @18,9 25 2p 5 @2y,7 @3q,4 @zo,7 @2sf,6 c d e 25 1t @u,7 @h7,4 @u,5 6 \
      6 @u,b 35 @24n,8 @y,4 5 @nc,4 @6c,6 7 -1 @x,7 4n @36s,16 @1e,6 2g 2l @ac,8 @mz,4 @3ks,6 @41,9 9 @w,3 2a @b8,9 @1pg,4 @3lo,7 @w,b 6r @2fk,5 \
      @34k,6 @24l,7 @2fk,a @2yi,a @16,6 h @16,9 @2rc,9 @14,h 2z 6c @2b0,c @2f4,5 @2hu,k @1c,5 7 @1c,4 2m @5e,q @w,4"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block010
