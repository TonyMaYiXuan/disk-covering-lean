module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block008

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5054,
    "4g 69 1r 1 1 g 0 @1,4 j i h 0 4 1 2 1 3 2 3 3 4 8 -1 2 3 5 7 8 b e 69 70 1 1 h 0 0 m l k @w,3 o b 2 3 2 9 3 4 3 9 4 5 4 9 5 6 5 9 6 7 6 9 7 9 \
      @1a,9 7b 1u @23,5 0 j k l m n 0 5 4 5 5 6 5 7 6 7 7 8 8 -1 1 5 6 9 b d e 7b 72 0 0 f 0 0 i @y,5 o c 0 8 0 @28,i 8 @2a,4 @1c,8 m 4 1 0 0 0 n \
      @3l,4 0 0 4 @2a,4 @28,4 1 1 7b 88 @o,3 h @2y,7 o 9 2 9 @31,5 @1t,a 9 1 e 7l 1q @1o,5 0 0 m 0 k j 0 2 @x,3 7 @2g,5 8 9 c e 7l 2b @s,6 @2h,6 @4q,5 \
      6 7 6 8 @4q,7 @y,5 1x @y,3 h @7w,5 @y,3 3 1 2 2 4 4 5 @u,a 20 4 1 i 0 @u,a 3 3 @u,d 71 @u,4 @2m,7 o a @6a,6 @4f,e @18,a 1 @6a,n 7n 1p d @9a,a \
      @p,6 @99,4 @1l,5 7 a c e 7n 38 @2t,6 @bh,5 0 4 3 @5h,7 @w,a b @2h,o 4y @n,3 g h h @as,7 1 2 1 @8v,5 @aq,f @4i,6 @21,4 7x 1h @3s,6 0 k 9 m n 0 1 \
      @84,5 4 7 a b @q,3 1g 7 @9u,6 0 n m 9 @q,4 1 8 7z 1o 6 @j,6 @3c,4 0 4 @9j,b 4 7 8 b c e 8i 1j @t,4 3 i j 7 7 m n 0 2 3 @m,3 @s,3 6 8 a c d @s,8 \
      5 6 @s,5 @27,4 4 8v 24 @j,4 h i j k 0 0 n 0 4 2 3 2 4 @a2,7 4 6 8 9 d e 8v 2a @31,5 @gg,4 @w,4 @s,4 5 6 6 @33,5 @w,6 2l @w,8 0 m @w,8 @i8,6 @w,7 \
      5a @2o,8 @7g,4 d @kg,l @7i,8 @1e,7 2i a @2b,5 g @2d,5 @e2,7 1 e 9b 81 a 0 @i3,4 @63,4 k o @1x,b @1v,6 @1t,5 6 7 @k3,4 9b 28 @d4,4 @1r,4 0 0 c 0 \
      2 @1t,4 1 b 9b 2m d @8n,4 k j @gl,5 @2e,a 7h @5b,7 0 a m n o 4 @2e,4 @3z,4 1 9 9b 1w @p,8 0 @p,3 6 @33,5 @4q,7 9 @4q,4 @2y,6 82 c @6u,4 @73,5 a \
      o 7 @44,9 @1w,6 b @2l,d f 4 0 3 0 @z,3 7 8 1 9 9o 85 6 1 j i @l8,5 l k o 9 @f5,5 @7t,5 @5u,7 9 a @2r,3 5 7 8 a b d e 9o 1g @ds,7 0 c l k 0 1 5 6 \
      1 d 9o 1g c @fl,7 6 k l @j,5 5 9o 1k 3 @i4,5 0 l k 6 i @j,5 1 9o 82 @2t,4 @l,4 c l k m 6 @2l,5 7 @ir,7 b 9o @56,9 6 k l j @t,e 7 a1 7h @25,6 \
      @rb,4 i o 5 @47,6 @9v,4 @6y,4 5 8 9 b c e @z,d l @z,6 6 @i0,4 @z,a a2 2n @z,7 @yj,4 0 @2r,6 6 @2r,6 @do,4 5 @po,4 a2 26 @10,h @k1,c @10,5 a3 1z \
      @ay,t 5 @ay,5 a5 14 b @5s,4 h i 6 8 l 0 @jr,5 8 @5o,6 a5 7l @p8,5 i j 8 @hs,4 b @a3,a @1y,4 @z,4 @ho,8 5 @p6,4 a5 7a @40,8 8 j i @cx,7 @12,9 1 9 \
      ag 1r 3 @14d,4 @g8,7 @ml,9 @3r,7 a c e ag 7m 0 0 f @32,4 @ku,5 e 0 1 @134,4 1 2 @l2,e @j5,6 @1h,b 37 b @r4,5 @1k,5 0 5 @1b,5 8 @p1,8 @z,5 ag 28 \
      @46,4 i 0 @px,4 0 @r8,4 @jf,4 ar 9 b 1 0 l k j 4 @dz,4 @132,5 6 1 3 ar 1h 2 @ey,6 l b @da,4 1 1 ar 1i @s3,5 0 0 k @i,4 @ex,4 a ar 7p @12x,7 b \
      @119,4 8 @wv,f 9 1 c as 1o @wg,8 @oh,4 4 @19g,8 @4y,3 3 @3z,4 d e as @13s,5 4 @17g,6 @ze,b 3 as i @3j,4 @o,7 @p,b 1 as 7y @38,6 @14h,7 @103,g \
      @mo,5 e az @s9,6 0 7 @1r,5 2 @1m,5 6 az a @5u,6 @2b,6 @l,6 1 az 28 2 1 @6v,4 m @dp,4 @l,7 3 az 7a @10t,5 @2u,6 o 7 @2s,6 @v5,8 @59,5 6 8 9 b d \
      b4 1p @11d,f @1fm,9 3 7 9 c d e b4 @8z,9 @3q,a 1 b4 5g @g7,6 @7n,5 @15f,7 @d1,4 @xx,i @1x,6 bp 87 b 1 @1jo,6 0 0 n @1jr,k @44,8 6 9 @13t,4 bp \
      @c7,g bp @14a,5 h @152,4 @i,3 2 @1mb,4 1 a c4 28 @l,5 @ef,5 @l,4 @f7,6 3 @112,5 c4 21 @112,7 @g5,8 @1ns,6 @fd,4 c4 2k @2l,5 @14y,6 0 3 @14x,6 1 \
      1 c4 2s @n,7 @sp,5 @n,4 @6i,5 c8 23 @11a,5 h @og,5 @1pt,a @4s,5 7 @rc,4 c8 7q @nm,c @cr,6 @xp,6 @nk,c 3 6 @18,4 cg 2n @x6,5 @lu,6 0 6 @kb,4 3 \
      @1ft,7 @29,6 @yq,4 cg 26 @11,f @57,8 @11,c ch @16n,8 @12,4 o a @20,5 @16p,f @4j,8 @19,3 @5g,b c @5g,a 1 b ch 25 @16u,8 @lc,4 @86,d co @c2,6 6 \
      @c2,5 j 8 @rg,8 @106,8 @5v,4 @bv,5 co @bv,g co @o2,i co 7s @15s,7 @13k,4 @fi,b @4z,6 6 @15w,6 8 9 7 -1 @nk,4 c d co 7y 6 1 0 @1b,5 b l k @pd,4 \
      @gr,b @vs,4 c cp @pd,w cq 1h @k4,8 @17p,7 @r,8 b e cq 1g e @1p,9 c @18g,6 d9 23 @gt,7 @1kk,e @1g,5 @ma,4 e d9 88 a @e5,4 @b7,6 @1b4,c @ab,6 \
      @q4,4 d9 7x @9u,8 @1fd,4 @ee,b @13y,a 1 9 dr 83 @19i,5 g h i 7 k l @131,b @c5,9 @13,4 @7a,4 @de,4 dr 7a @ef,8 @19,4 @qn,6 3 2 @wl,8 6 @24,b 9 l \
      @35,b @236,c 8 ds 1w 7 @1w,4 @fc,6 o 6 @x,6 @t,6 a @sh,9 e ds 7h @12,8 2 h i o @74,4 @1ip,6 1 @p,d f 4 0 2 0 7 2 3 @lx,4 e4 80 @15k,7 @18m,6 \
      @15k,a @6o,4 @v7,c 4 6 7 b c e e4 @mb,6 5 @1b,6 @12a,8 @m7,i e4 84 5 0 @2c,6 0 g h f 8 0 1 0 3 0 @e7,5 @20,4 7 8 1 e e4 1w 5 @wa,6 @27,4 o @m3,4 \
      @yb,8 @5s,5 @1on,5 @1z,f @33,7 @4a,7 @m0,4 @1z,3 80 0 1 f @1cl,5 5 h g i @2w,c @13z,6 9 e8 84 5 1 @ht,5 @13z,8 @o0,8 @x9,c @33,4 @bt,4 e8 7h \
      @bt,7 @ur,4 o @n9,4 @15,7 @43,7 @10,h i @o9,5 @s7,6 @10,b ex @13d,p 2 @11g,5 ex @13d,k ez 82 @ay,4 @jy,5 b n m 6 0 1 0 7 0 8 @2bd,9 2 @lq,5 ez \
      @pv,g ez 1h 9 @2y,6 @o3,4 @h,3 a ez 5x @cw,5 @1y,4 0 n o 9 @cu,6 @9o,4 @ok,8 @cs,3 @24,4 c d e f6 32 3 0 4 5 @1cj,8 @2nn,e 2 6 @4o,4 f6 @4o,k f8 \
      @3o,g f8 @3o,g fa 1t 5 @h,5 @tg,4 j @13r,8 @2d,5 8 c d e fa 2p @u,7 @2n0,5 @13y,7 @u,a 1j b @u,3 k j 5 4 3 0 n 0 1 4 5 1 1 fa 5z @a8,9 @2gl,v \
      @1v,6 fd 60 @1c,8 @1uf,4 @73,7 @24e,a @16,8 9 @16,3 @18g,m fd 30 @2aw,l fd 2k @n,7 @2j,5 @2qf,7 @n,3 @19q,m fg 21 @2k,8 @n,4 @9q,b 1 1 fh @8h,b \
      m @2i5,4 7 -1 2 5 @b6,4 fh 1g @9n,7 @23,5 @p,3 1 1 fj 86 @1vc,c f @1vc,m @ju,8 @61,4 5 @c9,4 fj @c9,k fr @sk,9 g h i @ke,4 @tb,8 @1j,5 6 b d e \
      fu @1j,k fu 62 @6s,6 @1lt,6 @1r5,7 @aj,i 4 @3c,4 gp 1p @5c,7 @15b,8 @25u,6 7 -1 4 7 @25t,4 gp 38 6 1 j @e4,6 @m0,4 @27p,8 @v,8 hi 1x @2y,7 @4l,5 \
      3 1 2 1 @1o,5 3 6 @no,4 hi 20 @35r,4 @t,9 0 2 0 @t,c 1x 9 1 @ge,4 @gn,6 @as,7 @1m,a 9 1 l 0 @t,a @38,7 @t,6 hj @lh,o @x,4 @5v,4 ho 32 0 0 1 2 \
      @1j6,6 @x,3 @1k7,a @x,5 a b e hz 3r @52,5 @bm,8 @18z,g @8a,e @1h,4 @11k,4 1k 6o @3el,4 @2e6,6 h @1fs,8 @2li,8 @3bh,c 2 4 7 8 a d e 1k 1m @uq,n \
      @w,8 1n @w,8 0 @w,3 2 @oh,6 @s,8 @30,3 h @30,9 @1wy,7 @2y,p 3v 21 @2ih,j @32,a 5 7 @10,4 2o @10,8 0 @2em,4 3 4 @9g,6 @w,a 6f @bw,5 @2el,9 7 \
      @j9,4 @1qx,c @3c,e @1g,9 @2jr,4 @rq,7 @1a,n @1c,a o 1n @h7,8 @1cm,5 @ud,6 @7,3 8 b @s,3 1m @hz,l @w,a 74 4 @i0,5 @179,6 @2u,m @16,7 28 @1no,4 \
      @23d,6 c @23d,6 1 d 17 34 @2l,5 i j @mg,5 @73,d @1hi,5 17 1r 7 1 @2j4,5 @82,5 @bx,d @w,6 4l 1 @2ck,4 @s,3 0 i h o @1w1,4 @1kd,d @14,a @2do,b 3 \
      @pb,7 4 17 7p @k,3 h i @pw,6 f 7 0 2 @r,3 7 0 8 2 3 @j9,6 @1n,6 43 1l @bl,5 @32d,4 @bl,7 @2w2,5 9 @8t,5 @2j,4"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block008
