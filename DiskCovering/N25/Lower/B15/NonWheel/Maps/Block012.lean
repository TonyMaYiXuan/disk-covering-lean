module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block012

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5462,
    "4g l 7g 1 0 0 h i j k l m 0 0 o a 2 3 2 9 3 4 3 9 4 5 5 6 5 9 6 7 6 9 7 9 8 -1 2 5 7 9 a c e l 6c 1 1 h 0 n m l k j 4 3 o 9 2 9 4 5 4 9 @14,9 8 7 \
      9 1 2 l 6j 0 0 f 0 3 @28,5 n o b 0 8 0 @27,g @13,6 65 0 0 n @3b,7 d o b 2 3 @11,6 @26,b 9 8 9 1 e y 1n 4 1 0 @1,4 m 0 k j 0 2 4 5 5 7 @3x,4 6 8 \
      b c e y 1m @s,8 l @s,3 4 4 5 4 6 5 6 6 @w,b 74 @3u,4 0 0 @3u,6 a @3u,4 @4v,g @18,a 2o a @24,4 j i @66,4 0 4 2 3 2 8 3 4 7 8 @w,9 51 2h 1 @w,4 \
      @2y,5 h @w,3 4 @5s,4 @30,5 3 6 8 a @w,4 4 @3u,4 @2y,4 @w,5 8 @u,4 @1s,5 @w,7 23 b 1 @v,3 @2o,4 0 d @2o,4 3 4 3 5 4 5 1 c 51 4g @1k,4 @7c,6 n o d \
      @am,a @4p,f @4r,4 @23,7 6n 1 1 g 0 d @3v,4 i h o c 1 2 1 9 @8u,k 1 e 51 88 1 1 0 n 0 b @15,6 @11,g @9r,4 c 51 6n @au,11 @37,4 h @37,9 b @4l,l 9 \
      1 e d3 1j @6d,7 4 3 0 n 0 2 3 4 4 5 1 1 dh 1s @l,4 @9m,5 f n 0 4 0 2 0 8 @2v,4 8 -1 1 3 5 7 c d e dh 35 b 1 @d9,4 @7u,4 n 0 5 @s,4 @di,4 @8s,4 \
      @y,8 5o 0 0 0 g h i j 0 0 @co,4 @6p,6 @3m,7 @7x,9 @18,8 @3n,5 8 @3n,7 1 3 4 @3l,3 58 @aj,8 g 0 @1r,g @5d,4 @1r,d 14 4 0 i j 0 m n 0 g h 0 0 5 1 \
      2 @3z,5 7 7 8 1 e dp 1k 0 1 0 0 c l @5m,4 g 0 3 @r,6 1 d dp 6s 9 0 k 0 c n @ck,5 o 7 @n2,b @8q,4 b dp 83 c @26,6 i j 9 l o b @3h,c @d7,c 3 5 7 a \
      b d e dp 6h b 0 l 0 n f @1b,5 o a 0 1 @j8,4 @2y,4 @6m,8 6 9 1 a dp 6g c 1 n 0 9 @5s,7 8 @7j,e 8 @x,4 @43,3 j @43,9 6 @t,d b e0 81 2 1 g 0 @s,3 \
      @cr,5 @1q,7 @7g,8 @x,3 1 e2 @x,8 @2q,4 o 7 @x,b @v,5 es 1v @oj,5 @j4,6 0 6 @bx,4 @on,6 7 8 9 -1 1 2 4 5 8 a d e es 1v 3 @dw,4 @tk,5 i @11,6 5 6 \
      5 7 @11,f 88 @d3,4 @22,7 o a 1 9 @24,5 @l2,d 7 -1 @17,7 6t @us,c c @us,a @vx,g es 6t 3 1 @g8,4 @3d,5 o c @6z,6 @ng,i @5j,3 @2a,3 n @x2,a @oj,m \
      @28,6 i @28,9 @13,o 1 f0 82 0 0 f g @sg,7 o 9 @c8,6 @vc,e 1 2 7 9 a d e fp @io,i fp 56 @io,10 2 @io,5 f 1q @am,5 0 0 k @gm,4 @k,3 @wz,6 @fx,5 f \
      2b @r,6 @be,6 5 @bc,a @y,a 71 @101,11 @18,6 1q 9 @125,6 @101,5 2 2 8 @20,b gy 2p 5 @s,5 @p,3 k j 0 3 @q7,6 @bw,3 6 8 c @t,3 1t @t,7 0 @10s,4 \
      @t,4 6 6 @t,a 35 @3m,4 @vk,4 @rx,5 @st,8 4 5 @x,9 3d @4j,5 @zz,8 @dm,o 8 @ez,4 @1d,6 57 @11c,13 @1d,8 h7 2m @jl,8 @8z,4 4 @vi,8 @v,4 7 9 @v,3 5c \
      @28,17 @1d,5 27 @ks,6 @6n,4 5 @6o,8 1 4 hp @84,m 3 @3o,5 hp @84,m @t,6 9 h @o1,b 0 5 @n1,6 @co,4 5 -1 @1hh,4 9 6z @ox,b o @kf,k @um,4 @1il,4 9 \
      1l b @eq,6 @18,4 @6i,4 @19u,4 5 6 @w,9 1r 1j @t,4 3 i j 7 7 @gd,4 @1dc,4 7 -1 2 6 a c d @r,8 5 6 @r,5 1 7 8 1 4 2c 2w c @k,4 @wr,4 k l 0 5 1 3 \
      @14a,7 6 9 -1 2 4 6 8 @ew,4 2c 2h c @5z,4 @158,5 n @1fp,8 4 5 @x,b 45 @9p,9 @kr,4 @9p,h 9 8 9 @19,b c e @33,8 c o 0 @m0,i 6 5 9 1 d 2c 6h c 0 m \
      @13,8 @128,8 @c1,e @1ay,4 2c 7p 5 1 0 @19e,4 c l k j o 8 @20,5 @3b,b @20,6 l @20,9 @31,7 @4c,e 1 e 2r 1w @9b,7 @1ah,5 6 @1a9,e 2 4 6 7 b d e 2r \
      2k @gv,l @w,a 30 @1w,8 @db,4 @w,4 @pw,8 @w,7 24 d @1da,9 c 0 4 1 2 @a1,6 1 b 6t @ev,o 6 -1 1 @cw,4 6t @ew,w 9 @1d1,5 @e1,4 6t @ex,m @x,b 0 2 1 \
      @za,7 4 0 @1ui,4 @2y,6 1 3 6t @yt,4 @2s,6 d @p,3 @3p,8 1 e 87 @gc,k 1 @gc,5 @r,7 @gc,c 95 @95,s 1 @7d,6 95 @95,o @w,8 @95,o @w,8 28 @95,5 @2t,5 \
      c 0 2 1 @91,5 ba 1h 6 @ye,6 n c l k 0 1 @lp,4 1 3 7 9 a b e ba 1g e @123,8 l c @q,4 1 d ef 2k @ky,8 @k,3 @az,4 2 3 3 @87,7 4 @iq,5 ef 30 @x,7 \
      @11u,4 @x,5 @lt,7 @x,9 1w @x,8 0 k l o 6 @gm,5 @ge,7 @11,a 3y 1m @u9,5 0 @ss,4 i @pz,c 2 4 @12n,4 e 3y 1n @w,8 0 @w,3 @1ue,4 @s,b 67 @2a8,9 \
      @1zg,4 @xa,p @1c,9 2o 6 @22,5 @23q,4 i @pu,6 @hq,8 @w,5 4t 2m @25j,8 @mm,4 @w,3 @6p,4 @25j,6 @ex,5 4t @2dc,a @1zd,a @32,j @1a,a g @4e,a @np,8 \
      @1c,p 6k 2p @ig,6 @a9,6 @l4,4 @7c,6 @89,4 @u,3 1t @u,7 @a6,5 3 @a4,6 @u,a 3d @30,4 @2ap,5 i h o d @tq,k @2j0,9 @1e,7 4n @wd,9 @29m,y @1e,5 28 1s \
      @ib,l @xf,7 c d e 28 @1cv,o 8 @1a5,4 @y,5 @mg,a b @1kw,6 a 28 43 @105,14 c d e 2i g @iv,4 @105,6 0 @2fc,6 @7b,4 1 d 2i 1k @ca,4 n c @132,6 \
      @13x,7 1 b 2i 6r @ar,5 @1yn,7 9 @yg,f @2j,9 9 b @2j,3 @17,3 @14o,4 @1zu,7 @1ok,g @15,b 6i @12s,11 @13,4 @11v,x 31 2t @192,c @ma,4 @194,e 7 @35,4 \
      31 6j @hi,j @33,d @yn,5 @1b,9 6c @au,8 l c @1rb,7 @2kc,h @19,6 @18,3 0 @9c,n 31 81 a 0 l @284,4 @204,4 o 7 @1r,a @2m1,5 b 5c 1z @mh,7 0 0 i h \
      @290,7 @gx,7 @3t,3 @11j,4 b c e 5c 7n a 1 @ra,5 @59,4 @pq,5 4 @mo,d @gw,7 @1d,b 1n @2va,5 @1v9,c @t,a 5s @37,10 5s @1u,t 6s @2pz,6 @2oe,5 @2e1,c \
      @bz,4 5s v @2su,4 m a 8 @s,4 0 @2ix,9 @25f,7 9 64 36 @o0,5 @5r,7 @1kv,e @2n,5 d e 64 6h @br,12 @1b,8 6y @br,c @36x,5 @l8,j @1b,7 e 64 n @72,4 \
      @1j3,4 @1jb,4 @bt,b 6x 1p @15f,8 @xi,4 4 @2g8,8 8 @1ee,5 c d e 6x 1h 2 @v,5 @z9,5 0 2 @s,4 1 1 6x 4p @sc,15 @1z,7 7e 29 @1y,6 @sc,6 @1xs,7 @u,4 \
      6 8 b @u,3 73 @247,c @2ht,p @1c,a 39 4 1 0 @2i1,8 0 5 @37z,8 @2a,b 7g 1u @3bx,6 @y,7 @2m9,a @y,6 a @y,3 75 @38,17 @1c,4 2 @2a,5 @29,6 @1jp,b 1 \
      7g @2o9,6 4 @1mi,7 1 @2mw,i 5 7q @9x,p 4 @7y,5 7q 76 @2bb,e 7 @3y,r @1e,a n @1e,9 @2my,n @1a,a @cl,k 8o @13j,o 1 @10t,7 8o @13j,o @z,b @13k,i 8o \
      @3ba,7 5 @2oz,6 @3b8,4 9f @1n0,k 9f 2m d @25q,7 @q,3 0 3 @l,4 4 5 1 e 9f 6c d 1 @2c8,5 @2q8,4 @zb,4 @gt,g @3f5,4 9f @v2,u 9f 66 e 0 @379,6 \
      @264,4 b @1w,i @13,5 d at @1wn,o @p,3 @iz,5 @8e,5 @dn,c at 77 @12l,5 @dn,7 @14r,6 @3vf,f @2je,4 1 @1hr,5 at 77 @it,4 @1j5,7 @19,a @337,g @20k,6 \
      at 7y @2i,6 6 @g5,7 @1rf,a @s7,5 8 9 1 5 at 7y @28,6 @3m0,5 @z,8 @184,e by @b3,5 h @b3,7 @3fn,6 a by @b5,i ck 6o 0 1 f @su,7 g o b 0 1 @3dz,6 \
      @19a,f d ck 23 @28d,n ck 25 @cc,8 h g @3jc,5 @y8,8 1 e @2j,4 g @2j,9 @1br,m d ck @cg,8 @bn,4 @1f0,4 @ci,g"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block012
