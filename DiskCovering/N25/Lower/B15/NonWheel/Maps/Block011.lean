module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block011

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5518,
    "4g 62 6x 0 0 f 0 h i j k l m n o d 0 8 0 9 2 3 3 4 3 9 4 5 4 9 5 6 5 9 6 7 6 9 7 8 7 9 8 -1 2 3 5 7 9 d e 62 2j a 0 @1,4 g @1h,4 0 5 1 2 1 3 \
      @1e,4 4 5 1 e g8 1n @q,5 0 0 k 0 m n 0 2 5 7 7 8 7 -1 5 7 8 b d e g8 74 4 1 j @q,3 n m l k j o @2m,i 9 @15,9 1m @1w,8 l m n 0 4 5 6 @z,3 8 @20,a \
      c 1l 2 1 @v,5 l k j i 0 4 @3c,4 4 6 5 6 8 -1 3 4 6 8 a c e c d @w,4 @2u,5 i o 0 a @5m,m @18,8 36 2 1 h 0 0 0 @19,5 0 5 2 @26,5 @35,4 @y,9 hb 1z \
      @30,5 i j 0 0 m n o 6 @26,5 @4w,9 4 5 7 b d e 5v 2z 1 @41,4 @1w,5 h 0 6 @8t,5 5 @1z,8 @8j,4 b c e 5v 2i @10,7 0 @10,4 4 @8f,5 @w,d 27 @w,6 0 \
      @1w,5 @w,6 5 5 @w,b 3e @w,3 n @5x,6 h o d 2 3 2 9 @61,l @45,3 @1e,6 5v 6s 1 1 h 0 d m 0 @35,4 o 6 @1d,9 9 7 9 1 e bh 1x 6 1 0 i @6x,4 0 l k 0 \
      @cd,4 5 5 6 9 -1 1 3 7 8 a b d e bh 20 6 1 j 0 @v,a @7o,5 @v,b 78 c 0 l d 0 g @x,3 k l o 6 1 2 1 9 2 @3q,6 9 @11,e m @11,9 8 @11,9 7 @4t,4 7 \
      @15,c 1g 6 @cv,6 0 c l k 0 1 5 6 1 d cu 7c 9 1 m 0 0 i h g f n m o 9 0 1 @ic,4 1 2 @5g,5 @cg,7 1 3 5 @1p,4 ek 7j a @1p,4 i h g 0 n m @2u,7 @12,a \
      9 6 @cm,4 b d ek 14 3 0 h i 0 @ge,4 2 0 @9p,5 6 6 7 7 8 1 1 ek 14 e 1 n m @82,4 @o,3 @ae,7 @p,6 7g a @ds,4 @ki,4 0 0 @2g,i 1 e ek 5t @4y,4 @mt,9 \
      @b4,q @4r,4 @3o,4 e et @g9,q @7h,3 2 @gb,6 et @c6,3 @5n,4 @c6,4 3 o 6 1 @c4,8 8 7 9 1 2 et 6s 2 0 g @1t,7 0 @t,6 @1u,8 1 1 ge 22 3 0 0 0 @3z,5 \
      @8,3 5 @lw,6 @6e,4 @iu,3 7 @8b,4 ge 1q @pm,j @r,7 50 @5p,13 @1d,8 8 1l d @24,6 @1e,4 0 @ox,7 @mt,5 5 7 9 b c e 8 f @6j,6 @28,5 @oz,p @18,7 2w \
      @24,5 @3i,6 @oz,f @y,6 3h 21 @8q,7 @65,5 6 @s1,8 @65,4 @m8,3 4 5 @t1,4 3h 2o @10,8 @66,4 @1w,6 @w,d 3f @2s,4 @6b,12 @1d,6 3v @oh,16 @1e,5 3p 1o \
      3 @wn,m @v,4 9 b e 3p 1o @111,6 @6i,5 @h8,4 @6i,6 @w,a 2v @1s,5 n @1s,b 5 6 6 @5e,7 @w,4 4d @1p,6 @106,5 o a @i7,6 @h8,g @18,8 82 3 1 h @26,4 \
      @zo,5 8 @59,6 @57,9 9 1 2 3p 82 a 0 l c @3x,7 @x,8 @66,8 @x,3 b 4r 6x @i1,6 @73,7 @ld,6 @179,o 7 9 b d e @1e,4 h @1e,9 c @8h,p @1c,8 4u 2l \
      @112,8 @wa,4 @os,4 @10y,9 7 @12x,4 4u 2a @w,8 @wb,4 4 @w5,6 @w,c 6r @1br,5 @17q,6 o 9 @1br,5 @2y,i @16,4 hy 3q @1bg,8 @16,4 f @r1,9 @cv,n 3 6 \
      @p6,4 i5 2p @ki,8 @gh,4 3 @gf,6 @t,5 8 c e i5 1t @t,7 @us,5 3 @156,4 @t,b 3t @33,1c 8 c e 2 4 @b1,7 9 @qo,4 @16o,7 7 8 @t6,4 5 @oj,5 2 1g @qn,7 \
      0 @y,4 1 7 8 1 8 5 4 9 1 @180,6 @tt,4 @1g,b 2 4 @123,6 5 1g @x,3 @1,6 @y,3 @1g,4 1 1d 2v @mg,6 @1gc,7 @ac,6 @mg,6 7 9 a d e 1d 1o @1h8,f 5 7 \
      @w,e 6q @ew,16 @1e,a @ew,12 @1c,6 1j 2n @sw,c @1fy,5 @v4,a @62,4 b c e 1j 1o @184,7 @2f,4 @1lu,a @w,a 26 @1w,f @uu,c @10,8 6d @48,c b @mc,f \
      @cw,4 @nm,7 @1a,5 2k 6z e @2a,a o @6s,j @16,4 6 8 9 b d 2k 1l @rs,p @w,5 3o 2n @rs,6 @1o3,6 @y6,j 9 c e 3o @to,t @w,3 26 @1w,h @78,c @10,6 6d \
      @1xz,e 7 @1y1,6 @am,8 @ak,a @1e,d n @1e,9 @7m,7 @18,f @v8,8 c e 5k 6t @20n,18 8 a d e 5k u c 1 @1t1,7 @17a,4 @2o,c @a8,b @18,7 28 b 1 @1bf,4 \
      @1ph,4 c 0 2 @ta,4 1 d @1t,c f 0 a 0 2 0 3 @5z,4 @1t9,7 @8z,8 @1t,7 23 5 @jq,8 0 4 @jt,a 1 3 70 1h @1kc,4 @1,3 l b @r,3 0 1 1 70 1i @e,4 3 @19,4 \
      @i,3 @1oh,4 a 70 4r @dp,9 0 @12k,8 @62,c @1is,6 5 7 9 a c d e 7i 34 @11l,4 @1re,4 @1b,4 4 1 2 @1tc,9 5 6 @p3,5 7i a 4 @j2,5 c @y3,4 0 2 @t,4 1 d \
      7i 28 @3r,4 j 0 k l @r,4 @l,6 1 7t @4c,g 7t @4c,i 7t 52 @4c,10 @ng,4 c d e 8l 35 @bp,8 @d7,4 5 0 2 @8e,8 8 @z,3 6 8 @y,4 1t 5 @4d,5 @1a0,5 @yw,5 \
      @19x,5 @u,8 2p @u,7 @23d,4 @zq,8 @u,a 1j @bp,5 j 5 4 3 0 n 0 1 4 5 1 1 9d 2m @v4,6 @1hk,h 1 4 6 @2ez,4 9d 27 @1d2,a 5 @33,8 1 4 9d 2m d @n,4 \
      @jy,4 g 0 0 3 1 @2fi,7 9d 30 @4d,j @2t,3 5c @p8,a @1vh,w @3b,6 9u 2a @mp,9 0 @1gd,4 @fi,9 1 4 5 9 a c e 9u 2l @w,8 0 @1h9,7 @w,e bv @86,n 3 \
      @7c,5 bv @86,n @u,7 @86,i cj 25 @6n,8 h g 0 @2m9,e cj 2k @24,j @1e,3 @7e,m cj 5l @19o,8 @21h,4 c @19o,h @22t,b @7c,5 cj 7i d 1 n @3d,8 o a @1c,i \
      @258,4 cz @hy,g cz 1j @a8,6 6 7 7 @hy,4 2 3 1 a cz 83 b 1 @2j1,6 g 0 n o b @2al,7 @23x,5 @264,e @8v,4 d cz 5n @4n,6 @ku,4 n o 9 @28f,a @j6,b \
      @16,6 e d2 1t @2qm,6 @2ll,6 @7r,6 @2gs,5 @v,3 b @v,3 2p @v,7 @t7,5 @2ii,b @v,7 1j 8 @v,3 i h 2 1 0 c l @4q,5 d dz 2a @pr,7 i j 0 @pr,6 @2b,a 6 \
      @1g,4 dz 2l @x,8 @4f,4 @x,6 @2d,8 @x,5 el 5u @v,9 @9x,d @2cq,l a d e em 2m @29,p @w,3 b @x,3 27 0 @1wd,5 @2gp,6 @6c,7 1 1 em 30 @64,5 c @6z,d 1 \
      d em 83 @za,4 @18,6 @s1,c @3f,b 1 1 er @278,q @2fy,6 @250,4 er @279,m @x,b 6f 3 @2z3,4 @30c,7 @nt,4 4 @1ee,e @35,b @17,3 i @17,9 b @ow,m 1 1 g2 \
      71 @j8,4 @2hl,7 @35h,o @7o,4 g2 @2hr,k @r,7 2b @q,6 @64,6 @2jf,d @x,6 g3 1p @1lb,f @164,6 @v,4 9 c @v,3 38 @zp,4 @2j,4 @1qs,5 0 7 @1q,a @v,5 4p \
      @um,13 @1d,8 gb 1u @40,f @35,b 6 @257,4 gb 75 4 @7w,4 f @3ca,6 c @1ej,4 @1ft,g @28,7 @1b,6 72 @84,5 @1h4,8 @3h,p @2k,9 j @2k,9 b @2k,4 @19,r 88 \
      1 0 0 @1aw,5 @2sy,4 9 2 @3n,h 1 e gf @8s,o 4 @6k,5 gf @8s,o @v,7 76 @57,11 @19,6 1s 78 0 0 n 1 @2yq,l @1su,5 @cr,4 @10,4 f @10,9 8 @1py,6 @16,b \
      @14,8 2s 6e @2e6,4 n m 7 @3bz,8 @10,4 @24,b @3ec,4 2s 24 @1za,4 @s9,5 0 m @p4,4 @12e,6 @w,a 2a @206,9 @w,4 @3g4,b @w,7 2l @w,8 0 @2xy,4 @3hw,b \
      @w,7 5a @2o,8 @1zo,4 @26k,7 @fx,j @42,b @52,c f 6 @1q7,a @1vq,6 @10,5 88 @86,s 1 @72,6 @10,4 @86,t @14,7 96 28 @4i,5 @15,6 0 2 @1g7,4 @s,5 @2w,4 \
      96 2s @st,7 @2is,5 @1df,d @w,7 @1eb,7 @1hy,5 @1je,f @w,3 ai 78 3 1 i 2 @3ak,7 @4o,i 5 @2ja,4 ai 1q 9 @mj,6 @3n,5 @3k,9 @s,6 1x @s,3 l m @3o,7 \
      @9o,9 @u,8 20 9 @sq,4 @u,b @be,5 @u,8 7v @2g,4 @1y3,4 h i j f 7 @1zd,c @1it,7 @12,4 3 7h @12f,5 @118,6 o 5 @f8,6 @3nh,4 a @2mu,4 @2a5,5 e b 1l \
      @1wc,6 @2ug,6 @1x5,5 @ld,4 @398,4 @3y7,5 b e @40d,10 @18,7 2r @40d,a @2og,4 @3bc,b @w,5 l 2t @144,f @3za,8 @e6,5 @21a,5 e"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block011
