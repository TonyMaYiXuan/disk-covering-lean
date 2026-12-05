module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block014

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5499,
    "4g 8k 1j 9 1 0 0 j i 3 2 1 n m 0 2 3 4 7 8 8 -1 1 6 8 a b c e @s,6 6 5 @s,6 1 7 8 1 4 99 82 c 0 m n 0 0 0 i j k l o 9 3 4 3 9 4 5 4 9 5 6 5 9 6 7 \
      7 8 7 9 9 -1 1 4 6 7 a b d e 9j 77 0 0 0 g h i 6 k l m n o b 1 2 1 9 2 3 2 @17,7 6 9 @19,4 8 9 @30,3 4 7 9 a c e 9j 14 b @2h,4 h i 6 8 l 0 0 4 2 \
      3 2 8 @29,4 1 7 ac 1w 3 1 0 0 0 n m @4m,4 o 6 @36,5 @1p,7 @30,4 5 7 9 b c e ac 7h @11,8 8 j i o 4 3 4 @z,4 8 9 1 9 @p,d l @p,4 6 6 8 7 8 @p,3 81 \
      8 0 k a m @4i,5 j o 8 1 2 @4c,4 @5r,6 5 9 7 9 1 9 cn 7y 6 1 0 i h g 0 n m l k o a @x,7 @5b,b @59,5 3 @3k,5 cn 7p @18,5 0 0 d @18,4 8 @16,f 9 1 e \
      df 1s b @3r,4 j i h 0 f n 0 4 0 2 0 8 2 3 3 4 a @1t,6 a c d e df 1h 2 @x,3 @1,3 l b @9r,4 1 1 df 1j @e,4 h i 6 7 7 @i,3 1 2 3 1 a e1 83 @al,5 g \
      h i 7 9 l @43,4 @9e,6 3 @9c,b 1 8 ep 6l 4 1 f 0 g f @53,4 6 o 9 0 1 0 8 0 @ad,d 1 5 ep 6k 2 0 g @ci,5 m n 0 o a 1 9 3 4 @cl,6 @20,b 1 gt 2e \
      @3z,5 @12,7 6 @z,4 5 6 5 7 @di,5 -1 4 6 9 c d e gt 79 0 0 n @z,8 o b @el,e @22,8 @19,c f @19,9 d 0 7 @48,4 @1f,k @1d,8 h6 25 @3l,t 7 a @z,3 7i \
      @2c,c c @2a,s @1b,8 @4w,11 @19,4 1m 2b c @3k,5 h @1b,4 0 5 2 3 2 @fy,4 5 5 6 9 -1 2 4 7 8 @ki,4 1m 71 c 0 m @z,8 o a @g2,a @lt,9 @ir,3 @19,c l \
      @19,9 @c9,6 @19,c @17,b 1n @17,w 8 @17,7 e 1n 1q @4l,6 0 i 0 k l 0 2 3 5 5 6 @s,a @5d,o @y,9 gq 2y @9u,7 0 0 m n @nv,e @7a,4 @if,4 gs 3c @i5,4 3 \
      @z,p b c e h4 1w @1y,t 7 b d e x 29 @4m,6 j k @jk,4 3 4 5 5 7 @vb,4 2 5 6 8 @u,4 73 @cm,11 @1c,9 20 1p @r8,5 0 0 l k j i 0 4 3 4 3 5 @bc,8 6 9 \
      @8w,4 20 1h e @34,8 l c 0 2 @t,4 1 d 20 41 @7h,a n @bx,j @uo,5 @1u,8 21 @2r,m @8q,4 @x,4 e 21 38 @e2,6 @51,5 @w,4 @ik,6 @w,a 42 @31,9 @kt,4 \
      @ey,i @zk,a @1e,7 2p @121,a 8 l k @92,4 @36,4 @ku,5 @47,5 @11v,5 2p 1h 6 @47,6 n c l 8 0 0 1 7 2p @6i,9 8 l c @h,3 d 2p 48 @3d,7 0 @3d,4 @fv,a 9 \
      @35,8 a @25,5 @6d,5 2q 68 1 1 h @yn,4 7 j i h @18,d @mw,9 2 @df,4 e 2q @3b,9 m l 8 0 2 @13s,6 2q 49 @c6,4 @2y,8 b 0 @1s,j @9e,7 @32,4 e 34 1w d \
      @4a,6 0 0 l m o 6 @xk,b @11,5 @153,6 34 29 6 @2w,5 @16x,5 0 3 @16t,4 @73,6 @v,7 7h @1w,8 8 l m o @17o,4 @1u,5 1 7 37 @p,9 k @p,3 @kr,4 @y5,7 \
      @1o,6 8 b c e 3a @no,9 6 k l j @3k,4 @c6,5 4 6 @ls,b 3a 1g @ni,7 0 6 k l 0 1 5 6 1 5 3a 1k @2h,9 c d 0 2 2 3 @l,3 e 3a @33,b c @3s,6 5 6 6 9 1 b \
      3a 4b @3r,a @h0,8 @dt,f @42,7 a b e 3r @1aa,4 l m 0 0 1 @1aa,4 @rq,b @u4,8 8 -1 @6w,7 @16,3 1 @i0,4 @ap,5 @1h1,8 @1gz,a @g6,6 @17,5 3r @9y,10 45 \
      1j 7 @ka,4 m d e @15,4 2 2 3 6 @jd,5 5 6 8 a @s,7 @f2,4 @s,4 @19y,4 c 46 1h 1 @e6,6 k 7 i h @j,4 @19,6 9 c e 46 1g 9 @8g,7 h i 7 @19,5 8 5d 81 6 \
      1 @1d2,4 @1e2,6 @5x,7 @199,b @4r,4 @1df,5 e 5d 1w @2f,5 m l 0 0 i h @4r,h @1ef,6 e 5m 29 @3g,6 l k @1gf,4 3 2 3 @yq,4 @v,5 @10p,5 5m 6l 1 1 f \
      @1i9,5 @jm,4 @hw,5 @1oy,k @1b,c @1jk,6 @1b,5 @1fi,4 @1b,s 5t @4i,10 5t v 1 1 @m0,5 @2b,4 @1jq,4 @cm,6 @be,8 @n7,3 3 5 @13,4 7h @24,8 6 i h @fn,4 \
      @z,5 9 1 7 5y 1u @6a,8 @8n,4 5 @42,5 @y7,8 3 5 @s6,5 5y 6w @ul,c b @19j,j @53,8 @1b,5 5z @2a,o @aj,6 a b e 5z 75 @xq,5 @1ru,4 k l o c @1mw,9 \
      @1bw,f @1c,a 72 @tl,4 0 @8o,8 @y6,l @1a,b 88 0 1 0 n @3j,6 1 @1by,i 8 9 1 2 67 a @4j,6 9 @ff,5 2 @4j,4 1 a 67 4k @xn,c @141,a @n1,e 3 @n1,6 6b \
      85 7 @15q,4 @1ha,6 @h4,k @17,5 6 8 9 c e 6c 71 @5a,5 0 l @jk,4 @sa,h 3 5 6 9 b e 6c 1g @kk,7 0 @kk,7 1 8 6c 1k d @j,3 @hl,5 @8,3 @sa,7 6c 7h 0 \
      @14,4 @m,6 @sa,b 2 6c 4m @sa,10 @42,5 b e 6o 1j @32,4 d m l 9 8 i h @ox,9 3 4 @ox,4 @s,7 b a @s,5 @ox,5 8a @1vu,q @27z,4 @1t9,5 8a @1um,14 @1e,d \
      @1sd,x @1a,9 8g @1h0,o @w,4 @hi,4 8g 76 @gk,c d @gk,j 7 @1si,8 @1f,c l @1f,9 @2e9,9 @1sm,g @1b,9 @1jq,k 8h @1ih,o @1i,6 e 8h @1ih,o @w,8 @3o,10 \
      @1a,9 93 @1id,s @2k8,8 93 @1id,g 93 @1id,g 93 1k @2cs,4 @kp,4 c n @g,3 3 4 1 1 94 @1gj,k 97 @26a,q @43,5 @23r,4 97 @26b,12 @1c,9 9i 7b 0 @2om,k \
      @j1,4 @26c,c 1 4 @17u,4 9i @1b7,8 @1d,4 @2lh,9 @td,9 1 7 @26,9 8 @l3,5 @2he,l 7 9l 82 @178,4 @64,6 k @1bz,4 @2gd,g @2q0,6 @1ie,4 9p 85 @18f,5 g \
      @cx,5 o 9 @b3,a @1f,7 @17,8 a b e 9p @1il,i 9w 25 @2r1,7 @el,5 @8g,5 @rq,4 @8g,8 5 @2q,4 9w 7i 3 @su,4 @10,6 o c @2m,c @l5,g @1c,5 a4 @77,b j \
      @2rr,9 @1ig,d @2vb,a aj 1s @3l,8 0 @i6,6 4 @3h,5 @x,5 6 8 a @x,3 5o 7 0 @tf,5 @xj,5 @tj,n @19,9 1h @1gf,7 @2r5,4 0 2 @3f,4 1 8 aj @2zs,8 7 k l 0 \
      @2c6,5 8 @6a,6 1 6 ak @1c,k am 2e @7o,u @1jc,4 am 79 @7o,c @23y,4 4 @7q,r @1e,8 i @1e,9 @u5,r @1a,5 bs 2e @bv,5 @o5,6 0 6 @49,4 @u9,b 3 @rj,6 bs \
      79 @u9,16 @1f,b @u9,10 @1b,8 @u9,k cb @q6,g cb @q6,g ei 25 @5a,t 4 @s5,5 ei 7i @1g3,11 @1d,a gc @2kz,k 7 -1 @2jm,6 gc @2ky,12 @1b,9 39 @4g,4 \
      @60,5 m n 0 5 1 8 @4c,4 @2zs,6 @x,8 4 1 0 @de,8 0 5 2 @uh,5 @x,c 3g 6e @3w,4 @fr,4 @35,4 @1rf,9 @2nr,7 4 5 @1re,4 6d 78 @1l2,7 @1sf,i @1fs,6 a c \
      e 3m 1n @2vk,l @1u8,4 e 3m 1m @s,8 @13f,9 @29q,8 @w,6 74 @1ig,8 @2hb,e @2ye,d @16,5 1 5 @4t,5 j k @3e4,5 @1u5,4 @32x,7 1 2 5 7 @1bi,4 1 1h \
      @3p5,4 @11,4 0 n b 0 0 1 a 4 1k @1f,4 @2re,4 @25v,7 @2d2,7 @3gb,4 4 1k @ea,4 i @17,4 l k @s,8 1 @t,4 d e 6 5 b 1 @1u1,7 @2y,e @2pi,5 c @x,3 \
      @3hz,g 6e 22 @1mf,6 @1qy,5 @1vi,6 @1nw,d c e 6e 6a @2nr,7 @6g,5 @w2,7 @2y7,l @1c,7 1q @29s,8 @4l,4 @hq,4 5 @s,9 6f @s,p b e 6f 2b @1zc,h @1rq,f \
      6f @1sq,9 @aa,q @16,6 1t @3za,i 7 -1 2 @35r,5 @r,6 @3z9,d 3f @2h2,q @ge,6 b c e 3u @3x3,q @2j2,6 @10,4 2k @11r,l @w,a 30 @1w,8 @1kt,7 @389,9 \
      @w,7 5c @3s,4 @pg,6 m @ur,l @46,c @1e,4 48 3c @1wa,7 @kk,l 4 @kk,5 5h @2dz,q @8g,5 @mk,4 6p 2y @10,t @3fg,4 e"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block014
