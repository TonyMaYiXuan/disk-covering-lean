module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block009

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5688,
    "4g 43 2r 1 1 g 0 0 0 l k j i 0 0 4 1 3 3 4 4 5 5 6 9 -1 2 4 5 7 9 b d e 43 6i 1 1 h 0 n m @x,4 h o b 2 3 2 9 3 4 3 9 4 5 4 9 5 6 5 9 6 7 7 8 7 9 \
      @1b,b m e 0 0 0 h i j k l c 0 0 4 2 @28,7 1 d 43 6g 0 0 n @p,7 n o 9 @p,4 @1y,b 9 8 9 8 @1w,6 d e 5b 6s 0 0 f 0 h i 0 0 l m n o 8 0 8 0 @1a,4 9 \
      6 7 6 9 @30,7 3 @30,6 5b 7p 6 1 0 i h 0 @4e,5 @2b,4 2 9 3 @45,7 @17,6 8 -1 @16,7 5e 6r @2b,5 0 0 k @2b,4 9 @2b,5 @16,d @2d,6 8 a c e 5e 1k 0 \
      @5d,4 4 @17,5 0 3 5 6 @6a,4 1 5 5e v 1 1 @2w,5 6 i h f 0 8 0 2 0 3 0 7 0 8 2 @x,7 @59,3 3 5 @1r,5 @14,b o @w,4 @44,6 @87,6 @6d,5 @14,7 7a 1 1 0 \
      0 0 @15,7 7 @14,a 6 9 7 9 1 7 5f @78,u @1z,5 @61,4 5f 68 8 1 k 0 6 i @bm,5 @77,e @35,6 7 @16,3 @15,5 24 5 0 @73,6 0 0 4 0 4 @z,3 7 @61,5 3 7f 1n \
      4 @3t,4 0 0 m 0 k j 0 2 4 5 5 7 8 -1 1 5 6 8 b c e 7f 1m @s,8 l @s,3 4 4 5 4 6 @4j,4 @w,a 74 @4m,4 0 0 j @9j,5 a @4m,4 @ew,a @4q,8 @18,b n @18,9 \
      @14,i @16,a 80 1n 6 @3a,6 n 0 l k 0 2 5 6 6 @9r,3 1 4 7 8 a d e 80 1m @s,8 m @s,3 @5j,9 @w,a 55 @ce,5 @h2,4 m n o d @j2,i @32,b @1e,7 74 2 0 \
      @ld,4 @7v,5 o 8 1 @14,f 1 1 af 1l 3 @37,6 @mb,5 4 @k0,4 @7b,4 9 @1t,3 @gt,6 af 2x c @v,4 g 0 @3a,4 @n7,c @x,9 7e 0 1 f n c @n6,5 g o d 0 1 @89,4 \
      1 2 @4d,h @45,5 @1f,4 e af 6s 3 1 i @8g,5 k j i o 6 @12,9 @41,6 75 e @q,4 @nf,6 o a @1z,j 9 1 d eu a 2 @51,6 @dt,4 0 2 @do,5 1 eu 39 7 1 0 j \
      @4r,4 n m l 0 3 4 @kc,6 e eu 39 3 0 0 @h7,6 @r,3 3 1 3 @n,7 5v @5y,4 h i j @hw,5 c 1 2 1 @gw,6 @30,4 @96,e 2 8 @6f,4 fy 1i b 1 0 0 8 0 0 h g 0 n \
      0 1 1 2 1 1 fy 52 @j,4 @6w,5 0 n o a @1v,d @5s,7 @1r,4 4 7 c d e fz @1r,i fz 4r @1r,12 6 c d e 44 @br,m @uu,7 b e 44 @yx,m @w,a 4e @fu,15 @1e,8 \
      @10a,5 d @10a,7 @aw,i 7 7 9 1 e 44 2w @rs,8 j i 3 @47,6 @j9,4 1 2 44 o @tl,7 @1p,4 f g @up,8 @rs,5 @3c,j 4 -1 4 5 9 44 8z c @11h,6 @na,4 @ry,8 \
      @e0,d e 44 28 b @my,5 @u3,4 a 0 @h0,4 8 1 9 44 p @30,19 3 -1 7 9 cy 5m @e5,14 @w9,4 c e i 1l d @am,5 @rk,5 @tn,c 2 @8c,4 @w,3 2r @hj,4 @v,7 0 4 \
      1 7 @7c,4 @w,c 6i @uj,4 3 @an,7 b @4d,4 @4b,6 @49,c 1 2 i 4e @9b,4 @5n,8 @bq,u @2h,7 7e 1 @5k,5 @rk,6 d @5l,6 @f2,5 @1e,f 7 @1e,7 i 2w @5k,5 \
      @1e,5 d 0 4 3 5 @4q,6 1 e i 51 @6b,4 @24,7 @22,8 @3k,j @3g,b o @gj,b @dg,10 7 b c i 28 5 1 0 0 @15c,4 0 0 6 0 2 2 8 7 8 1 7 i 8z 4 1 @k,6 l k j \
      o 9 2 @dx,b @x3,7 2 i p @30,19 @dg,4 @ac,4 n @ac,9 a @a8,i @2g,5 q @2g,1b 5 7 2m 6e @bp,6 7 0 @bp,4 6 @15,6 @28,6 @1m1,4 6 @7w,5 2m 24 @9a,8 \
      @1a3,4 4 1 2 1 3 @15,4 @x,b @1y,c f 6 @1gw,8 3 4 7 8 @11,b 7d @1y,8 8 l m o 9 @b8,c @b0,9 4 6 @16,5 1k @27,6 0 8 j i h 0 @30,5 7 8 1 9 2m 7a \
      @jc,5 @1t,7 @1hk,6 @1p,9 1 7 4y u 4 @ei,6 n 0 h o 0 @ro,b @1jn,e 6 8 b d e 4y 6t @v6,4 @ik,9 @h6,8 @im,j @1e,9 @2m,b f @q7,4 @6d,a @2q,8 @18,a \
      28 @1j5,5 0 @1j5,6 2 5 @1j1,5 4y 23 @10h,8 0 0 c @1v2,6 @j4,4 1 d @3w,4 @1x2,a c @mg,p @2m,8 59 2v @x3,6 @24,6 @1x3,8 @pr,4 3 6 7 9 c e 59 1o \
      @w,5 @30,7 @2x,9 @w,a 6q @1ps,6 @11a,7 @f4,q @1e,9 6w 1q @ts,6 @5v,6 @5s,5 @1ky,4 7 a b d e 6w 2b @uk,a n 0 5 @ul,8 @y,c 71 @1oa,11 @18,9 @1oa,x \
      @16,5 8e 2n @sb,a n 0 6 @14d,8 @1nm,8 6 9 a @10,3 26 @10,f @td,8 @10,b 90 28 @ie,5 0 @kc,6 2 @19o,4 @1la,4 @j7,6 90 7j @1bd,5 n m l 8 j i o 8 \
      @11u,g 7 @15,4 @13,4 5b @m7,a @1do,g @nh,9 @2c,9 7b @li,a n o b @lj,h @1rn,9 @ln,5 90 14 b @ac,4 @1b,4 a @2as,5 2 8 @lp,6 90 7g @1l5,4 @1x,5 0 0 \
      @4b,i 1 7 9a 1o @1rf,5 @73,6 @1ce,4 @71,6 @2i,5 7 a b e 9a 2v @1sb,l @w,9 ah 7c @1qw,6 @ig,5 o @15u,d @5v,a @2a0,6 ah 1q 9 @2z,6 @93,5 @90,9 \
      @t,7 7v @t,4 @4m,4 h i j f 7 @mx,c @ta,4 @13,9 1g @1lg,7 0 9 j i 0 1 3 4 1 a b8 1o @hj,8 @6d,4 @20x,c 3 7 @cb,4 b8 5i @96,6 @w,5 @1dk,b @fn,i \
      @1c,6 dd 15 8 1 @1pc,6 m 0 0 0 5 @1xy,4 3 4 4 7 7 8 5 -1 3 5 9 d dd 7x @1fr,c @bd,d @9m,4 @1fp,d @25,3 x @25,n 1 7 dd 7p 8 1 0 @1q2,4 @2cp,5 \
      @bf,i 1 dd x a @7l,4 @fm,6 @1o,d b dd 1f 6 1 @2e,6 l 0 f o c 0 1 0 2 @8e,4 @22q,7 @1ge,a 7 dd 1e @15,a o 0 @hg,a @ec,d do 1y 0 @9h,4 @24u,6 0 6 \
      @2x,7 @26s,8 @2nl,7 do 1y @eh,6 @sy,5 @11,4 @15q,6 @26w,7 @11,8 1b 4 1 h g @1w3,7 @7x,f @1cw,9 1 1 do 1b 8 0 k l @93,7 @13,p b ee 23 @2jm,a h \
      @d6,e 4 @2cp,4 go 22 @1y9,9 @81,4 2 3 2 @1vy,7 7 -1 @2dm,4 b @x,3 @fi,4 f @2fu,5 @x,3 @83,4 @15y,7 @x,8 1q @2hl,h @r,a @m1,8 @4r,4 2 3 @2f,b 7 \
      1l @he,n @7a,7 7 @2x2,4 @d6,4 @2x2,6 @d6,6 @2x2,l 7 @1bf,5 @12c,7 0 a @1qd,k @18,a 36 @1v4,a n 0 5 @1v4,8 @3c,c @104,4 0 4 @x,6 @1wy,4 @w,6 1 3 \
      5i 3b 6 0 0 k @13r,5 h i @2vv,9 @1t2,a 3 5 b d e 5i 28 @1a2,5 @327,5 c @220,4 3 5 1 d 5i @1b8,k 5i 4d 7 1 0 @14,4 @68,5 @1fn,6 @1wt,i 3 5 @1af,4 \
      5i 4d @rc,7 @br,4 @28j,f @18,g 7s @x9,6 @5b,6 @1q6,8 @7k,4 @2qt,f @z6,4 7s 24 3 @7g,7 0 0 2 @23i,a 1 1 7s 65 @2ri,4 @1zy,8 b 1 9 @9h,k 1 1 9y 2h \
      @14k,8 k 0 @2fx,4 @169,b @34e,5 9y 23 d @w,3 @2fv,6 0 @2gt,a 1 e 9y 6n 3 1 @3a9,7 j i @1hk,8 @2q,l 88 @114,9 m d o 9 @3t,h 9 @24,6 @119,a b \
      @260,m 1 1 5p 1m @1ij,f @ko,6 @8o,6 9 c e 5p 1n @w,8 @b9,4 @ca,5 @s,a 6v @1jb,j @1mj,k @1e,a 23 2 @2a9,7 @388,7 @w,3 @243,4 3 8r 1k @8j,6 @7q,6 \
      @3k7,8 1 8r 14 b 0 c @3k8,7 @p2,6 8 @r,6 6 @17o,4 8 a 8r 2w @3ls,4 @3lt,8 4 @pw,8 1 d 8r z @1l,n 1 e 8r 6x d 1 @2w,6 h g @td,n @2l7,4 ap @p5,m \
      @wg,a ap @lu,o ap 14 8 1 k j @307,7 0 5 1 @r,9 6 -1 3 @1m,4 ap @13x,4 @x,3 @13x,7 @j3,6 @b8,c ap z @1t,n 1 5 ap 12 4 1 @p,6 @1t,4 @r,c e ap 17 6 \
      1 @2z2,5 @mx,4 @13j,7 @dr,g 5 ap 8p @wl,4 @12,8 @11,m d 29 2h @1iu,a n @2va,8 @3fb,4 2 @ac,4 d e 29 2h c @bx,4 @fm,5 @w,3 @9p,8 @w,a @124,b 3 \
      @3lq,b 4 29 6n @2pj,c c @2pj,a @ig,e 1 2 29 4g @2pl,16 @38,7 @lu,4 h 0 5 @1x3,7 @2k4,b @2d,8 @3i,3 @25i,a 3 o b @2b,m 1 2 2e 2w @1al,c 5 @1aj,a \
      @30,7 b d 2e f @43a,9 m @2cn,d @23,a @18,a 1l @1s4,n @w,8 2r @3hb,5 @v,6 @a4,h @w,3 e @30,f @2td,l @18,6 32 2t @1fr,p @10,5 @39j,4 32 2t @38i,a \
      h 0 @2ni,5 @247,8 @10,a 7g 0 @35t,8 @10s,e @1ve,a @18,a 6j c 0 @1gu,7 k l @22h,8 @1gt,f e"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block009
