module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block005

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5590,
    "4g p 82 6 1 j 4 0 0 0 n m l k o 8 4 5 4 9 5 6 6 7 6 9 7 8 7 9 8 9 1 5 p 82 d 0 n @w,3 0 j k l m @x,8 5 9 @z,6 @x,3 e b6 24 3 @u,7 0 0 2 0 4 @x,3 \
      6 @1u,4 1 1 g7 2t @1j,4 0 i @r,4 n 0 6 3 4 3 5 4 5 @r,4 7 8 7 -1 5 7 9 a c e g7 2t 4 1 @z,3 f @3h,4 j 0 6 0 7 0 8 @z,g 8c 2f @1y,f @x,4 5 7 @z,4 \
      8 -1 1 4 6 9 b @10,3 28 @3n,5 0 @3n,6 2 4 @3j,5 8c 2m 3 @2k,4 n m l 0 j 5 0 3 @l,4 7 8 1 4 8c 7b @l,3 g h @28,6 o d 1 2 1 9 2 3 2 9 3 4 3 9 \
      @3f,6 @6z,8 @2m,a 6q 3 1 h @81,6 j i o c @1a,6 @7c,e @8b,5 1 @15,4 i @15,9 b @2b,6 @13,i 9v 21 @5u,h @8j,6 @5u,6 5 8 b d e 9v 2o @10,8 0 m n 0 4 \
      @6u,5 @w,d 6f @2z,12 @13,3 @57,a d 2 3 2 4 @59,o a9 28 d 1 0 0 l 0 j i @3d,4 2 3 4 4 6 1 e a9 21 @90,5 d @1s,5 0 5 @al,a @r,3 7l @94,r @g5,6 \
      @94,a 5 7 a c e a9 6t 2 0 g @6v,8 o b 1 @3t,n b5 1l @6z,5 0 0 @14,5 4 @dp,b 3 7 9 b d e b5 2w 2 @i7,8 n 0 0 4 @8r,8 @1l,3 8p 6 1 0 0 h g @jv,6 a \
      @42,5 @2m,g d b5 8n 6 1 j @11,9 c @11,6 @3r,j 3 b5 8q @15,12 b b5 8r 6 1 j f @15,8 d 0 9 @17,p 9 b5 8s 6 1 0 i @2c,e @8k,4 @15,g 7 b7 1h @6c,5 0 \
      0 l b @os,4 1 1 b7 1i @e,4 3 @7p,4 @i,3 1 5 6 1 a b7 5h @ap,6 @j,3 0 n o @3a,6 @25,a 9 8 9 9 @8i,5 a c d e hd 1p @7u,4 @rp,7 @9f,a 7 -1 @w,3 \
      @v,4 38 0 0 f @aa,a 0 7 @oy,8 @v,7 3g @v,3 @2x,6 m n o f 0 1 0 8 @6d,7 @58,j @1h,8 56 1m a @5e,6 @f6,4 0 4 2 3 @sf,6 8 -1 2 3 6 8 9 b e 56 1n \
      @w,8 0 @w,3 2 2 4 @s,c 66 1 1 @84,6 j i h @gr,8 @kj,l @1e,c h @1e,9 @pv,7 @1c,s 28 2 1 0 0 n 0 l k 0 0 4 0 2 5 6 6 8 1 3 56 72 c 0 l @k4,7 a \
      @g0,7 @21,c 9 6 9 1 b 65 1l 1 @97,6 @2y,4 @60,e 5 7 9 b e 65 36 @58,4 0 0 @3u,5 0 5 1 3 @y,4 @mu,4 @y,a 6y @a6,4 @mx,9 @99,4 @4w,m @1e,a 2w \
      @38,5 @66,6 0 5 @2a,8 5 7 @y,a 2x @9a,5 n @a6,9 2 8 @10,4 @w,a 6h @46,4 @qv,6 h o b @9e,k 7 9 1 e 65 75 @76,z 3z 1z @wr,7 0 0 m n o @15j,4 9 4 \
      @e5,7 9 -1 2 4 @34,4 d e 3z 7n 6 @pv,8 h @110,8 @67,c 8 @18e,6 @1d,b 31 @eo,6 @3g,5 0 5 1 2 @8q,8 1 e 3z 1n 6 @ff,6 @24,4 0 2 @65,4 @1k,b 6s \
      @e2,6 0 0 j i 3 o 6 @4t,7 @40,5 1 2 3z 6i @g9,6 a @6v,5 @5s,7 @5q,a @11,5 b @11,4 @1u,4 @11,6 @6p,f @z,6 4w 2o d @jv,7 @19f,4 @dx,5 @18v,4 @gf,5 \
      @17m,4 4w 21 @w,8 @1dy,4 6 @et,8 @nb,4 @10,a 6f @ir,16 @1c,8 @lh,a e @7l,4 @lj,t @1g,4 5u @7h,3 @1g,4 @7h,4 h o 8 @6o,b @14,9 5 7 b d @14,5 \
      @8l,8 h o 7 @3w,9 @12,f 68 8 0 k 0 a m n 1 h i j @7t,c @7r,6 @rw,4 @16,4 @15,3 24 b 1 @lt,7 0 c @lw,a 1 d 68 1r @lp,6 @2w,5 0 4 @d1,8 @2q,6 8 c \
      e 68 1r 9 0 k @ti,8 @nh,g @w,4 34 @l5,7 @1s,6 @ag,c @w,6 4l @1o,8 @i3,4 8 @5k,f @5m,7 @14,4 28 @4h,4 j 0 @4h,4 d @g2,4 3 4 1 c 9x 1v @1hj,v a d \
      e 9x 1v @1ms,8 @1ds,4 @1od,h @10,6 88 @jb,4 @20,7 o a @1cn,k 7 -1 @17,7 6t @1my,13 @15,4 @1jz,z ab @p7,s @1h2,4 @ma,4 ab 2u @nu,7 @1n2,5 3 1 \
      @nq,7 ab 6s @2r,6 @c9,5 @1o,7 @kz,5 @2h,4 cr 7c 9 1 l 0 @1bf,4 f n m o a @16b,8 @qv,6 @3m,6 a -1 1 @9p,4 a b d e @1a,4 m @1a,9 9 @1a,e @3z,4 \
      @18,c 1g @1jy,7 0 9 m n 0 1 7 8 1 8 cr 1g 9 @11v,6 @6p,4 @j,5 1 dc 23 @18b,9 0 n @y8,5 @1s3,5 @1ci,4 5 8 @5x,4 dc 2g c @tq,9 l 0 6 @31,4 @ch,8 \
      @11,b 7j 0 @2h,4 @n6,5 g @y7,c @98,9 @1es,5 @19,7 6m c 0 m @2a,8 @1i4,b @10l,h dc 6p 0 1 f 0 c @2e,7 c 0 1 @6k,9 @17,c 9 1 d dt 1z 7 @4k,4 \
      @1pi,4 h i o 6 @7j,a 8 @7l,6 @1ai,4 c e dt 6s 7 0 j 0 a @3f,6 o 7 @4l,b 9 7 9 1 9 dt 6s @mb,4 @1w,6 7 @1x,8 @ox,4 8 9 1 8 @1o,4 i @1o,9 6 @1hw,a \
      @1m,6 8 1 k @kz,5 n m a @1m,6 @qh,8 @t,3 7s @1jo,6 7 @2k,4 @5h,5 7 @1jq,f @zf,6 6 dv 1k @1zr,5 @21,4 g 0 0 3 @6i,4 5 6 1 e dv 7h @9n,7 @o,3 2 o \
      @bl,4 @1yq,4 9 1 1 dv 7h e @cb,6 0 k l c @p,b d @1e,d j @cz,5 @by,4 @1e,f @p,b d dv 80 2 @b3,7 c n 0 m @y6,4 7 @di,7 7 5 6 @fa,4 ew 22 @2gq,8 \
      @1t1,4 5 @qo,d 2 7 @ha,4 ew @gr,i ew 5w @fs,5 @1j,6 @1y0,q @1v,9 fs 1h @1v,7 @121,5 1 @1sn,4 2 4 @1ud,4 fs 1g @1wk,7 @bi,5 @2k,5 g9 1o @1uw,f \
      @1d6,4 @2iz,6 8 b c e g9 1o @17r,5 @2lp,7 @vk,a @v,8 3b @4a,8 @b8,4 @213,c @12o,9 @15,7 @2pg,w g9 @2pg,w ga 1m @1zl,n @py,4 d e ga 1n @v,8 @c0,4 \
      @1sv,5 @r,9 4v @bw,4 @1q6,9 @1c7,p @4t,6 @1d,4 72 4 1 j @2qr,7 6 o a @h2,4 @y1,h 5 gl @8p,o 4 @6p,5 gw 2n @14b,h @4z,a 4 6 9 a d e gw 26 @z,f \
      @2ul,c @z,6 h9 @2ns,q @141,5 b @z,3 @2nr,m @v,9 3f @vo,9 @26i,4 @tg,m @75,a @1h,6 55 @26i,t c e 55 6o @1zk,c c @1zk,6 @1zi,m @1c,6 @27u,p c e 6y \
      @2m4,p @170,6 6y 2w @77,c 5 @84,a @y,a 14 8 1 k j @kt,5 l 0 0 5 1 @a3,5 @y,4 5 -1 @w,4 6y 2r 2 0 h @2o,8 0 4 2 8 @1r,g c 2 @2n,9 o 0 a @7u,k 1 1 \
      6y 4q 0 0 0 f @6q,8 e @268,o @p3,7 @2h,7 z @48,n 1 5 6y 12 4 1 @p,6 @x,3 @r,d e 6y 7p 8 1 0 @m,4 @u,4 @ll,7 @1fm,d 6y 8a 4 1 @2qt,8 j @2qu,r -1 \
      6y 8i @15,12 d 6y 8j @15,12 b 6y 8k @15,12 9 6y 8l @15,12 7 6y 8m @15,12 5 d1 7y @js,c @1d8,b @ns,5 @1d4,4 @al,8 3 5 @3gk,4 q @tr,m @hj,3 @ro,6 \
      q @ts,i @s,a 66 @2jz,j @24m,n @1e,7 28 @175,4 @ke,5 0 c @kh,6 1 d v 1m @118,f @3p,6 @1h,4 @263,5 v 1n @w,8 @2ar,4 @3k3,5 @s,a 67 @3n,17 @1e,6 2o \
      a @5t,4 @22e,4 n @2cx,5 @2mo,4 @6p,6 @w,5 4a 1l @156,l 9 @2nk,7 @x,3 6i @r9,p @35,c @1d,b 2r @19e,4 @3t4,8 4 1 7 @jp,6 @x,b 1n @43,5 @7t,4 n m 0 \
      2 2 8 7 @2km,4 @t,8 m @2xc,5 @e0,4 4 @3dg,4 @ld,8 3 4z 1v @2t7,c @2hm,5 @4t,8 @tx,6 b c e 4z 1v @2im,u @10,5 6m @8z,16 @1e,7 @4w,i @s,a 6t \
      @2vj,c @hs,7 @26,h 9 1 e 61 @31q,m @6x,a 61 @7q,s 61 @2jr,5 d @2jr,7 @1to,6 @277,6 @2j,4 7n a @t7,4 i @df,5 o a @2rb,i @2vy,5 @22,8 v 1 1 @1tz,4 \
      8 @21,4 0 @2lt,9 @pu,8 61 75 @20s,a @308,l @2th,4 61 7e d 1 @2ue,7 g @3r3,4 @11,i @1i3,5 71 1o @14z,r a d e 71 33 @1d5,p @10,9"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block005
