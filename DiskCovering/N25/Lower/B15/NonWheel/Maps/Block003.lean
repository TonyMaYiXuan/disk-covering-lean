module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block003

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5138,
    "4g 2h 6o 0 0 n 0 3 i j k l m n o a 3 4 3 9 4 5 4 9 5 6 5 9 6 7 6 9 7 8 8 9 1 2 2h t a 0 @v,3 0 h i j k f o g 0 2 0 6 0 7 0 8 0 9 2 3 2 9 @1f,i 2 \
      -1 4 aw 1m 0 @1,6 @2f,4 0 4 5 6 @q,3 8 7 8 9 -1 1 3 5 7 8 b d e aw 1n @x,8 0 @x,3 2 5 7 @t,d 74 4 1 i @s,3 n m l k j @45,8 @2o,a 7 9 8 9 @19,b \
      @16,4 0 4 @5d,5 @8,3 @15,4 6 7 7 8 1 3 aw k 2 @p,3 @o,7 @p,b 1 @2n,4 j @2n,9 @59,f @2l,e ay 1m 6 1 @4n,5 @18,4 @5k,4 5 7 @1w,4 @x,7 a @x,3 1n \
      @x,8 0 @x,3 2 5 6 6 @t,c @q,5 @4b,j ay l 4 @1i,4 @3l,5 @4b,d dq 1l 9 @7r,6 g h i j 0 4 1 2 1 3 2 3 3 4 8 @2b,6 d e dq 2r b 0 m @v,8 @w,4 @u,4 4 \
      7 @w,a 5d 9 0 0 8 m n @x,5 o a 1 2 1 @bo,a @65,7 @18,a 75 d 1 n 0 0 k j i h g 0 @18,f @7n,4 9 8 9 1 e g0 1r 7 1 k @76,8 @75,a 7 -1 5 8 9 b d e \
      g0 37 @s,5 @fz,6 0 5 3 5 @5n,8 @x,9 70 0 0 f @x,8 o c @fp,4 @fl,i 7 9 @1b,9 1r @1b,5 @1,3 @fs,5 @h2,4 @26,g n @26,9 b @22,k 8 @24,9 g6 1o @hw,f \
      @57,9 7 9 a @v,3 33 @57,c 6 3 4 @59,d @z,6 4s @x,3 f @l2,4 @33,4 f 0 2 @ky,o @3b,7 @1h,a @an,4 @1h,6 @9j,h @1h,l hg @4s,o 3 @v,6 3j 0 0 f g h i \
      @v,5 o f 0 1 @94,4 @2i,9 @2c,h @1h,6 id 23 @29,4 @3t,4 @8l,4 4 2 3 2 4 3 4 4 5 @v,3 5 8 9 d e ad 2z 3 @hw,9 i @74,4 4 5 4 6 @74,6 @f7,3 4 5 7 \
      @10,4 2i @10,7 @fa,4 0 @1r,5 @q2,4 @w,a 27 @w,6 0 @1w,5 @w,6 6 6 @w,b 2u a @jy,6 @9z,4 0 3 1 @j1,4 5 1 e ad 6s 3 @rk,4 @hp,6 o @aj,4 @he,a 1 gv \
      2f @bc,f @sb,5 @7j,7 4 6 9 b c e gv 2m @57,8 0 j 5 0 3 4 @n1,6 4 gz 7d @6p,8 @f2,5 @ae,e @1s,5 @7y,5 4 6 @re,4 gz 21 @2v,5 5 @je,7 @71,a @20,3 \
      28 5 @wp,8 0 3 @ws,6 1 4 hk 24 @l,5 @qy,6 @bm,a 1 3 hk 3l @ds,19 3 6 @ik,4 73 71 @73,5 0 j k 9 m n l 6 @3i,8 @10k,4 @8t,3 5 7 a @10,4 1g @es,7 0 \
      9 m n 0 1 7 8 1 8 73 1g 9 @vi,6 @b8,5 @j,4 1 @22,4 @mq,4 @22,6 7 0 6 0 8 @cp,d @24,7 7h @1k,5 j @5x,5 o @dn,4 @15n,6 e 73 3a @5a,5 j @q,5 @sl,7 \
      4 2 @b3,7 @is,a @1w,5 4t @lq,8 @17,4 b @lo,f @117,a @zg,4 b d e 79 1h @ys,5 0 0 m a k j 0 1 4 5 @3x,5 8 9 c e 79 1g c @5h,7 j k a @q,4 1 b 7c 1m \
      d @i,8 l m @101,6 @9s,4 @1f,4 @du,5 7c 1n @w,8 0 @w,3 2 @du,4 @s,a 0 @11p,n 7c 72 @tq,a d @1cs,j @yp,5 7k 1x 4 1 0 h g @os,5 j 0 3 1 2 2 4 4 5 \
      @5i,4 6 8 @2l,4 7k 20 @1aj,4 @v,a @jm,5 @v,b 71 @18r,8 a k j @co,i 6 @6n,4 7k 1g @7d,7 0 @7d,7 1 b 7k 8 a 0 @gv,5 @b6,4 0 2 4 5 @4v,4 7k 74 \
      @cq,8 a @cq,m 6 8 @36,4 7h @pf,a 4 @cq,b 5 7w 85 9 1 @p3,5 @t,4 o @l6,d @1jc,6 @52,3 4 @bf,6 7w @gq,i 7w @gq,i 8b 7a @f,5 @k9,7 @nf,j @rr,4 \
      @jy,5 8b @m4,b 3 @m4,b 4 8b 2i @o5,7 @15b,5 @q1,9 8t 24 @q1,8 @wq,d @4h,4 @9j,4 d e 8t @qy,9 a @3f,4 @h5,c @3f,b @qv,4 8t 2i @v6,l 8t @58,9 \
      @1t,4 7 @1p,e 1 9 8t 8z 3 1 0 g @yg,7 o @h,3 @jr,g 1 1 98 2g @10f,f @17j,a @3h,5 7 a c e 98 2d @w8,a @zj,6 @w,f 7j @8y,c @ht,f @5l,b @18,5 23 0 \
      1 0 0 @jo,6 2 @le,a @3t,3 25 @1x,a d 0 5 @100,a 1 e 98 28 @ly,4 @6z,4 0 0 b 0 2 @71,4 1 c 98 6m 3 1 h @55,8 o c @8s,6 @wa,i 1 1 an 1q @dt,7 \
      @1vn,g @f7,4 an 2b @pc,a @10f,d @z,b @vu,9 @66,5 @1ar,4 @2v,g @19,b @gw,i an @h,5 @1su,j b3 22 3 @3e,9 0 @3g,c @1q3,4 @26,5 b3 @57,i @s,a @2y,i \
      bc 1h @1b,8 @kw,7 @19,7 c e bc 1g 7 @19,7 n m 9 @lm,6 be 1o @1yr,f @r3,9 3 7 @ox,4 bi 1t @bt,4 @3f,4 @1tk,4 @tt,4 3 3 @jf,4 @u,3 @sy,4 bi 2p \
      @v,7 j @uu,4 @uo,a @v,8 87 @28b,6 g h @z,3 f 8 0 1 @28d,5 8 1 @20q,4 @1kh,7 @14,4 bi 1i @3p,4 3 @ux,6 @48,5 b bk 1x 9 1 @2e,4 @60,6 3 @1hm,9 3 6 \
      @6u,4 bk 20 9 1 l 0 @u,a @8g,9 @u,6 @7o,i c2 28 @o3,5 @w1,5 n 0 @4m,9 @ow,6 c2 21 @nq,7 @pw,5 5 @22v,8 @nu,4 c2 7k 0 1 0 n c @y3,4 h g o 7 \
      @181,5 @1j2,a b cd 23 @ib,5 @23j,5 m @24h,e 6 7 b c e da @1p1,b d @sb,a 1 e da 2d @179,5 @1r9,5 a @9j,8 1 b da 88 @10q,4 @3u,7 o @1ro,a @r5,8 9 \
      @1m,3 7y @4q,8 @rw,4 @24o,b 4 5 @r3,9 9 e5 83 5 @mf,4 @aj,6 o b @2n,4 @26v,8 @1i6,d 4 6 7 b d e5 27 @2ey,4 @19o,5 @ya,4 @xj,7 1 e5 2i @n,6 \
      @1lm,7 @aq,6 @n,3 2k @yt,7 @o,5 @n,8 4 e5 30 @zg,l e5 5r @4u,5 @1y,6 @5t,7 @1fm,g @3q,6 e @50,b 2 h o a @4y,k 1 1 e6 80 @1zv,6 @p2,6 d @1zv,8 \
      @ad,4 @2ly,6 @p8,c @2g,4 c e e6 2s @18j,a @1tr,4 @4x,7 e6 84 @33,4 @om,5 g h f a 0 1 0 3 @ih,4 @e1,6 @po,7 e e6 60 5 @1f3,5 @1p,5 @5b,k 8 @90,6 \
      @2u,3 @27,c @bb,8 @45,a @1of,6 e9 7h d @3v,4 @ml,6 o @fj,4 @v,4 @p,4 @21m,b @4k,6 6 6 8 1 4 e9 @235,b @57,b e9 2k 5 @kg,5 @o,5 @be,a e9 30 @n,7 \
      @1y,4 @1x,9 1 @39,d i @is,5 @15p,4 1 e ea @1c8,b h @1c8,a @jh,4 4 @lz,4 ea 7d @w,9 g h @71,8 @2iv,e @16,6 ea 14 c 1 m l 0 i h 2 @1oh,4 4 2 3 3 \
      @g3,7 ea 7a @1u,4 @hz,8 @n2,7 @1q,8 1 e ec @22i,b h @yg,a 4 @1d6,4 eg 5s @pd,9 @2mi,4 @2pb,i @2qn,a 4 @fy,4 26 v 0 0 1 @ew,8 0 @fy,a @2jo,8 \
      @18,5 2 @1fq,6 @18,c f 0 a 0 2 0 3 @2nv,4 @e3,c @18,a 7s @d4,9 h @19c,9 @37a,i @1c,a @295,q 26 @295,k 26 6t 1 1 h @1bz,7 3 o b @28a,m 1 2 30 2f \
      @2in,r 2 4 6 7 9 c e 30 24 @wd,a b @wd,a 1 c 30 4a @w6,8 @mt,5 @2b4,q @23,a 28 @1i7,5 @135,5 1 @1wy,4 5 7 @3o,3 2m @1i3,8 0 m d 0 @8d,6 7 1 e 30 \
      6c @hf,4 @2m,6 d @qg,4 @2k,g @l6,4 30 6q @1fi,4 @3g9,8 @2zd,p @2t,3 8f @4r,5 @tt,8 @2r6,6 @1po,d -1 30 8z 7 @93,7 @35i,4 @35e,b @zk,a 30 95 5 \
      @2ec,7 @c6,4 @1y,k 7 30 95 6 1 0 i @aj,4 @rf,5 @z,j 4 30 95 @248,6 @3z,5 @z,l c 30 2i 8 @7o,4 d @3w,5 0 3 @z,3 8 @aa,4 4s 2z @2bl,5 @7p,6 0 6 \
      @gq,6 @c1,6 @9w,3 3 7 @1ek,4 4s 2i @10,7 @o3,4 @mu,5 @ho,5 @w,a 6g @ey,a h @2qo,8 @c4,h @1a,c @x4,4 @1a,6 d @e5,4 @w2,6 @1e,p 7o @3cc,m @1wj,4 \
      @1ee,5 7o 34 @dr,7 @3a5,6 @1yn,c @w,6 28 2 1 @e2,4 m l @jz,5 @kk,6 7o a @185,5 @18r,6 @l,7 1 7o 4z @7h,7 @n,4 @15m,m @2e,9 b2 @46,p 3 @w,6 7a \
      @1qb,5 @13o,5 l @ur,g @wh,4 @12,4 b2 @3q,k b2 @4w,b 4 @l,7 3"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block003
