module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block000

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨5473,
    "4g bl 1j 9 1 0 0 j i h 2 1 n m 0 3 2 3 3 4 7 8 8 -1 1 3 6 a b c e g1 1i 0 @1,3 3 0 0 k l m n 0 3 5 6 6 7 7 8 7 -1 5 7 a c d e ev @t,k @1n,3 2 \
      @u,5 bt 1j @u,4 h i j 7 7 @u,4 @2h,6 9 @2h,4 8 @v,4 4q 1i 4 1 0 0 @3,3 m l k j 0 3 4 5 @1r,4 9 -1 2 3 5 @7,3 c e e @2k,m 2 @3e,6 6q 1i 1 1 0 0 d \
      @u,3 j i h @2k,6 4 5 @u,3 3 4 6 9 b e 1f 1i c @1p,4 0 0 i j k l 0 @s,5 5 6 @2j,3 4 7 9 a b d e 9g 1i 9 @s,3 @z,3 g h i j 0 3 1 2 @1r,4 @49,3 4 6 \
      7 8 a b e 6v @5y,n @3e,6 3d 1i 6 1 @u,5 n m l k @u,8 @2k,4 5 @7,3 b e s 1i a 0 @49,5 h i j @v,3 @49,6 @v,3 @u,5 c e ip 8f @u,3 g h 0 @s,3 m n o \
      9 1 2 1 9 2 9 4 5 4 9 5 9 7 8 7 9 8 9 1 -1 ip 95 @z,5 4 @z,q 2 ip 95 1 1 0 n m a k j 0 h g @z,l e ip 95 5 0 0 j k 9 m n 0 g h @z,l 7 ip 95 6 1 0 \
      h g 0 n m 0 k j @z,l 4 ip 95 a 0 0 @1v,5 0 j k @z,l c ip 95 b 1 0 k j 5 @21,5 @z,l 9 bb 7o 0 0 f @a4,4 @9d,4 o e 0 1 0 8 0 9 @ae,4 2 9 3 4 3 \
      @19,6 6 6 7 6 9 @f3,6 @at,4 d e bb 1g @cj,6 0 0 @5g,4 1 7 8 1 8 bb 1g @iy,4 @1,5 n m @j,5 1 @2j,d i b 0 1 0 3 0 8 @cx,6 3 6 @gj,6 @2d,d 83 9 1 l \
      k 0 i @4t,6 b @4t,5 @3q,4 9 5 6 5 9 @3m,6 7 9 1 e c3 21 @cl,4 @f4,6 k 0 5 1 2 1 @cp,7 @r,3 2f @gr,5 @q,5 a @r,4 @2z,5 5 @r,3 b c3 7h 2 @r,4 \
      @c8,5 0 o 4 @5z,4 7 8 8 9 1 1 c3 28 @ll,5 @q,4 0 d 0 2 2 @21,6 7s @56,8 @dj,4 @7p,4 7 @7r,6 @43,7 @7t,5 @90,7 @ms,5 9 c e @2q,d l @2q,4 6 6 8 \
      @7b,4 c3 7k 0 @ep,b 8 @at,e 8 9 @4c,3 7q @51,9 m n o a @2u,a @4m,6 @bs,6 f1 @ab,i f1 @ab,i f1 82 @55,4 @h,3 @gt,4 l 6 0 1 0 6 0 8 @a1,6 1 a f1 \
      82 @9t,5 0 0 @9t,4 f @t,e e f1 5y @l9,v @bt,3 2 @bt,6 bx 23 3 @6h,5 l m 0 0 2 0 @6i,5 @1y,4 1 1 bx 2c @77,7 @po,4 0 5 @df,6 @79,6 ib 23 5 @46,4 \
      @p,5 4 0 4 5 6 5 7 @3c,5 3 ht 13 d 0 n @pd,5 @27,4 7 2 3 2 8 @sz,6 @v,4 4 -1 8 a c ht w @y,r 1 e ht 8a @55,8 @jl,4 c @55,b @fr,b @qk,4 ht 8h \
      @15,12 3 ht 8i @15,12 6 ht 8j @15,12 8 ht 8k @15,12 a ht 8l @15,12 c ht 8m @15,12 e fb 2f @b8,p 54 1m @ne,6 @zz,6 4 @ml,8 @15z,4 6 @101,5 54 6o \
      0 @ai,7 a m n l 8 @qh,8 @dr,5 8 @169,5 @l7,6 @14,4 f @14,9 9 @gn,4 @18,c @16,c 4i @34,9 @kr,4 @va,d @h4,9 @3j,9 88 @11m,4 0 c a @18o,4 l 7 @3j,e \
      1 b 54 6m @3a,c a @3a,g @1ar,7 3 6 8 @23,4 72 c 0 m @o5,8 @o3,c @3g,9 9 1 b bd 1m @ni,7 @8c,5 4 @89,8 @rm,4 7 8 b d e bd 1n @w,8 @rn,4 2 5 \
      @1a2,6 @s,7 72 2 0 g @9z,8 o a 1 @b0,k 1 bd 88 3 0 0 i @2n,6 2 f 7 0 3 0 6 @ux,4 @ju,7 1 hw 23 2 1 @1bv,7 @mc,6 @bt,7 3 hw @x0,k hw 3p @ty,8 \
      @ea,4 f @5v,h @3g,d 7 -1 @ao,6 im 8d @1h,6 @3o,5 @fr,7 @12c,h @ml,4 im 8x @15,12 8 im 8x 7 1 @14k,7 l k @15,r e im 8w @4w,17 1 2 im 8w @2g,6 f \
      @2g,5 f @1aw,8 @2m,n 5 im 8y @2m,18 a im 8y @2m,18 c 4m 1k @1qq,4 @1ho,5 4 h 0 @1n3,5 @gr,3 @iu,6 4m 1g @na,7 0 @1li,4 1 4 5 1 3 4m 82 a 0 @x8,4 \
      0 @1m1,4 i 6 @1dd,c 1 5 4m 7h 3 @14m,4 @25,6 @1ai,b 5 4m 74 @k0,4 @g4,4 @k0,4 7 @k0,4 @ju,a @1vg,6 @jv,4 au 71 @ph,4 @1mo,7 l @kt,9 @fe,4 @1fw,4 \
      5 7 @143,4 au @17y,i au @17y,i au 8 @j,3 k j 4 @i,5 @5z,6 1 3 @2o,4 @3r,6 @2o,4 @3r,h @2q,9 74 4 1 i @24,5 9 k j l 7 @6a,a @3t,a @m0,4 au @1l0,6 \
      4 @1l0,13 au 7h @4k,5 @1if,h e au 7n @1kj,9 @i8,d 4 3 5 @1ho,b @1b9,4 @3d,8 7q 4 @1tt,7 9 k j @1h2,j a av 1h @r2,8 @83,7 @64,8 c e av 1g 7 @8b,7 \
      n m 9 @8u,6 ax 1o @21m,4 @i,5 l k @po,a @34,8 c e ax 1o d @1f,6 @1bb,5 @1ed,9 @x,b j @f8,7 @1dw,6 @1c1,9 3 ax j @298,4 @2h,5 @z,3 @p,a 1 ax 82 6 \
      1 @bh,4 @nv,6 @au,4 @1vv,9 @l1,6 ax 82 @1ei,4 @38,7 @x,8 @je,8 @8m,4 bu @ef,i bu @ef,i ci 23 @57,4 @29c,5 0 m 0 4 @1ua,8 @2dq,5 7 @kj,4 ci 2c \
      @1ug,p ci 7t @p,9 m n @1x1,b @oo,7 @vy,8 @22,4 @20,3 @1rd,8 8 @19,4 @1u7,b @1rb,a ci 7i d 1 n @2ey,6 g @11k,4 @149,h @5z,4 e3 80 0 1 @qi,5 \
      @256,4 i a @gl,b @gj,d 4 @ps,5 e3 84 2 0 g h 5 @ag,6 f 8 @1rq,6 1 2 @9z,a e3 @1zv,o e3 @q2,b 5 @p,b 4 @2b,d @gs,6 @l8,7 @1m,8 @4h,8 7 @4h,4 9 \
      @4h,c @3a,7 6 @2l,d @20f,b 4 @3z,d @p,b 1 e3 @214,w e3 7q @x,7 @3a,4 o 7 @x,6 @2cq,9 6 @v,3 @am,4 5 @bv,6 @1s,b @ak,8 e3 7y @x,l @2ek,a fx 28 \
      @1xh,5 @49,4 0 3 @1dt,6 1 4 fx 64 @1oq,11 @2uy,4 4 @pl,4 ic 12 @1ky,7 @lk,5 @1yp,k ic y @y,r 1 3 ic 11 @v,s e ic 8p @1nn,6 @1bu,6 @1nn,6 @1bq,h \
      ic 8n @1mk,6 @1cv,7 @16m,4 @15,l 3 ic 8q @15,12 a ic 8r 0 0 f f @15,y c ic 8s @1ga,12 e ic 8b @2h1,6 @15,6 @1b8,w -1 ic 8o @1b,c d @1f1,s h2 2q \
      @sg,5 @8z,7 6 @2g9,5 @ih,7 7 -1 4 @35u,4 e h2 2q @in,7 l k j i @z,6 @2b8,8 @z,9 1y @1y,f @sy,4 @1y,f 1y @1y,j @116,6 @z,9 14 7 1 @s,3 @mm,5 0 0 \
      @1sk,4 @cu,b 6 -1 @10,7 b @hg,4 @dw,5 @du,h 6 @21,6 h2 1b @20,5 @140,6 o b @1kp,n 4 h2 1b @23,5 @399,6 @13,p e h2 89 @bp,4 g @1n3,7 c 1 @1mx,o \
      -1 h2 z @5b,r @33,3 z @56,r @2v,3 8g @1py,18 8 h2 8g 3 1 0 @1pw,6 j i @eq,9 @1r9,p hr 3o @202,1c b c e io 8z @1h,4 0 i j 0 @1h,4 @2m,8 @1wb,d io \
      90 @2ud,5 @z,7 c @3r,d @h4,d io 94 @194,8 @kr,e @15,g e io 8e @31s,7 @15,5 @kr,g @1b,g -1 io 91 @1b,18 7 io 92 @1b,18 a io 93 @1b,18 c bw @2n5,q \
      bw @10w,b 4 @10w,7 3 bw 8f @146,5 0 @3kw,q -1 bw 95 @z,5 9 @z,q d bw 95 4 @38,4 8 @3lv,q 6 bw 95 9 @3kw,v b bw 95 a @1z5,5 @3kw,q 8 bw 95 e \
      @ck,4 3 @3qq,q 1 bw 95 5 @3os,v 3 c5 @2jf,o c5 25 @8u,p c5 @3gl,1f c5 @3kt,q c5 @2md,k"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block000
