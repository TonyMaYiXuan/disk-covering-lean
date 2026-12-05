module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block000

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨8196,
    "1a 0 b 0 0 6 7 @4,3 8 0 2 3 5 0 2 4 5 0 3 4 6 0 3 5 6 1 6 1 4 5 6 3 a 0 a @z,3 b 0 2 8 0 0 1 @3,3 2 0 0 2 3 0 0 4 5 7 @x,3 5 6 7 5 c 0 c d 0 0 d \
      e 0 0 e 3 2 2 0 3 4 @t,4 0 0 5 6 8 0 6 7 8 1 a @2o,4 1 6 1 1 2 4 e 6 @2z,5 7 8 0 0 8 9 0 0 9 @r,3 a e 2 8 @t,4 3 @t,r 2 @t,p @4z,4 @x,3 3 4 5 \
      @c,3 @p,9 @4r,c @5o,4 4 5 @4,4 7 0 5 7 8 2 8 1 4 @3u,g e 3 7 @m,5 @2u,e @m,7 @3g,f @m,4 @39,5 4 @39,5 9 0 9 0 @i,4 @32,7 @m,5 6 @m,g 0 4 6 7 \
      @7i,4 3 @a2,a 1 2 4 0 1 3 4 0 2 @4,5 5 @a6,4 @4i,6 @s,3 5 7 @8o,5 4 @8o,3l @e8,6 4 b @e4,i 3 4 0 @t,5 7 @t,n @5g,4 5 @a2,3f 6 @8s,5 @9y,g @6p,2n \
      7 g 1 c @bx,i 1 0 1 7 9 @5,3 @18,b 4 5 0 @mw,e @1k,4 @bv,g @1k,11 d 0 e @3r,4 @t,3 @1o,1d @i3,8 1 5 @50,7 5 6 1 @2m,f @q,3 @46,5 @q,h @tl,8 \
      @bf,6 1 @9d,7 @ax,9 @96,9 @u3,r @kq,c 8 e 1 5 0 9 a 1 @53,e @1t,7 @4n,8 @gc,d d 3 @7,3 @4j,4 @gc,d @m,8 @4f,y @3m,5 @fg,6 @3u,6 6 7 8 9 e 1 4 \
      @3m,4 a @2b,4 @1i,9 a @89,a @3m,1f @11m,8 @w2,a @34,a a d @9t,9 @cb,7 1 @n,4 0 0 e 0 1 @3u,4 @c,4 @d7,e @1c,j 8 @1c,7 @q,g @9i,4 @22,8 @c,5 \
      @f9,f @4g,a @4k,6 @4g,f b @7g,5 @3y,5 @c8,5 7 3 3 4 @2g,5 @m,4 @2i,4 @m,d @o8,8 1 5 @i7,9 7 @xn,4 @fp,4 6 d @7k,f @34,g @ee,5 @4m,8 @2g,e c e \
      @kh,b 7 @xw,c @bs,6 @pq,d @qh,7 c 0 @jj,9 @5e,1f @4o,j @fc,5 @1d5,6 @5o,7 @n0,4 @1q,5 5 2 3 0 5 6 @1d5,5 @5d,m d e 1 6 1 0 2 8 b 3 @1ed,b 0 0 6 \
      a 2 6 @m1,5 @gq,h c @g0,4 @5c,a @d0,7 @m,f @cq,7 @1x,8 @ny,4 @m,5 5 @84,c @ku,5 @1jc,14 @p9,c f g @5d,4 @87,4 @54,4 @1l,5 9 @10t,6 b 0 1 5 0 b c \
      1 @5u,e @t6,7 @md,l @16b,10 @xm,c @51,5 @16b,a 8 @i,7 @16b,v @qz,9 @5g,9 g @he,4 @y,3 @44,7 @1fn,1r @124,e @189,a @18y,11 5 @aj,8 @af,v h i \
      @18d,4s @10q,6 @12,6 @76,a @f3,z @19p,1n @jy,1h i g @4r,p @19t,n @l6,6 c @l6,6 @2t,7 c @16t,20 @19x,h j b @iy,8 @iu,3g @275,c k @16j,5 @xg,e b \
      @5a,4 @ni,l b 2 6 @12s,d @4o,d @t,g @s0,d @t,5 @4h,7 @1ev,j @ci,9 l d @1hd,2g m a @yy,c 0 3 9 @16d,4 @yy,8 @y0,24 @24b,19 n 9 @46,5 @mh,8 @2c,9 \
      d 2 @6n,6 @1ka,f @p,a @3q,25 o i @mw,c @sp,6 @80,4 @8e,n @1qh,22 @1i7,7 @1c,i @tz,1c @1sj,1k @8e,m @250,19 p @216,7 @8t,m @uz,g @83,n @sv,l \
      @do,8 @sv,l @eh,a @67,1h @wv,g q h @sp,m @dp,5p @10a,6 @1r5,9 @d3,e @23t,j r @7p,5 @22l,8 @1p,a @7p,1e 0 8 9 1 @23l,c @26,8 @2cl,s @1g,7 @220,9 \
      @1g,p @73,14 @2a,6 @24a,b @5w,9 @114,n t d @24y,4 @kb,e 7 2 @284,6 @1g7,4 @25r,10 @2en,9 @xe,6 @245,f @24r,o @17e,i u f @3w,13 @l,b @dl,9 @3w,11 \
      @1b0,c @1o7,19 v @4b,v @1no,t @44,16 @264,k w @1j4,7 c @6x,8 @1hi,8 @2m,p @1f8,9 @3,3 @1hq,w x f @17c,19 6 @ki,e @7d,d @t,5 @hl,b @86,e @78,x \
      @148,1v 1 6 @l7,e @3m,d y @6i,t @151,h @6i,39 @e8,g @5t,t z @1y1,b @bp,27 @22p,6 @336,d @al,a @22p,a @12f,16 @5l,t 10 @2c4,7 @138,h @2j5,5 @y0,f \
      @36,9 c @o,3 @ly,6 @wr,a @34l,a @79,1v @3ct,10 @ns,l @6l,t 11 b @c6,1f @bd,2c 7 8 12 @uy,g @2d,4 c 2 @og,4 @g1,25 c 2 6 @4sx,a @wj,u @8r,t 13 \
      @2q4,5 @qq,q 0 3 a @9d,4 @132,8 @12u,10 @3kl,7 @oi,6 14 @i0,d @2o,6 @2a,4 @2o,m @1l4,6 9 @3pp,f @m,5 @8,4 @38,e @gk,x @1js,6 @1k,h @3tz,v 15 \
      @1j2,7 @4y,c 8 2 4 @3ti,9 @1f6,5 @55,4 @l,b @1b2,o @4vv,s 16 @1dr,7 @2w,1g 1 5 @ge,k 8 2 4 @p,5 @do,h @1u,4 @42,h @fh,n 5 @fh,k 8 2 4 17 @1xx,6 \
      3 e 5 @3c6,i 2 @m,i @3wz,15 @29,k @3xl,2l @1lc,k 18 @2q2,6 @3w,h @2ue,5 @69,m @3xi,12 @66,r @3y4,3g 19 @3y4,3u @572,6 @3y4,j @572,y @5s,a 1a n \
      @il,n d @3zj,10 @3m,8 @qs,7 @3zn,b @417,1h d @417,10 @38,q @42v,3r @l2,m @2y5,b @5e,a @lo,1l @2x1,p @3yu,r @dw,9 1b @37l,d @h3,b @3re,1y @41y,h"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block000
