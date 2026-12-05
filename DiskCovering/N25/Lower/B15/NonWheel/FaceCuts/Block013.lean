module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block013

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨18473,
    "1c hc i 1 4 1 0 1 3 e 5 1 5 6 7 5 c 0 c d 0 0 d e 0 0 0 1 7 @q,4 2 @q,j 2 8 0 0 6 7 @4,3 @8,3 7 8 1 4 1 1 2 4 0 6 @j,5 7 @j,3 8 0 3 @7,3 1 2 @q,5 \
      3 @q,j 7 8 1 3 1 2 3 5 1 8 @i,7 0 @3m,4 1 2 4 @i,d 0 4 5 7 0 4 6 7 0 5 6 8 0 5 @k,3 6 7 8 hd h @48,4 @3m,c 1 6 @3i,g 9 0 0 9 a 0 0 a @11,4 @3p,4 \
      @x,3 @3p,e @x,d 7 8 1 5 @3w,8 @p,c @43,4 @p,3 @43,6 @p,i 3 4 6 3 a @h,9 0 1 2 0 0 2 3 @p,5 5 @p,l 6 1 4 5 6 4 @p,i 0 3 4 @t,6 7 4 b 0 b @t,j \
      @72,c he j @bw,1o 1 d 0 @h,3 @8e,i 1 @9,3 9 1 @38,d 4 5 0 @20,e @1o,8 @95,g @1o,10 @at,4 @a0,5 4 @a0,c @e0,9 @m,3 @9x,a @m,9 6 @9u,8 b 0 @7r,h \
      @t,4 @9y,6 @t,j @fq,k hf @fq,5 1 5 1 0 2 8 c 4 0 3 @if,4 @1t,a c @3o,4 @q,5 @bo,8 @m,6 @8o,9 5 0 9 a 1 @6i,e @4e,6 @q,m @2i,4 1 5 1 1 @30,p @q,5 \
      @30,f @80,1b @6e,b @6i,6 6 7 8 hg h @f2,m @ey,z @qq,d b 2 6 @9i,6 @qq,h @q,8 1 6 @mq,g @ax,b @t,4 @mu,e @bq,c 3 4 6 0 3 5 6 @ls,7 @kz,n @65,4 \
      @cf,b hh @l3,1q 6 @it,m 0 5 9 2 5 1 4 1 6 7 8 8 @ly,g @6y,6 @q,7 @l0,d 1 @5,3 2 3 5 0 @6b,4 @is,21 hi g @ye,g @120,5 3 @46,5 7 @11w,f @m,3 3 \
      @m,f @fw,7 4 1 @m,c @11w,7 @12e,e @m6,k hj @11w,i @ji,4 @2s,9 @11s,g @t,3 @3l,a @11o,g @ey,4 @3s,9 @11s,j @12h,o @11s,39 hk i @6y,h 4 @fh,6 \
      @5i,e @m8,7 @5y,b @1cy,f @q,h @z2,3g hl o @mn,8 @m,3 @13g,5 6 d @mn,g @q,e @10a,1c 1 5 0 c d 1 @1g,7 @nf,5 @26,9 @94,u @11m,1g @ak,l @128,1c \
      @4y,7 @1g,6 @4y,d @ci,1y @aw,k hm f @gq,d @r2,9 @128,d @r2,9 @m,8 @qy,a @14,9 @11x,7 @12q,p @11x,1h hn n @fa,m @1ka,6 @38,5 @qy,h @k,3 7 a 2 \
      @11h,e @g8,e 0 a b 1 @12,e @43,6 @hk,n 6 @g4,e @19i,b @1hb,b @gb,5 a @gb,4 @75,b @m,a @19o,c @fh,a d 3 6 7 @l1,5 @3,3 @203,5 @2v,o @e8,a @1f,d \
      @7a,s 1 7 8 @7a,u @y,7 1 2 @51,g @q,d @55,d @8q,6 @2i,d @ct,7 @d9,7 @gy,k ho h @8y,4 @ck,8 @5z,6 c 2 6 @1kp,9 @9r,4 @t,p @s4,8 @7p,d @x,4 @16t,h \
      @1i,b @7w,5 @os,8 @1m,g @17e,a @1e,g @17a,9 @p,f @kb,e @t,j @72,b @76,6 @72,b hp @1fa,h @1bs,2f @1kh,4 @143,5 5 3 9 @p,e @1bb,b @1c0,m @1bb,1t \
      hq j @1b7,15 @11z,g 5 3 9 @1bt,1j @1rt,5 @l9,f @1rp,29 hr x 1 d @jh,g 8 0 @3g,a @17l,e @27d,9 @251,b @1cz,n d @l2,g @2e,17 @1o,13 @19t,c @293,g \
      @11r,g @o7,k @42,n @gw,9 @1bp,7 c @1o,17 @1dv,c @1jj,q @2a,17 @1l3,2j @j0,m @1lp,q @1kz,m d @w7,k @9m,15 @1o,16 @9m,e @1o7,o @2a,17 @1pr,2h \
      @qg,r @ou,g hs @2st,6 @1ih,7 @82,b @3ff,i @105,f @rf,8 @3ff,a @x,m @4q,4 @1cf,8 @2o,a @4m,v @1qi,1c ht z @ud,12 @1g0,b @ud,x 1 c @3e0,9 @1ry,1a \
      @1k,7 @7m,g @1k,x @1v6,1o @cl,l @1vs,r @yp,11 @8e,q @yp,27 3 @uv,b @30,5 @ur,z @3pi,a @8a,f @1zj,4 @5e,v @3pi,a @1o,1e @eu,o @1zi,x @1k,b 6 7 1 \
      @8q,d @xt,1m @2fi,4 @8q,k @tv,k @3m,7 @6u,5 @3m,e 3 @3c4,b @5y,5 @260,1p @s1,m @256,p @sr,12 @xl,g hu @3qe,9 @lm,i @im,j @1bt,7 @9w,a c @2c,4 \
      @yp,l @245,g @13u,7 @1n,e @z7,e @1f,i @5u,12 @24s,d hv g @qu,c @9o,6 a 3 @3a,4 @11h,5 0 6 7 @1fl,k 6 @1g7,i @14f,21 @3o,b @1yv,c 5 @1y2,o 3 4 \
      @14i,16 hw s @14i,k @4ek,6 @6i,4 @qq,w @1o,p @3xf,f @166,15 @ak,l @10o,k @2w,18 @i2,s @9k,5 @1wr,b @6u,5 0 1 @1,3 @bh,c @e2,19 @1tn,7 @4c,c \
      @c0,6 @10u,3d @333,7 @3y,f @zw,q @my,5 9 @4q,f @oz,a @8k,e @y8,p @1y,9 @96,f @ka,r @vc,o hx @3ds,o @fk,5 b @yu,a @lw,5 @vy,18 @dw,1d @da,8 @m6,b \
      @9c,7 @em,1c @ao,1l @5c,e @ao,1g @8i,g @106,w hy @49o,i @4p5,l 8 2 4 @ih,5 @55,4 @57t,5 @i8,4 @4k1,9 @3vr,g @34a,8 @2wy,1x 1 6 @1tn,m @45,5 hz \
      @3a6,5 @3qa,a @4o,8 @1j9,b @61,15 @3pd,a @1y,k @6q,x @54,19 i0 @3mc,6 @102,d @3a,c @4v9,c @ac,b @4j,4 @o5,e @1h,b @3fi,7 @43i,n @4i,4 @2d4,1c \
      @5f,t i1 i @5f,t @b8,12 @41i,a @55,c @b1,10 @7f,t @vr,w @61,t i2 f @27m,8 @2c,7 @3vz,b @4b,5 @1zq,7 @u,b @40,6 @5h,7 @3tt,k @am,b @oz,g @3w,t i3 \
      @1py,s 6 @1jg,i @7a,9 @t,5 @qv,10 @14o,m @gc,x @1pn,22 i4 @5mg,6 @1lp,i @1jf,m @6t,1l @h8,m @1fn,m @dj,5 @1ef,l @8j,r @13r,7 @23b,9 @2s,6 @i2,v \
      i5 i @1bd,4 @72,e 9 2 4 @4i0,7 @75,7 @h,7 @1qn,h @6f,d 9 2 4 @p,5 @74,h @p,4 @zg,5 @1n3,e @2f,a @6l,4 @4fi,9 @30,f @6o,5 @4lt,8 @1m,h 2 @e,3 \
      @kb,e @65,5 1 6 1 5 6 @k3,o @t,4 @kw,p @lp,6 @91,6 @4t,h i6 o @3tm,4 1 3 e @6jh,10 4 @68t,d @9w,4 @1k,4 5 6 1 @q,f @1of,6 @4x,4 7 6 @644,e \
      @3wm,4 @30,1j @1k,5 @30,l @q,4 @30,g @6rh,j 3 @6pt,11 4 5 @6rh,j @1o,14 @4a,g @5u9,4t @4v5,b i7 p @ck,8 @6u,6 @57l,9 @5u1,a @q,f @4ai,e @4b8,13 \
      @5u5,31 @cq,a @35l,e @5ur,w @47a,13 @5uv,37 i8 f @5dx,7 @6w5,c @2iy,b @5dx,6 @t,m @6yt,h @ki,9 @5vz,9 @5x3,m @5wl,1m @57,c i9 t @vr,18 @pf,d \
      @xb,47 @4k,g @yv,2s @1c,9 @3uo,e @p,3 @zl,4d @qh,g @5in,6 @79q,8 @2y,b @5j9,3x @ji,7 ia w @ol,e @3k,8 d 2 @10i,a @op,d @x,f @4fq,1p @12d,q \
      @5f5,3u @5ej,2x @15d,n @g8,15 @4hy,1p @17n,q @5gh,3u @5fv,2p ib r @11y,1c @uo,o @56a,m @2a,f @57y,19 @3y,j @57y,j @12o,30 @4ui,m @12o,12 @1o,o \
      @50,f @l8,k @4m4,1q @506,19 @5o,k @1o,16 @5o,f @5tv,1l @im,8 ic y @390,4 @hw,9 @5o2,b @5r6,10 @31m,4 5 @5e0,12 @5ra,11 @5su,10 @38,q @5ui,3n \
      @3i8,4 @98,e @lq,p @1d0,1p @4fu,b @7k,a @192,10 @174,17 @ee,o @k2,k @ee,14 @5se,3a @4iw,b @8e,h @16i,k @5rs,2s @5r2,1h id g @1ug,a a 2 @3ks,a \
      @2j1,b @jb,k @19,5 @1v5,a @1m,j @5n1,1d @2ku,9 @25,9 @3yx,6 @11j,y @8e,k @1z,6 @5n1,14 @7i,8 ie n @7i,2f @8ft,i @11,b @5hw,2p @5ek,m @qi,m \
      @54i,1c @8iz,h @61,c @53z,m @c3,10 @j4,o if r @2wy,3i @2a,d @1vq,p @2x2,3m @4o,g @1v4,n @2x6,4l @2wk,10 @5hr,2t @hw,7 ig n @es,1g @29w,1p @288,z \
      @du,2s @28c,3a @544,o @7e,b @5kg,14 @cj,8 ih r @48a,c @yt,4 7 @1vp,s @48s,b @18,b @1vt,r @1jx,d @47,f c @o,3 @1o9,g @2e,b @1xh,29 @5nm,u @ab,q \
      @5i,x @1tr,h @5i,d @1ul,27 @532,d @9pl,6 @5i,e @ev,k @1vb,7 @5g,b @19b,v ii k @75d,7 @x9,f @59g,i @23p,l @1o,m @10l,m @1o,g @ur,34 @78x,6 @4s,1l \
      @vt,1c @1zk,5 @uv,3b @6ew,f @5xr,1r @fg,8 ij @alr,d @2s,1e @5zm,o @1ac,6 @t,o @88y,5 @b3,4 @t,9 5 2 2 @9wa,6 @6p,b @699,8 @t,4 @68u,m @p,6 @pl,9 \
      ik u @4re,4l @q,4 8 b 3 @tx,e 1 5 0 b c @8u6,4 @q,3 @4k,e @q,m @30,4 @4tg,92 @4su,2j 2 3 5 2 9 @1x6,b 1 2 @5gj,7 @m,h @1xs,1t il @1xs,f @i4,1p \
      @m,7 @119,e @iq,s @ew,2d @42c,2b @auu,9 @aq,5 @yd,g @ax,6 @bj,7 @t,j @1vl,g im u @3za,i @9i,5 @1o5,9 @2b,5 @32,f @1tn,4 1 8 c @90,9 @3um,o @1o,6 \
      @3x,e @1o,v @3u0,4h @344,a @7q,a @m,e @6o,8 @3v8,19 @35c,q @3p0,9 @fo,8 @3si,3i @dq2,6 0 @3co,4 @34,d @7i,6 @q,m @7m,5 @1yj,n in o @34q,1l \
      @sa,2b @2pq,25 @2zm,14 @94,g 4 @dd6,8 @rm,1w"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block013
