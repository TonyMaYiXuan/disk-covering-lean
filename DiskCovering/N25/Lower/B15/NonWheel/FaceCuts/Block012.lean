module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block012

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨12419,
    "1b g0 h 0 0 1 7 1 6 1 0 2 8 b 3 0 3 4 0 0 4 5 0 0 5 6 0 0 6 a 2 6 0 a b 0 @a,3 7 @4,3 8 1 4 1 0 7 8 9 1 1 2 3 5 1 7 @b,3 0 0 8 9 0 @m,a 4 @m,e \
      @h,3 0 6 @1x,a b 0 2 8 1 6 @m,3 @2v,o @1f,4 @o,3 @1f,f 0 1 7 8 0 3 4 6 0 3 5 6 1 6 1 4 5 6 3 a @t,a 0 1 @3,3 2 0 0 2 3 @28,4 7 0 5 6 8 0 5 7 8 0 \
      6 7 8 g2 k @61,5 4 @61,6 @1l,5 9 0 9 a 0 @2z,5 5 0 b c 1 @6r,e 1 5 6 7 5 c @6k,8 0 0 7 @6o,4 @5g,7 @j,3 @60,5 0 3 @m,7 @2a,o @66,d @2a,6 @5z,a \
      @1y,c @5z,4 1 3 @96,5 8 @i,7 0 1 0 @i,4 4 @i,e 4 1 3 4 5 2 @i,b @6o,4 @m,5 6 2 9 0 9 @m,c @76,5 4 6 @7a,d g3 @db,5 0 @8c,5 @cm,7 @as,4 @40,d 9 0 \
      @5i,6 @a6,5 @bp,6 @4x,e @x,d 7 8 1 5 @54,8 @p,c @4t,4 @p,3 @5b,6 @p,g 6 @5i,8 @p,f @53,5 3 4 6 1 5 @d6,8 @d2,v g4 i @d2,5 @cg,x 1 d 0 e 0 0 \
      @6i,i @j0,6 @2m,9 @1o,e c d 0 0 d e 0 @1o,8 @79,g @1o,11 @lq,7 @bq,5 @6s,9 @f2,q @9c,5 4 @9c,c @e2,b @99,b @dk,9 @ln,1g g5 @ro,6 @ln,5 c @jd,6 \
      @1l,7 c @rh,h @55,h 9 a 1 @6x,e @1s,6 @lj,6 @26,h @5r,1j @jf,b @56,6 6 7 8 g6 h @44,4 1 7 a 2 @fx,e @r7,8 @ud,a b @1u,4 @5k,a @dx,b b 2 6 @vt,6 \
      @qd,7 @1g,e @pn,e @18,c 7 8 @3a,h 6 @l1,g @ah,b @t,4 @l5,e @ba,c @6c,a @6g,6 @be,b g7 e @6c,m @ba,e a @12r,6 @76,d @m,6 @39,c 1 5 @54,6 0 1 2 \
      @q,g @5u,l @48,j @ak,9 g8 @fm,b @8m,4 9 3 4 @ei,4 @61,6 @fm,j @lt,6 @12,4 @m,3 6 7 8 8 @or,f @ao,a @22,c @18,a @ob,d @16a,4 2 3 5 0 @5g,4 @zj,6 \
      @yx,g @tu,4 @ld,14 g9 @l9,1b @5n,12 @22,g @5n,1o @l9,g ga g @et,8 @3w,a @l5,11 @ah,t @l5,f @4u,j @fb,8 @3a,e @5c,9 @150,6 @1de,9 @ad,e @5j,6 \
      @kg,d gb @14b,6 @1ne,9 7 2 4 @18v,e @gb,b 6 @ao,g @19,b @r6,7 @1nf,9 @8x,6 @1mz,a @2g,j @rd,7 @1f,f @12k,2t gc @6u,6 @my,1i @6g,k @my,o @69,n \
      @my,23 1 6 @fa,6 @w,d @a7,8 gd j @it,5 3 e 5 @1dt,e @72,9 @q,h @21w,4m @1tx,k ge k @6k,1d @21t,1o @217,47 gf @217,4n @kf,5 4 @217,j 3 4 @1q,4 4 \
      5 7 4 b @l4,i @a1,4 @6l,b gg m @dv,1d @13y,b @3m,8 @2ga,10 @23u,3z @180,b @5i,h @24g,23 @gx,k gh @5o,4 @7o,4 @235,r @21t,24 gi @xv,n @22f,r \
      @dy,t @231,4s @me,7 @ll,n @1ck,f gj i @7n,n 5 0 a b 1 @1pn,c @fp,7 b @1v3,8 @i,a @1v3,i @252,13 @1v3,7 @22,e @25o,1c @4q,7 @1r3,b @26,9 @f5,r gk \
      @1d0,1v 9 2 @1kv,i @1ri,h @19,b @1xj,n @1cl,h @2g,b @22k,1z @dr,5 gl @2np,6 3 e 5 @2r,7 d 2 7 @6r,g @q,g @5y,1m @27p,23 gm @is,6 @b6,l @io,c \
      @8u,d @r8,1j @294,1s 6 @i1,e @cx,e @29b,14 @qq,15 gn k 1 d @cz,8 @5i,7 @3p,5 @1y3,i @q4,d @8w,11 d @eq,8 @2h,1f @tf,11 @16m,9 @7d,5 @2oi,u @tf,f \
      @ak,1n 5 0 @225,4 @5l,d @3p,7 @tq,n go @tm,9 0 5 c @w,4 @18r,d b @we,6 @3zh,a @nd,9 @18,g @5j,8 @47,6 @u,5 @hj,z @1g,g @2qn,s @3w,g @6s,19 \
      @36w,d gp h @f0,5 @5k,5 a 2 @129,4 @310,6 @26b,9 @ft,k a 2 @ka,4 @72,7 @1i,k @t,4 @5t,d @11,b @t,4 6 7 @v7,o @t,4 @w0,p @wt,5 @gf,6 @41,k @91,f \
      @38,c @19m,8 @1i,g @8p,8 @l,3 @4,4 @er,h gq @2rt,5 @27j,c @2cz,5 3 @2qt,c @2bj,6 2 @m,5 @2q7,a @2wc,d 4 @2k0,8 @2c9,c @2cr,f @2c9,m 5 @2c9,8 \
      @279,f @26c,t @t,4 6 @275,10 gr g @1wt,c @63,m @5z,2d @2i8,15 gs i @io,a @wv,a 0 8 @1ci,c @i3,9 @x,l @64,4a gt @2oc,i 5 @37i,g @2o8,c @t,3 \
      @373,e @2o4,c @219,4 @50,9 @2o8,j @2ox,m @2o8,2u gu j @1oa,9 @2hi,h @378,j @5j,b @2jk,r @3fp,r @2k6,d @3ly,25 @cn,k gv @187,b 6 @2mq,5 6 d \
      @1v2,i @q,e @6s,24 @66,2m gw @4ox,o @3k9,l @2k6,8 @69,8 @oi,9 @2kr,9 @3ix,l @1j,7 @pb,a @2m2,v @pt,9 @14,8 @2lv,8 @2mo,p @2lv,1h gx r @d6,m \
      @33m,6 @38,5 @ol,h @1f4,k @1o,d @2o5,1g @3m,u @6s,h c @o,3 @1e4,e @3m,g @2qf,23 @c0,5 d 3 6 @12n,6 @3,3 @4c,x @1ig,f @60,o @2yn,i @1o,v @20y,o \
      @gk,7 @4k,p @ci,g @1m3,j @2w,d @2wn,2k @ho,9 gy @1i3,7 @17h,2p @1s3,4 @1nr,5 @21c,9 @16s,29 gz @4lr,f @16o,19 @162,1y @26r,9 @2o,b @314,1d h0 \
      @2vz,9 @162,21 @15g,1c @5k,1x h1 d @4cd,f @ey,f @4n9,b @gk,i @t,8 @3w,u @2yh,21 h2 y @2yh,1p @14w,m c @4a6,9 @14s,1a @1k,7 @7p,g @1k,x @180,1o \
      @17e,q @33s,1s @192,r @33m,e @192,1v @4kg,a @72,f @2q9,g @4s,j @4kg,a @1o,1e @39e,m @e8,o @16i,x @1k,b 6 7 1 @8q,17 @1bs,1e @30,7 @6u,5 @30,e 3 \
      @36h,b @5c,5 @1ce,1p 3 @1bo,b @7y,6 @1bk,p @s4,v @3g1,18 @rg,5 h3 @65g,f @4g,4 a @5s5,6 @21o,b @i,4 @3g1,8 @37d,4 @27i,i @376,4 @m,f @yg,t \
      @3xj,d @2n,9 @z2,v @94,f @1j,5 @37i,f @yd,15 h4 @66u,f @u,4 8 2 4 @66u,l @607,d 8 3 3 @12,6 1 2 4 @28b,e @1r,g @5o,4 @2x8,a @2cx,g @1kk,4 \
      @17z,15 @dz,c @3r,a h5 @37g,d @4n,q @3u,2q h6 @2hv,9 @3e,b @2hv,h @9s,n @96,11 @e7,a @2o,f @5u,b @1d5,g @61,4 @1dy,21 @6x,m h7 @n4,1h @bn,e \
      @n4,8 @gw,j @mf,l @7j,e @3a,d @7j,w @mf,1d h8 m @41s,5 3 e 6 @i,3 1 @3pw,4 @5i8,f @q,3 @y2,5 @53p,e 5 @1cs,5 @1g,n @q,4 @1g,e @5we,l 4 5 @697,4 \
      @q,l @5x4,d @4z4,d 6 2 3 @5vl,d @1y7,m @5tz,k @33,c @q,f @6d0,b @353,20 @2g7,b h9 @9v,82 @28w,z @6zw,p @4v,b ha l @a2,1c @52u,a @6u,f @7xl,7 \
      @ar,1a @5cg,f @oz,4 5 b @bd,q @2ea,12 @5dd,f @2d,d @an,k @1gk,t @53q,9 @6n,j @7nl,16 @b0,10 hb @l2,f @6p,5 @4xf,c @9l,l @l6,i @1k,g @b5,n @la,1o \
      @1kv,q @kl,1f @1ho,1p @1aj,t"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block012
