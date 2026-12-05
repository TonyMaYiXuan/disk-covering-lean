module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block006

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨8942,
    "1c 80 k 1 4 1 0 1 3 e 5 1 5 6 7 5 c 0 c d 0 0 d e 0 1 6 @m,3 7 a 2 0 2 3 0 0 3 4 0 0 4 5 0 0 5 9 2 5 0 9 a 0 @1f,4 2 @1f,i @m,4 8 b 3 @1b,a b 3 5 \
      6 1 5 1 1 2 4 e 6 0 6 7 0 0 7 8 0 1 @9,3 8 0 0 e 0 1 @q,4 3 @q,p @1g,f 8 @1g,p @q,8 4 1 1 @44,j @22,8 5 6 1 @q,n @22,8 6 7 @2s,o @q,9 0 2 3 5 0 \
      2 4 5 1 6 @x,3 5 2 9 @7g,4 0 a b 0 0 b 0 2 @y,3 1 @3,3 2 @8e,4 6 @x,3 4 5 6 4 b @p,e @97,a 7 0 5 6 8 0 5 7 8 81 r 1 d @an,6 @i,3 0 @7e,f @1k,f \
      @2b,8 c 0 @5g,9 @1o,m @4u,4 @1o,1i @6i,6 @1o,y @f1,t d @f1,6 @45,1k @1o,h @45,14 @hr,5 c @hr,5 @u,a 1 d @ev,6 @9r,1h @jf,1h 0 8 9 1 @2q,e @fh,6 \
      @3u,n @64,12 @lt,1g @3u,8 @2q,b @3u,r @9y,14 @mv,1o @42,6 @2y,d @nd,7 3 4 6 0 3 5 6 @m3,5 4 6 @m7,4 @mb,5 82 c @wu,8 0 5 c @w,4 @do,c @m,m @w1,i \
      @t5,7 @18,h @5k,7 @m,c @rl,15 0 4 @4t,7 5 7 8 83 h @4l,q 1 7 b 2 @23,e @57,s @jh,6 @57,6 @u,4 @gd,r @d9,q @6n,1g @bd,10 @6o,7 @bd,6 84 c @sk,5 \
      @2w,5 a 2 5 @84,6 @fa,a 0 0 1 7 @x,4 @3t,6 @x,j @t,5 @6o,d @11,b @t,3 @5f,7 @1m,m @ht,d 0 8 9 0 0 9 d 2 7 @5t,c 0 3 @4,5 6 @gc,7 8 85 e @4v,t 1 \
      5 @y8,k a 2 @eg,4 @5g,2m @8s,k @5g,h @lw,e 86 b @9q,9 @ks,d @r0,4 a 2 6 @27,5 @7x,5 6 8 0 1 2 4 @cp,4 @nv,9 @19y,7 @gh,4 87 f @1z,4 0 @k8,5 \
      @1a,e 1 4 1 2 @6,3 7 @9q,6 0 3 @7,4 @8t,4 @m,3 5 1 8 @i,b 4 @f8,5 @i,b @fs,5 5 @m,3 6 @kw,8 @mv,b @1ec,5 7 @1ec,n @t,4 6 @t,o @53,c 88 e @53,6 \
      @4z,25 @m,4 @4z,5 @m,c @ag,b @3i,9 89 g @g8,a @118,a 0 8 @hr,8 @l3,d @x,l @54,6 @f2,a @11,k 1 2 @5t,2x 8a @ee,q 6 @3m,c @o4,4 @cw,b 1 5 @3t,8 \
      @p,g @115,6 @p,i @1sq,f a @p,e @ee,b @f7,p @53,c 8b @53,5 @168,c @2e,8 @l9,i @97,5 @4s,9 @8p,b @zd,4 @m,f @1ag,j @38,9 8c @15z,b 6 0 @219,4 6 d \
      @dx,9 @15h,9 @q,e @dq,7 @13n,9 @u,d @4g,27 8d b @cn,9 @cj,2t @qx,q @cj,r 7 8 8e f @1eg,6 a @1eg,6 @2v,9 @y9,m @m3,4 b 2 @a,7 @s0,k @t,4 @2z,8 \
      @6o,5 @5v,d @1iy,c @8r,7 @2aj,15 @9g,4 8f @2la,9 @cc,e 1 d 0 @db,4 @38,4 @9u,h @18r,k @1o,d @19p,8 1 2 @16u,4 @4w,b @7t,n @17m,4 1 @2e,e @5f,6 \
      @hi,m @4c,d @7i,h c @o,3 @1bp,e @1o,d @284,l @js,12 @ik,s 8g d @114,i c 2 @1pa,a @110,h @t,g @ex,s @11p,i @1q,b @11p,5 @lk,9 @p,c @85,8 @fp,10 \
      @1yn,c 8h @16s,j @5o,1a @am,e @11,a @17h,p @5s,1i @t,j @1xr,j @bo,9 8i a @16z,9 @1g6,t @1pc,4 @1k5,5 @251,9 @1k5,c @1ku,s @1k1,t 8j 9 @3j,5 \
      @3f,y @1de,6 @1cs,f @1de,o @hz,6 8k b @1iv,1q @1in,1j @4v,1k 8l c @ay,h @156,s @b5,t @1h0,1y 8m @1va,5 @1gw,m @m,4 @2ht,8 @4m,b @cp,a @2fr,9 \
      @u,b @2gp,8 @7y,l @25y,f @3m,5 8n g @1ha,1c @48,m @1ho,x @4u,1x 8o a @ce,29 @1gv,1j 8p @30i,5 @bk,1l @3qh,21 8q v @3qh,51 @1ku,2a 3 @1k4,b @9k,5 \
      @1k0,r @3t6,3g @6u,r @36n,b @1nc,1p @3vg,1p @ri,m @3um,2f @3t6,2d @wa,1o @3t6,18 @ow,5 8r a @so,u @3qy,1h 8s @273,o @3qy,v @gn,24 @ed,19 @3sm,z \
      @b1,2f @1v3,d 8t @1uz,5 @433,e a @3jj,4 @6s,4 @b5,f @3pn,g 8u @1t4,d @12,o 8v @46x,6 @wb,d @2q,4 @38,1a @15q,15 8w @2qd,6 @eh,n @3p,l @18,l \
      @tg,j @2gk,u @3sc,q @48,5 8x @l2,5 @9x,18 @kd,a 8y @8z,5 @4o,l @42,1a @e3,d 8z d @e3,5 @2j8,d 8 2 4 @2gu,d @2y5,m @36p,j @37b,i @3xm,k 90 @21b,7 \
      @2e,26 91 d @d9,a 8 3 3 @5e,9 @348,1a @1sq,6 @2nx,m @2oq,v @43,i 92 @dq,5 @43,i @45r,10 93 @2eb,j @2w2,35 @7c,1p 7 8 94 @4iu,b @2vu,3h @2v1,m \
      @2vu,v @b8,i 95 @3xi,6 @mk,s @16q,c @wt,6 @e1,4 @m,5 @1hh,d @en,5 @l6,t @2p9,q @ux,k @176,c @2q,a 96 @2lj,9 @44,3u 97 @3u8,9 @q0,s @9j,1w @jo,s \
      @5m,5 @2fh,21 @6i,m 98 @6i,o @195,o @6b,1d @15p,b @1ut,l @48,m 99 @uz,5 @a4,1b @9i,22 @1ck,c 9a @83,7 @1wb,l @se,9 @4h,5 c 2 @5ru,4 @ee,1n @rp,k \
      @8w,4 @1sk,n @8s,m 9b @1t6,z @n0,q @1sm,g"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block006
