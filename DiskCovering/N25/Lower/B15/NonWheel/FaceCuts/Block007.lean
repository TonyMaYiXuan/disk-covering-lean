module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block007

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨9769,
    "1b 9c 9 0 0 1 7 0 1 2 4 0 1 3 4 1 4 1 2 @6,3 8 0 8 @n,3 9 0 3 7 8 @u,3 0 0 2 3 5 0 3 4 @4,4 6 0 4 6 7 0 5 6 8 9d c 1 4 1 0 1 7 a 2 @u,3 0 @q,3 0 \
      0 4 a 3 4 5 @m,4 2 8 b 3 @i,a 0 a b 0 @2o,9 6 @2o,c a 0 @s,5 b 0 2 @2v,h 1 6 1 4 5 6 4 b @t,a 1 2 @x,4 @2y,7 5 @3o,5 0 5 7 8 9e e @3s,s c @3s,5 \
      @23,8 c @a,3 1 0 6 7 9 0 @2a,4 @3u,b @72,a 6 7 @g,4 @u,e @47,4 2 @47,5 @76,7 5 7 @7a,8 @3m,4 9f a @6s,1z 0 4 5 @2l,6 5 7 8 9h k 1 5 1 0 1 3 e 6 \
      0 5 6 1 1 5 6 7 5 c 0 c d 0 0 d e @4f,4 7 @u,4 2 @u,8 4 5 @u,b @q,e @1k,c @q,d @2a,d 1 5 0 b c 1 @5h,c 5 @8l,4 @y,3 @q,m @1o,4 @q,l @2e,6 0 6 7 \
      @4,3 8 1 5 1 1 @4k,p @q,b @4k,f @q,a @4k,f @q,3 4 @26,p @q,8 @1g,e 4 @p,3 5 @jz,h @a4,4 @cd,7 0 6 7 8 9i @g3,6 @3a,4 @55,4 7 d 3 @7,3 @a0,8 \
      @d7,4 @q,j @6a,7 4 @4u,7 @u,d @m,5 @40,4 @m,g @3w,o @gh,a @gl,6 6 7 8 9j d @44,m 1 6 @kt,8 6 2 3 @r,6 8 0 @gq,8 @4t,22 @47,o 9k i @if,31 6 @gv,e \
      0 5 9 2 5 @n7,8 @t,4 6 @71,4 @t9,9 @7m,b @t,5 8 @t,o @ig,3l @un,7 @hy,9 1 6 @vt,4 @4v,n 9l e @dx,5 @ca,9 @ds,8 d 2 @iu,a @89,4 @x,o @89,1n 6 \
      @fm,c @2f,i @ft,b @45,g @69,8 @g4,f @6h,t 9m @gt,r @l4,a @16r,9 @en,a @hi,27 @15a,d @2v,4 b 3 5 @1ap,4 @hb,6e 9n a @a4,u @7c,1l @es,1h 9o 9 \
      @zs,a c 3 5 6 @bp,d @m,m @cb,1b @106,9 @21,f @kd,7 @m,c @94,a 7 8 9p @185,b @49,14 @1ou,6 @49,6 @u,4 @gk,1n @52,1g @ag,18 9q @ee,6 @vp,1p @6p,e \
      a 2 @1sm,6 @1vq,4 @uw,1v @5g,6 9r c @4n,a @2p,b @rp,c @ju,i a 2 5 @58,a @1i,k @58,12 @1m,m @58,7 @t,j @aw,o 9s @1yj,e @so,e @h0,7 @r4,4 6 @1gq,r \
      @xs,h @1g,h @1yb,1g @1xl,m @30,f @q,5 @4g,f @2fi,c @1rn,h @1s9,r @ja,4 @1w9,b 9t g @1w9,26 @48,4 @44,1h @c2,7 1 @6g,6 d @24,5 @31,4 @my,d @1sz,7 \
      9u @21a,n @1x6,29 @9y,5 @4i,1g 9v @hd,49 @1gl,20 @ir,16 @2ql,8 1 4 @d,3 5 2 9 @e5,b @2r,4 @1f9,14 9w g @1wk,45 @6e,5 @6a,y @fx,14 @77,t 9x \
      @gm,1d @lu,u @hb,1c @1kr,f @35g,4 5 b @hx,r @h7,3e 6 @ax,8 @364,g @he,18 9y @2dy,6 @8v,p @1wn,1m @4v,f @v7,1d @53,t 9z @3lj,6 @1tj,14 @cf,m 6 \
      @uc,o @d5,y @1tk,l @mf,d @bi,y 7 8 a0 h @5i,q 1 7 b 2 @1v,e @1zn,12 @60,7 @1zn,27 @63,c @cq,26 a1 b @z7,1t @xl,12 @41m,g a2 d @1ys,u 3 @lz,d \
      @1yl,z @1xs,q @3r,m @8u,13 a3 f @101,e @2p8,c @3e4,w @kd,o @3tn,y @4ay,u @1ry,m @1vc,g a4 @3rl,27 @1vc,9 @40,18 @4bo,b @44,4 a5 @u1,b @3pc,f \
      @dr,7 8 3 3 4 @1u8,1u @3e,i a6 @1cp,f @38g,g @1df,m @de,w @3a0,q @1tj,1f @4ie,5 @q0,c @7g,4 @m,5 @qm,d @m,5 @39q,1f @4ri,y @1tr,z @4m4,5 @3y,g \
      a7 @1tk,1s @6y,18 @vl,w @67,1h @4r1,f @6f,m a8 @g3,1h @kb,n @gl,1g @1st,1c @gh,2w @4yj,w @1t8,16 @ag,l a9 @1ig,b 7 @4v2,5 7 @14g,5 @tx,y @18,e \
      @7g,15 @ux,b @1u,a @1ua,w @5g,u aa @3c3,b @jd,8 c 2 @1mv,a @m7,h @t,c @1ts,1g @6o,m @n1,h @2v,b @n1,5 @cr,1v 7 8 ab c @11u,18 @114,y @59l,6 \
      @yg,1m @1kl,9 5 6 8 ac @1rl,2o @5tp,16 ad h @uo,4v @tg,2k @bo,c @g4,4 ae @3li,d @s5,1o @5xm,g @rj,u @5z2,1i af @206,g 6 @cr,o @bf,q @1g,g \
      @21i,19 @st,u @c9,e @2w,e @22q,w @c9,16 7 8 ag @nx,f b 2 @44,4 @2au,a @cc,m @of,d @1f,g @of,d @t,f @2g0,s ah c @2f7,a 9 @32,4 @fa,7 @16t,14 \
      @167,b @2s,6 @163,7 1 4 1 5 @183,l 5 @16d,i @16z,m ai e @4a,o @hi,6 @16,6 @q,4 @4a,6 @m,g @4a,i @2j7,f @4i,1d @2q,g aj @9n,4 3 @4mv,a 7 2 3 \
      @39y,c @dz,4 @t,4 @97,e @11,7 @p,5 @2w,d @1q,8 1 @8,3 @c1,5 @6qk,b @2nu,o @t,4 @2on,p @2ya,y 5 @ag,g @3o,7 ak @61,z @33v,5 @7m,c @11,b @t,5 \
      @8f,d @1u,c @69,2z @34j,5 @3s,n al g @ce,2l @1ry,e @6d,1s @131,7 @t,d @37,4 @cm,s am @69,z @cm,1v @uw,e @6h,2k @cu,s an @77n,4 7 @q7,4 @2yg,c 3 \
      @5ej,d e 3 7 8 1 3 @32c,8 @1o3,9 @1b8,f @du,4"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block007
