module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block003

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨7390,
    "1b 40 b 1 6 1 0 1 3 e 6 0 6 7 0 0 7 8 0 0 8 9 0 0 9 d 2 7 0 d e 0 1 4 @t,3 7 9 @5,3 2 0 0 2 8 3 3 4 @v,4 @1f,4 2 @1f,p 6 1 1 @t,p 0 1 2 4 0 2 3 \
      @4,4 5 0 3 4 @4,4 6 0 4 6 7 0 5 6 8 41 f 1 5 @3v,7 5 6 1 1 4 5 7 5 c 0 c d 0 @2d,5 @q,3 @2d,5 @q,v 6 @q,c 4 @q,3 8 b 3 0 3 4 0 0 4 5 @g,3 5 6 5 \
      b 1 5 0 b c 1 @q,h 7 5 c 1 5 @55,7 @2s,k @q,b @2s,c @5s,5 1 @5s,5 @5w,e 5 6 8 0 5 7 8 42 c @3q,5 @7j,7 1 5 6 7 7 d @4c,7 @85,9 @m,a @26,p 4 5 7 \
      @86,8 @2e,4 43 @8a,g 6 @7k,e @90,11 @1g,f @6y,o @8e,l 6 @8e,4 @94,13 @2w,e @9u,n @94,q 7 8 44 g @6m,u @30,n @ag,o 0 2 8 c @5o,h @4y,p @bs,1p 45 \
      @17,4 3 @o1,5 7 a @n8,7 7 2 3 @ly,a a 0 @i,3 3 @z,3 0 6 @k,4 0 7 3 @u,6 @i,5 8 @i,c 0 1 @8,3 @n1,5 @2z,6 1 4 @8x,4 6 @3z,6 @3,3 0 0 6 3 2 3 @m,4 \
      6 @m,k 5 @m,i @4l,4 @4d,4 7 @2w,d 46 @4z,13 4 @4z,4 @g,3 @4h,a @t4,4 @m,4 @12,4 @m,d @57,2f 4 @57,4 @30,g 47 d @5b,4 @4i,4c 48 g @es,2b @hz,9 6 \
      0 3 5 @5b,1f @k7,7 @m,5 @2m,5 @f0,l 49 b @16s,4 0 @15l,5 6 8 @36,4 1 6 1 3 4 6 3 a 0 a @r,3 b @t,5 1 @47,4 @5e,4 @16x,4 3 5 @t,r 4 @t,p @nc,4 \
      @x,3 5 @12i,d @4d,5 4 2 2 @qf,4 @o1,5 6 7 8 4a f 1 5 0 9 a 1 @1b9,c 3 @pm,4 6 3 a @q,m @38,4 @q,l @3y,5 @un,5 8 c 4 0 3 4 1 @62,c c @vd,6 @q,9 \
      @56,a @q,f @5w,b c @9u,4 @8a,5 @ud,4 3 4 @1ea,8 d 3 @7,3 @5t,4 @c2,4 @tt,a @tx,6 6 7 8 4b @183,6 @2a,4 @6i,5 b 3 5 6 @26,13 @e8,7 0 4 @4,5 @2e,d \
      4c b @2e,m @i1,4 @h4,6 @9n,a @2y,6 @hf,4 @t,4 @eb,5 @t,j @36,s 1 6 @fw,8 @1l,j 4d d @la,6 @al,a 0 3 7 2 4 @le,9 @h0,c @12d,6 @h4,2k @14c,8 @7a,4 \
      4e @4a,u @f2,2e @6c,8 @ek,8 @l5,6 @q0,c @90,c @cv,7 4f c @1vo,5 @cv,9 @9q,8 b 2 @fg,d @2k,9 @bs,f @2s,11 4g d @1z2,e @7i,4 9 @1d6,4 0 2 @dd,4 \
      @fr,7 @9a,b @8c,8 @fr,a @t,j @cz,2z @hy,a @3s,j 4h @66,n @dh,26 @88,1u @ev,15 @6m,t 4i c @c6,1y @s1,j @a3,y 4j @2g4,5 @3d,26 @7j,1q 4k 9 @7j,x \
      @6q,q 7 8 4l @143,f @ou,4 c @1h5,4 @6f,3z 4m @1l7,4 @kk,k @5a,9 a @r4,4 @wh,8 @he,9 @151,6 4n a @1q,6 @1pi,8 @1q,4 @1c,4 @1q,v @5e,1c 4o @2v6,6 \
      @2v,d 8 2 @2ug,5 @1sd,4 @yw,1b @if,e @b2,4 4p @15h,7 @2o,x @l,b @rd,c @cx,i 8 2 4 @p,5 @af,h @1u,4 @mh,w 5 @c0,k 8 2 4 4r @pu,5 @1ul,c @232,4 \
      @10m,1n @1z9,4 6 4 @t,c @ah,6 @1ui,12 4s @1ui,1j @10j,p @fp,7 @45,c @1qs,e 2 @1qs,h @1re,r @2ax,4 @1to,j 4t e @1to,y @2w,1d @28m,8 @19z,5 4 b \
      @28,5 @8r,j @3t,d 4u @1xh,n @1v3,1r @3z,1g @1vw,t 4v @6g,4 @1v3,b @jl,6 1 4 1 @2fn,4 7 @2hh,a 0 3 @b,3 @1iu,1q @i8,p @q5,c 4w @hj,31 @6o,y \
      @1w5,19 4x e @x9,13 @3a,g @hf,9 @2i,4 @2q1,c @dg,w @47,11 4y f @16u,g 1 3 4 5 3 @1dv,f @i8,1d @fg,3h @k5,t 4z @6p,n @gr,s @g1,1a @8n,2k @1yp,1f \
      @2w,j 50 @rd,5 @4o,1v 6 @4o,g @1em,8 @bb,4 @j0,c 3 @j0,8 @c0,1d 51 @1ia,5 @4o,1q @10f,1d @9r,1q 52 @3d7,5 @53,t @8y,1d @21u,c 53 @1c9,f @21u,i \
      @cx,1y c 2 6 @7y,d @22r,1q @3b,j 54 @om,o 5 @15d,o @pc,5 @21v,n @n0,y @1dg,6 55 @si,7 @1ys,a @36,7 @2g,l @3zf,8 @2e,e @3zf,8 @30,f @3o,a @3x9,5 \
      @u,f @hy,29 56 @eh,o @50,2h @e0,15 57 @39g,14 @4kt,g @2as,i 58 @1fe,b @29z,k @45p,9 @3n,5 @y,3 @45p,a @i,8 @4no,j @1t4,15 @wz,6 @44w,9 @2b,8 59 \
      @g6,1h @43,b @4fl,d @m,c @4t,1u @4f0,9 @2f,c 5a @fh,b @4b,28 @2ix,h @3m,l 5b a @2iu,e @2iq,y @553,e @h4,c @t,4 @2i0,p @2it,11"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block003
