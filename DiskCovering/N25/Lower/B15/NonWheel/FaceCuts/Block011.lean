module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block011

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨9590,
    "1b eo c 0 0 1 3 1 4 1 0 1 7 a 2 0 2 3 0 0 3 4 @i,3 4 5 4 a 0 @f,5 2 8 0 1 @8,3 1 2 4 @f,3 @4,4 5 1 6 @w,3 6 4 b 0 b @t,4 0 1 @3,3 2 @18,6 @1n,4 \
      @t,3 5 @t,p 4 1 5 6 8 @n,3 @o,5 7 3 @n,3 7 8 @m,5 7 @m,h ep b @d,4 1 6 1 0 2 8 b 3 @1q,4 0 4 5 0 0 5 9 2 5 0 9 a 0 0 a b @30,4 0 6 7 @1l,8 @2v,4 \
      6 2 3 @i,3 0 @2e,5 @t,4 @2e,9 @t,g 4 1 2 4 5 2 9 0 9 0 3 @1t,4 @z,7 3 4 6 1 6 1 4 5 7 5 c 0 c d 0 0 d e 0 0 e 3 2 1 @3i,8 @t,4 6 @t,r 5 @t,p 0 5 \
      6 8 @x,3 6 @6g,a @42,f eq @ax,4 7 @ax,4 2 3 e @22,5 6 @22,a @11,5 6 @ax,4 4 @4k,4 0 3 5 @4o,1n @3v,4 0 5 7 8 @8r,4 er @s,3 @3a,o @9q,1m @4o,4 \
      @9u,4 3 @9u,h @ag,m @m,3 3 @b2,28 @6e,8 @ad,t es f @73,r @m,4 @hm,b 1 4 5 6 5 b @7p,1r 6 @7p,8 @jl,6 @md,d @t,4 @7a,6 @t,m @83,7 @t,j @8a,2r et \
      d @8a,8 @72,e 8 3 3 @dn,4 @6v,f @m,4 @ed,3x 4 @63,g @4i,4 eu @5w,5 @yq,5 @o1,7 1 4 1 1 2 4 e 6 0 6 c 3 @i,3 @ei,a 1 3 @m,i @zq,5 3 a @b2,i \
      @10u,4 @zq,5 @t,n 0 4 5 7 0 4 6 @yk,4 @tt,u @a4,4 ew @4l,r @gp,7 8 e 3 @6b,5 @4l,7 @m,f @ap,4 8 0 8 @ap,j @m,f @47,19 ex @my,5 @47,d 6 @47,g 9 0 \
      @j2,6 e 2 @t,5 @4e,e @t,e @4l,7 @l,8 @ly,i @t,n 5 @as,8 @ao,g @p,3 @ao,6 @bd,i 4 5 6 4 @p,i @1bw,7 4 5 7 @1bw,n @113,c ey @1b0,5 @72,f @em,2s ez \
      @17q,5 @3d,8 @ab,38 @1a8,d @1l1,r @95,s 7 8 f0 @k6,i @5o,d b 2 6 0 b c 0 @oc,b @5o,b @t,f @42,11 @9y,4 @9u,11 f1 @1n,4 @4a,5 @o8,1f @yx,11 @dp,4 \
      @32,4 f2 g @2y,9 5 @2y,e @12d,7 e 0 1 @q,4 @32,c @q,e @1g,f @yp,4 @1g,m @q,b @1g,d @105,6 @1g,k @q,a @14z,18 @lh,2q f3 @8l,4m @1k8,1l @jx,22 f4 \
      @142,h @20v,5 1 @1io,5 @179,15 @cz,7 @4t,7 @cz,m @t,p @sk,q @1iu,6 @12i,z f5 @tl,h @5i,1g @gv,8 @2i,c f6 @80,q @1ao,4x f7 @86,q @pf,1t @2w,c f8 \
      @1a7,d @8g,1u @18t,1y f9 @72,p @ni,15 @6d,c fa @6d,a @69,8 5 @r3,c @ds,e @qz,b @2b3,h @m2,o @fa,p @el,1t fb @58,i @14w,31 @3s,8 fc @3s,i @103,2q \
      @3h,8 fd @3h,h @3au,4 0 2 4 @3ay,6 5 @5g,o @2gb,8 @2s,10 fe @1z6,h @hg,a 5 6 @gj,g ff @vg,9 @2tc,i @2k,8 8 @2sf,5 @2mh,f @t,b @cx,3i @2sd,i \
      @4b,b fg @67,24 @fc,2y @5w,t fh f @3rp,5 3 @1yi,g @6i,4 @375,8 @q,g @2p0,f @y,i @2z7,a @1h9,2n @hp,c fi @5m,3q @3ou,1v fj f @g3,4 @5m,e @2j9,b \
      @5t,5 @x,3 @4v,e @x,d @2gg,f @15,p @3ho,a @1l2,2t @6d,c fk g @bz,8 @3yd,g @3z3,q @bz,i @y,f @1la,1t @ch,1y fl @ch,f @2q2,g @ch,h @x,h @ch,o \
      @15,g @46i,29 fm c @ho,1u @hg,y @1nt,2v @61,8 fn n @z,3 @5x,d @2lo,d @q,g @2s3,a @io,j @1c,h @2ku,9 @7w,5 @u,3 @6z,c @26,e @48u,j @1c,g @26,b \
      @2rg,7 @52,o @q,g @2w,a @m2,j @1c,h @2w,a @1gw,31 @it,1u fo @cs,84 @1nh,1y @bs,1p fp @uh,2t @6h,4 4 @1b4,q @va,n @ul,1p fq @ht,1i @h7,1k @gl,1k \
      @4w3,f @88,6 @h7,t @245,d @1c,n @tz,k @21p,d @1k,7 @ul,4n fr @2c2,4 3 @2c6,7 @5xh,5 @2ca,m 7 @5vm,7 @2ca,l @t,7 @6z,4 @20g,b @2ih,2o @2cd,t \
      @43,7 fs d @26r,3m @1nh,c ft @2ar,3o 4 @fp,g 5 3 1 2 @m,4 @fi,e @m,4 @58,c fu @2ad,4n @6gl,6 @3fg,p @6gl,4 @t,m @6l,c fv e @2al,2j @ap,1j fw \
      @23e,4b @a9,1p fx k @18x,r @22s,7u @g7,1f fy @1p0,4f @g7,1p fz @7ab,5 @1cc,c @1aq,9 @42,3b"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block011
