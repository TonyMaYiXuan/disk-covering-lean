module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.FaceCuts.Block004

open _root_.DiskCovering

private def payload : CompactData.Payload := ⟨10432,
    "1c 5c e 1 4 1 0 1 3 e 6 0 6 7 0 0 7 d 3 @7,3 d e 0 1 5 0 9 a 1 @q,3 7 9 @5,3 2 0 0 2 3 0 1 3 4 6 3 a @1c,4 2 @1c,j @m,3 8 c 4 0 3 4 1 @14,6 0 a b \
      0 0 b c 0 0 @15,5 6 8 1 @p,3 @1k,j @m,4 4 @m,g 0 2 4 5 0 4 5 7 0 4 @g,3 5 @4,5 8 @y,3 8 5d @4u,o @44,m @m,4 @44,4 4 5 0 0 5 b 3 5 6 @40,1p 3 4 6 \
      @44,k 5e @7m,6 @2w,h @m,4 @v,3 @34,4 3 2 3 @28,6 8 @m,6 8 @m,g @2o,o 1 4 1 6 7 @1a,h 5f h @7a,8 1 5 6 7 6 c 0 c d 0 @7a,c @m,e 0 0 2 8 @6s,g \
      @y,f 1 2 4 @d9,4 @u,3 2 3 4 0 7 @42,5 8 9 0 0 9 0 3 @b,3 2 3 5 1 6 @d0,c @29,5 1 @1j,4 @ev,6 @t,3 5 @t,r 4 5 7 5 @30,a @41,4 0 4 2 2 @8d,4 @t,4 \
      6 @t,o @9s,5 5 7 @9w,5 5g @6q,9 @iu,15 @q,l @4n,4 @jk,1c @q,e @6h,a @ga,w @9i,4 @9e,q @dm,8 @y,3 @b0,4 d @73,a @dm,5 @gs,7 5h g @kw,19 6 @i0,c 6 \
      @4f,6 7 b 2 @l3,z @4t,e @m,9 @fy,5 3 @ij,6 @k7,4 @51,11 5i i @in,q @bt,f 5 3 9 @j9,q @n5,18 @k9,50 @rh,m 5j h @cn,4 @dv,a @4y,8 d 2 @e2,9 @91,j \
      @lk,q @es,4 @25,p @l1,1f @ba,19 6 @h8,c @3h,f @m8,1s @8v,m 5k @10c,1d @h3,23 6 @5q,g a 0 @fw,a @nc,b 1 4 1 4 5 6 5 b @gl,7 @fp,b @gi,p @fp,u 5l \
      @1eg,5 @sc,8 @2l,8 @1ac,1b @5i,7 @4p,5 @1ao,8 @s5,11 @44,m 5m d @xo,a c @20,4 @ay,f @m,e @ay,t @g5,7 @1c,d @fy,4 @a8,15 @9m,4 6 @q4,r @af,r 7 8 \
      5n @139,b @5l,y @1l9,e @139,4 @u,4 @h1,1g @6p,w c 2 @t,a @149,f @6p,t @cx,4 @ct,1c 5o b @wm,u @w0,m 5 @1hk,o @wq,y @1cb,h a 2 5 @w3,9 @uv,1o \
      @1uh,6 5p @12e,b @2i,b @1bf,e a @5o,g @4y,9 @1f,k @4y,t @e7,5 9 0 @47,e @e7,6 @m,h @66,9 @2u,j @66,7 6 7 @1j,h @qf,1e 5q @k8,21 @61,13 @k8,q \
      @5u,11 @k5,1n 5r c @26e,c @yy,b @z2,5 @1k8,1m @23o,c 5s @2mi,19 @22y,14 @228,1a @5u,8 @e5,5 @4c,b 5t @2m0,1a @214,1q @3p,9 @hy,8 @3t,b 5u f \
      @1q9,m @1hl,1c @cj,k @1xk,3y 5v @1xk,6k @hk,d @12b,7 @7v,q 5w @30x,4 @dr,1p @1u1,2h 5x @2uh,d @un,4 7 @un,5 @mh,c @m,f @1v9,1p @na,c @2g,a @6n,o \
      @9r,12 5y d @hm,i @1m4,b @ga,i @t,b @bd,r @ec,h @1j,c @s7,d @1v9,1w 5z g @5h,1m @xs,m @11,7 @l4,1q @6s,1o @zw,c @ca,m 60 @zs,5 @yk,l 5 @yk,r \
      @zd,s @xr,u 61 c @1xz,33 @x5,e @5x,9 @x5,g @xv,d @vx,16 @m2,6 62 b @92,1d @cg,4 @uk,1n 63 o 1 d @93,i @1sq,6 @b4,d @6r,d @j3,9 @1o,m @6f,4 \
      @1o,1i @1u4,5 @1o,z @yy,p @263,j d @d2,i @4k,18 @1o,h @4k,17 @12w,j @g7,q @13m,m d @g3,i @bi,17 @1o,k @6y,14 @1o,i @6y,16 @17e,1n 64 a @lg,1i \
      @14k,1p 65 m @lj,5n @kx,4o @kb,69 @1g4,15 66 @1cd,5 @1kp,a 9 2 4 @3ki,a @3rg,1l @2iz,d @2ua,5 @1xh,k 5 @1jh,i @1k3,m 67 e @1qw,4u @6w,20 68 \
      @2rd,7 @3f8,l @c3,u @gj,4 @va,9 @y,3 @38e,8 @m,e @10a,w @5f,1e @2q,g 69 @cb,5 @4t,2l @3c3,12 @5i,1p 6a d 0 0 1 3 @aq,4 1 3 @fm,8 7 @1i,4 @1e,4 \
      @i,4 @20,5 @i,8 @3gz,4 @ep,6 @3go,6 @1t1,5 @3fn,h @m,4 @3g9,i @3gv,q 1 3 @f7,8 @2w,8 6b @hk,4 @46,6 @3t4,10 @4h,b @3n3,b @m,e @57,2f @9h,9 @30,c \
      6c @5b,a @3s7,t @54,40 6d f @el,1i @32e,j @4i,19 @16a,7 @m,5 @2m,5 @et,l 6e h @4e,4 @u0,m @50,5 @1zb,t @a8,1e @5y,2d @ag,l 6f @62,5 @5g,y @ga,c \
      @t6,4 6 c @62,4g 6g @48a,5 @5y,4 @ge,6 5 2 2 @1bf,c @p,5 @dh,5 @p,f @58a,8 @2xc,6 4 @2bb,5 @zq,h @3wp,6 @t,q 4 @t,p @118,5 5 @m5,g @3o,8 @5q,4 5 \
      @hq,8 @49,f 6h @5t,4b @5mw,5 @bg,c @3o,c @5x,s 6i @5x,6 6 @gc,8 @58,g @4uf,6 @gj,7 @t,j @65,3p 6 @hs,8 @4h,j 6j @69,1z @1mu,b @1s9,6 @46,1p 6k e \
      @gc,1k @5uj,e @af,1s @2za,6 @t,e @37,4 @md,1l 6l @61,1u @gg,1x @61,s @ml,1l 6m @65,6 @gc,1n @6d,3v @in,s 6n @6h,27 @19s,9 5 @252,k @4z,1x"⟩

@[no_expose] def rows : List FaceCircuit.RowEntry := Codec.decodeRows payload

theorem actual_check : ((fun xs : List FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.FaceCuts.Block004
