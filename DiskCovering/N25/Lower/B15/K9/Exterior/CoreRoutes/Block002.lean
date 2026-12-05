module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block002

private def payload : CompactData.Payload := ⟨7997,
    "3k 0 2 3 2 1 1 1 2 3 1v 1 f n m l k j i h g o e 0 @1,h 2 3 2 2 2 1 2 0 5 1 2 3 b p 17 1p 2p 2w 33 3e 3j 3n 3r 3w @1s,6 2 1 @1s,1q 3 0 @1s,18 5 1e \
      2w 3j 3n @1m,6 @1o,4 @3e,1n @6z,4 @1s,1l @g,3 2 0 2 @8q,3 3 g @1t,8 @1s,l 4 @1u,6 5 2 3 4 7 29 2m 2x 32 3g 3s 3y @1o,7 3 2 @1o,1l @n,3 @1o,1k \
      @dq,5 @1o,16 a 20 29 2d 2n 2q 32 34 3p @1r,9 @53,19 @1r,h @fg,4 @1r,1o @6x,19 @1r,h @h6,4 @1r,16 6 29 @8n,b 3 1 @3e,1o @dr,4 @1r,17 8 29 2d 2f \
      @1p,c @ac,19 @1p,f @kk,4 @55,1n 1 @aa,1p @58,4 @aa,1j @3f,4 @3e,1j 2 @yf,6 3 1v 5 @55,1i @3j,6 2 1v 5 h @1s,8 @1r,l 5 @1t,6 5 3 4 5 d p 10 21 2g \
      2i 2p 2t 33 35 3c 3i 3m 3z 0 1 @3m,4 @dv,4 7 @1u,15 6 2i 39 @1n,b @dt,3 @1n,1j @6v,4 @1n,16 @54,k @du,4 @1u,1q @dx,4 @5b,17 2g 2i 35 3c @1n,9 \
      @dx,3 @3h,1l 2 @121,7 @8s,1f @1n,6 @af,1h @1n,5 @af,1p @1u,6 @af,1o @1u,5 @af,1h @1kv,5 @5b,1b g 2b 2e 2g 2i 2o 2p 2s 2t 2z @3j,5 3t @cc,3 @cd,6 \
      2 1v 9 i @1y,8 @1x,l 6 @1z,6 5 4 5 6 d u 11 20 2d 2j 2q 2u 34 36 3d 3e 3l 40 0 1 @79,6 3 @1u,1s @3o,1p 3 @1kg,6 @1u,17 6 2j 3a @1n,5 @1g8,5 \
      @5b,1p @1u,6 @5b,1o @19i,5 @3o,1a @5b,7 1 @ee,7 @1n,18 g 2d 2f 2h 2j 2k 2q 2r 2u 2v @3j,5 3o @ap,4 @xo,6 1v b @1x,15 5 11 2j 3d @cb,5 @vt,6 \
      @1m,17 @e5,h @u6,6 @1u,1n 3 @p2,6 @1u,1m @qr,4 @74,1i @1m,6 @3g,1p @xt,7 @3g,1d @2bj,4 @3g,1c @e3,j @ao,7 1v d @289,4 @1y,5 @1x,l 7 @1z,6 5 5 6 \
      7 a 21 2a 2g 2t 2w 35 37 3n 3q 41 @qj,5 @1r,1p @sb,6 @1r,1l @s8,6 @1r,17 7 2a 2m 2x 37 3g @1o,4 3 @1ny,5 @1o,18 8 2a 2e 2g @3d,7 3 @s4,6 @54,1k \
      @2fa,6 @54,1h @2ik,4 @1o,1b 6 2a 2m @1n,6 @165,7 @52,1j @2dg,4 @1r,1p @bx,1m @10h,4 @bx,1l @28a,4 @54,1m @12a,5 @1r,1b g @3g,3 2l 2m 2s 2t 2w 2x \
      35 37 3f 3g @1x,6 @8s,1d @1x,h @10r,5 @s2,4 1v f @hi,1i @1s,5 2 3 1w 0 f g h i j k l m n @1r,i 2 4 2 5 2 6 2 7 2 8 @rv,l @1r,1o @1s,5 @1r,1m \
      @q8,4 @1r,19 @rv,e @1o,1a @rv,f @54,1n @38t,5 @54,1i @1m,5 @1o,1a @rv,d @52,1m @rv,5 @1r,1o @bx,1m @rv,5 @bx,1k @rv,5 @54,1n @3h,6 @54,1h 3 \
      @tk,5 @3f,1k @va,6 @1r,1a @va,n @1x,1t @90,1e @x7,j @37m,5 @1x,3 @360,s @2hm,8 2 1 @2z1,d @399,6 2 @1n,1k 1 1 @3a,18 @2yu,g @p,5 2 @3h,18 @1u,k \
      2 0 @6y,19 @30o,8 @1n,5 1 @3h,1o @1v,6 2 1w @3cx,s @1zl,8 2 2 @2a7,l @an,6 1w @2tx,s @1u,e @2dn,9 @8s,6 @1m,17 9 u 11 2j 2u @29v,8 @3c,1l @3jp,7 \
      1w @2ki,s @1ec,8 2 3 @10m,6 2w @1cj,8 @1n,1c @15o,e @4b4,4 @1r,19 @x7,b @bw,7 @3g,1k @33s,7 1w @1n5,s 2 8 @1l8,9 6 7 8 7 1c 1u 2n 3h 3p 3r 42 \
      @31s,9 @1o,17 8 @1o,4 3i @1p,6 @8l,6 @1p,17 b u @1q,3 2u 36 @1s,7 @33f,7 @1s,17 6 2o 39 3h 3i @1n,5 @8k,6 @3f,1m @4n5,5 @8k,19 2f @1q,4 3p 42 \
      @351,9 @8k,1h @4la,5 @55,1n @4jk,5 @55,1k @h5,7 @3g,1j @190,5 @1s,1b g 2c 2f 2h 2n 2o 2u 2v 2y 2z 36 38 @5d,7 2 2 @1eo,4 3 1w i @18v,4 @194,5 \
      @1x,j @30u,5 2 3 2 4 @52s,j @o,3 @18v,4 @1r,9 @3p,k @1q,7 2 5 @4lp,g @3i,5 @1p,18 @4jy,e @1r,4 @75,3 @1r,1n @yh,4 @1r,16 @4lp,a @38d,6 @1n,19 2n \
      32 @3a,a 2 1 @1n,1g @1o,7 1w m @1m,8 l @1n,j @1l,7 2 6 @1ae,4 8 p 10 2i 2p 33 @1c3,4 @2vy,8 @1p,17 5 10 2i @4ed,7 @dg,4 3 1w o @1m,15 @4g0,b \
      @bn,5 @1n,17 @4jh,i @a3,5 @1u,17 9 @6s,6 @4as,7 @57,1k @1n,6 @57,1p @58,7 1w q @1t,8 m @1u,j @1s,7 2 7 @1fd,4 a @1ki,5 34 @48s,9 @1r,1o @2cp,6 \
      @1r,18 @48p,9 @2co,6 @1n,19 2d 2j 34 @3ue,6 @51,1o"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block002
