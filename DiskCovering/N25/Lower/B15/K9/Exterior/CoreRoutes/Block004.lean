module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block004

private def payload : CompactData.Payload := ⟨8324,
    "3k 0 3 1 1 1 2 3 1 3 1z 0 f g h i j k l m n o f 0 @1,e k 0 0 2 5 2 6 @6,3 7 2 8 5 6 8 8 b u 1c 1u 2n 2u 36 3h 3i 3p 3r 42 @1u,4 2 1 @1u,1s 3 @5,3 \
      @1u,1a 4 39 3h 3i @1n,4 2 1 @3h,1p 1 @74,4 @75,1e 2c 2n 2o 2y 2z 38 @1u,8 2 @8z,1e g 2c 2f 2h 2n 2o 2u 2v 2y 2z 36 @1z,a @94,1e @1z,j 2 @cx,1f \
      @1z,l @3y,1y @bk,1f @1z,h @f1,4 @iw,5 1z 1 f n m l k j i h g @1z,h j 0 0 2 3 2 2 @6,3 1 2 0 5 1 3 3 b p 17 1p 2p 2w 33 3e 3j 3n 3r 3w 0 @3p,4 0 \
      @v,3 1z 3 g @1v,8 @3t,l 4 2 3 @6,3 2 2 1 5 2 4 4 7 29 2m 2x 32 3g 3s 3y @1q,5 1 @m,3 @1q,19 a 20 29 2d 2n 2q 32 34 3p @1t,7 2 1 @1t,1s 2 1 \
      @1t,1a 6 29 2n 32 @1p,5 @ep,4 0 3 2 1z 7 h @1q,8 @1p,h l @au,5 4 @91,6 5 3 5 5 6 2i 39 3c 3i 3m 3z @1p,6 @57,4 @1p,18 d p 10 21 2g 2i 2p 2t 33 \
      35 @1w,a @5a,4 @1w,1n @i7,5 @5h,1k @1p,5 @5h,1t @at,6 1z 9 i @1x,8 @1w,h m 0 0 2 6 2 5 @ax,6 5 4 6 6 a 11 20 2d 2j 2q 34 3d 3e 3l 40 0 @yu,6 \
      @1t,1b 6 2j 3a @1p,5 @nc,6 @3i,1o @yv,5 0 3 1z b @1t,17 5 11 2j 3d @1o,9 @cg,3 @1o,18 9 u 11 2j 2u 36 @59,7 @3g,1m @1o,6 @3g,1b d u @6y,5 2u 34 \
      @3k,7 @fx,7 @3k,1f @1cu,7 @3k,1b g 2d 2f 2h 2j 2k 2q 2r 2u 2v @3m,5 3o @8z,4 @lh,6 1z d @xq,4 @20,5 @1z,h n @zo,5 @zu,4 5 2 4 5 5 7 7 a 21 2a 2g \
      2t 2w 35 37 3n 3q 41 @as,4 @ea,5 @1t,1n @hs,6 @1t,19 7 2a 2m 2x 37 3g @1q,3 @193,7 @3j,1m @18x,7 @1t,1o @5c,1p 2 0 @5c,1e 8 2a 2e 2g @3h,7 @ow,7 \
      @5a,1k @1ns,5 @1t,1d g @3k,3 2l 2m 2s 2t 2w 2x 35 37 3f 3g @1z,6 @92,1f @1z,h @i6,7 2 3 20 @1i0,r @jx,4 @k3,4 6 @1x1,l @i7,6 @1u,1q @cw,4 @1u,1b \
      7 2f @1s,4 3p 42 @i8,7 @3k,1o @i9,6 @1u,1q @5e,1p @ia,5 @1q,1b 6 2o @260,3 @3f,4 @i8,5 @59,1p 2 2 @59,1n @1w0,4 @3k,1p @lt,7 @1u,1b @27r,l \
      @3t,1e @27r,m @1z,1u 0 @1ra,4 @1ph,4 20 @1wn,r @1nq,b @1wn,6 8 29 2d 2f @1ye,8 @5p,5 @1r,1a @207,e 2 @3,4 @1t,1n @n,3 @5e,4 20 @1t5,r @1d8,b \
      @1uu,7 2g 2i 35 3c @1yf,6 @5c,5 @1p,19 @1yf,i @3l,1o @75,6 20 @1t1,r @10c,b @1m4,l @cg,5 @1w,1c @1wm,c @3l,1t @13w,4 2 1 3 20 @15v,r 0 2 8 2 7 \
      @7c,6 @1m2,n @1t,1q @78,6 @1t,19 @1m2,e @3j,1o @13t,5 @1t,1q @5c,1p @13s,4 @1q,1c @1m2,f @5a,1o @123,5 @1t,1n @122,6 @1t,1c @1nv,n @1z,1t @2wq,4 \
      @gf,5 20 @11w,4 @125,6 @1z,j 1 @33u,5 3 @12a,4 @2v1,d @1p,4 @101,4 @1p,18 @2pk,g @1w,4 @104,4 @1w,1o @1bf,5 @wm,3 o @1v,8 l @1w,j 2 @325,5 4 \
      @3bi,4 @2m5,d @5h,6 @1o,19 @2ip,g @92,7 @3k,1g @1o,6 @3k,1q @1gl,7 2 20 q @1v,8 m @1w,j 3 @194,5 5 @1ep,4 @ur,h @1t6,6 @1t,1a @np,b @1i6,6 \
      @3k,1n @25t,7 21 @1k0,h g @1t,b @1k0,c @2nz,l @1t,1p @77,6 @1t,19 @2nz,f @3j,1n @25q,8 @1t,1n @5c,1p @25p,7 @1q,19 @2nz,g @5a,1o @25q,7 @5a,1i \
      @25q,8 @3j,1k @25p,9 @1t,19 @2ri,o @1z,1u @9a,1g @15m,k @1gp,6 21 @225,h @pn,b @225,d @15m,d @25n,6 @1p,19 @15m,h @25q,6 @1w,1p @25t,7 21 @228,h \
      @7g,c @228,c @15m,d @5h,5 @1o,19 @3rr,d @3g,1o @72,6 21 @222,h h @1o,b @222,c @13m,j @1t,1d @13m,e @3k,1q @25j,7 21 @1nj,h i @1t,b @1nj,c 6 8 8 \
      8 @2td,3 @39c,b @1r,1c @39c,i @1u,1c @39c,e @5b,1m @25g,8 @5b,1m @25h,8 @5b,1j @25h,7 @1q,19 @399,d @59,1p @25g,8 @1u,1l @25h,9 @1u,1a @5h4,g \
      @1u,1d @35f,k @g9,6 21 @21r,h m @1z,b @21r,c @35f,f @25e,6 @1r,19 @55m,f @25b,5 @1t,19 @55m,c @5a,4 21 @1zw,h n @1p,b @1zw,c @35b,e @3,5 @1p,19 \
      @53q,j @3l,1l @256,8 @3l,1o @256,8 21 @21m,h @18k,c @21m,c @53q,k @1t,1c @53q,d @3i,1p @d6,4 3 1 3 22 @3p4,w @5sx,9 5 6 @254,h @1t,1p @zt,4 \
      @1t,1o"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block004
