module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block003

private def payload : CompactData.Payload := ⟨8338,
    "3k 0 2 2 @3,3 2 3 2 1w q n f g h i j k l m o e 0 @1,f @w,3 4 2 5 2 6 2 7 5 4 5 6 6 2j 3a 3d 3e 3l 40 1 @1,3 @1n,1c b 2d 2j 2k 2q 2r 34 @1r,3 3o \
      40 0 @1q,4 2 2 3 1 1w s @1s,15 d u 11 20 2d 2j 2q 2u 34 36 @3m,a 1 3 3 1x 0 @1t,8 n o f 3 @1v,g @20,6 6 2 7 2 8 5 0 7 8 g 29 2a 2g 2i 2j 2p 2q \
      2w 2x 30 37 3d 3j 3m 3s 3v @1y,4 @2,3 @1z,1w 2 1 @1z,1v 2 @3,4 @1z,1w @3y,1v 0 1 3 3 @f5,4 2 1x 3 g f n m l k j i h o f 3 1 @1z,l 3 2 2 2 1 5 1 \
      2 3 4 3a 3e 3j 3w @1n,5 3 1 @1n,1m 2 1 @1n,1j @ig,5 @1n,19 b p 17 1p 2p 2w 33 3e 3j 3n 3r @1u,6 2 @54,1c @1u,i @5b,1c @1u,d @e9,4 @ag,4 1x 7 h \
      @1v,8 o f 3 2 @1u,l 4 @1w,4 5 2 3 4 7 29 2m 2x 32 3g 3s 3y @1q,5 @79,4 @1q,19 a 20 29 2d 2n 2q 32 34 3p @1t,3 @ht,5 0 3 2 1x 9 i @1u,8 o f @i,3 \
      @1t,k 5 @1v,4 5 3 4 5 6 2i 39 3c 3i 3m 3z @1p,6 @3i,4 @1p,18 d p 10 21 2g 2i 2p 2t 33 35 @1w,5 @jf,5 @3l,1k @1p,5 @3l,1r @g7,9 e @mz,5 @n8,4 o f \
      3 4 @1w,l @zr,5 @8z,h @g6,8 @1t,1p @g5,4 @1t,1l @10c,5 0 3 1x d j @7c,8 @1t,p 6 @7d,4 @12a,4 5 11 2j 3d 3l @13w,5 @3k,5 @1o,19 @13y,e @46,4 \
      @3k,1l @1o,6 @3k,1r @g5,7 @3k,1f @177,5 @3k,1d g 2d 2f 2h @1cw,4 2u 2v @3m,5 @1cz,3 @p5,9 i @cj,8 @i2,4 5 @1z,l @1fv,4 4 @i2,k @nj,8 @1v,9 @3v,4 \
      6 @1w,l @1f1,5 @7f,j 1 3 0 @1w,1e @1k8,7 @nj,a @3l,1o @ir,4 @1am,4 j @zy,5 @9e,4 @1w,p 8 2 7 2 6 5 6 7 8 b u 1c 1u 2n 2u 36 3h 3i 3p 3r 42 @ia,5 \
      @1u,1t @1ea,6 @1u,1l @1i2,4 @3o,1q @5g,4 @1u,1t @5i,1s @1yr,4 @1u,1c 6 2o 39 3h 3i @1p,5 @1pa,7 @3j,1n @1p5,7 @1u,1n 2 1 @1u,1q 3 @rl,7 @1u,1p \
      @5i,1r @17j,4 @1u,1r @1t,4 @1u,1o @281,a @1u,18 g 2c 2f 2h 2n 2o 2u 2v 2y 2z 36 38 @1z,8 @k6,1f @1z,l @9g,1e @1z,j @ir,1g @1z,l @3y,1v @1fu,a o \
      @119,8 l o f 3 7 @1z,l @2ju,5 5 5 6 7 a 21 2a 2g 2t 2w 35 37 3n 3q 41 0 1 2 @14t,6 @1t,19 7 2a 2m 2x 37 3g @1q,3 @1ft,9 @3j,1k 2 @18c,7 @3j,1h \
      @1fs,a @1q,18 g 2a 2e 2g 2l 2m 2s 2t 2w 2x 35 37 3f 3g @78,6 @14t,5 4 1y @2j1,c @1v,j 5 2 6 @6,3 @2j1,4 6 8 @18f,j @1u,1s @99,4 @1u,1n @18f,5 \
      @1u,1r @5i,1s @1s,5 @1u,1q @376,5 @1u,1b @18f,d @3j,1r @pl,5 @1u,1p @td,5 @1u,1n @18f,5 @1u,1s @5i,1r @18f,5 @1u,1q @18f,4 @1u,1o @3k2,7 @1u,1b \
      @18f,n @1z,1x @9g,1e @18f,n @1z,1x @3y,1v 0 1 4 @zg,6 1y @37v,c @1z,j 4 2 3 @2f8,5 1 5 2 4 @2rq,e 4 @zf,6 @1t,1q 2 1 @1t,1m 2 @5g,7 1y @39q,c \
      @7e,l 4 @3dc,6 5 3 5 @2kl,j @3r,5 1y @34j,c @1w,j 6 2 5 @3v,6 5 4 6 @2kl,j @1w,1e @2kl,b @3l,1t 2 1 4 @3t8,5 1y @34i,c @1w,j 0 2 1 @2s0,6 5 1 3 \
      @3py,7 @1n,4 @2o4,4 @1n,1i @pz,5 @1n,19 @3nx,f @ch,7 @1u,18 8 17 1p 2w @3ri,7 @ni,4 @1r,4 @30s,c @1r,j 7 @lm,5 @30s,4 5 7 @1s2,h @1t,1d @1s2,d \
      @3j,1p @1s2,4 @3j,1n @fu,7 @3j,1k @144,6 @1t,1c @1tv,l 4 0 3 @1z,3 g @39n,b @1z,j 1 2 2 @p2,5 4 @qv,4 @40i,9 @ow,9 @1q,18 6 29 2n 32 @sh,5 @l5,7 \
      1y @3d2,c @3f,14 @73,6 @74,4 @1q,18 g 29 2d 2f 2m 2n 2q 2r 2x 2y 32 34 3g 3k @3ri,7 @5g,5 1y h @2by,8 l @1z,l 8 2 7 @qv,6 @1z5,k @eh,5 @1u,19 4 \
      @1rs,3 @1va,7 @3h,1p 2 @lh,7 @3h,1e @1nu,7 @1n,1b @2ix,m @g2,4 1y @3k7,c @1z,j @86,4 @2bx,5 @153,4 @4d0,a @jp,7 @1p,18 9 p 10 2i 2p 33 @4b7,7 \
      @3h,1n @si,9 @3h,1i @oy,a @1s,18 b 2b 2i 2o 2p 2z @1t,4 3t @73,5 @5c,5 1y @2kn,c @1u,j 3 @1dv,5 @2kn,4 4 6 @497,b @cf,6 @1o,18 a @1a1,5 @5ex,4 \
      @47g,5 @3h,1l @jd,9 @3h,1l @ca,7 @3h,1f @jd,a @1o,18 @5lv,f @qd,4 1 3 1z @1vp,r k @1vp,g 8 @on,3 @2t1,b @1r,1c @2t1,i @1u,1s @5dz,4 @1u,1a @vq,8 \
      @72,1p @24h,5 @58,1p @4c5,6 @1u,1r @72,1l @2w8,4 @1n,1c @2w8,d @56,1q @3ga,5 @1u,1r @70,1m 2 0 @5b,1d 7 2f @3f,4 3p @2zl,7 @57,1r 2 2 @57,1i"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block003
