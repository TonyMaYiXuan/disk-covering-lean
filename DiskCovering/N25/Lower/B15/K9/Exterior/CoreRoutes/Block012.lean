module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block012

private def payload : CompactData.Payload := ⟨8009,
    "3k 1 @1,3 2 @1,3 3 4h 0 f g h i j k l m n o e 0 @1,b 3 3 2 3 2 4 2 5 2 6 2 7 2 8 5 3 5 5 8 2b 2i 2p 33 3c 3m 3t 3z 0 1 3 @1o,4 1 2 4h 3 g f n m l \
      k j i h @1p,f 7 2 6 2 5 2 4 2 @15,4 1 5 5 7 7 6 2a 2w 37 3n 3q 41 0 @3a,6 0 3 4h o m n @3e,7 @1n,f 1 2 @10,4 @3g,7 5 1 3 3 5 1e 2w 3j 3n 3w \
      @1m,7 @39,3 @1m,16 7 17 1p @1n,3 3r @1o,8 2 1 @1o,17 4 17 1p 3j @1l,3 @1m,7 4h q @1k,8 m @1l,f @w,6 @89,7 5 2 4 4 4 29 32 3s 3y @36,4 @86,5 4i \
      @9s,m @79,5 0 @9s,f p 10 @9t,5 3z 0 2 1 @1p,1m @d5,4 @1p,1d @d6,a @9w,6 2 4i @d6,m 2 7 2 6 @6,3 @d6,r 1 2 4i 7 h @1o,8 @1n,d 8 2 7 @6,3 @ev,9 5 \
      6 8 8 4 1c 1u 3h 42 @6m,4 @1l,1c 7 1c 1u 2n 3h 3p 3r @1o,4 @3s,4 0 3 4i @d5,m 2 @x,3 @6r,6 @gf,j @jq,6 4i @d6,m @45,4 @6,3 @d6,o 1 2 3 4j @9s,b \
      f @9s,k @51,5 @d8,m @1r,1l @da,6 @1r,1d @qi,c @1r,4 2 4j @dc,b @1r,c @dc,9 @70,5 @de,h @1q,6 4j @bt,b @1p,c @bt,9 @3m,5 @dg,f @51,4 0 3 4j @bs,b \
      @1n,c @bs,9 @ij,8 @bu,b @1o,6 @3b,3 @1o,18 @sb,b @1r,5 2 4j @dk,b @1q,c @dk,9 @6w,5 @qs,j 1 3 4k @a4,w @8l,5 @a4,4 4 5 6 a 11 20 2d 2j 2q 34 3d \
      3e 3l 40 @qw,7 @1t,1m @r0,7 @1t,1b b 2d 2j 2k 2q 2r @1t,4 3o 40 0 @8s,7 2 4k @dt,w @22,5 @dt,4 4 5 6 9 u 11 2j 2u 36 @5f,7 @1t,6 4k @dw,w @fn,8 \
      5 5 6 7 4 2a 37 @fj,3 @57,6 0 3 4k @c8,w @ak,8 5 2 3 4 6 29 2x 32 3g @ak,7 2 3 1 3 4l @6y,q 3 4 @ak,w @1t,1o @ak,5 @1t,1d @ak,g 3 @gw,4 4l @ak,q \
      3 @yf,7 @ak,n @3k,4 0 3 4l @8x,q @1a7,8 @8x,i @1p,6 1 2 @1p,19 @l4,e 4m @hi,15 @1by,j @1r,1k @l0,9 @1r,1a @yq,b @kx,6 4m @kx,15 @yq,e @3,5 4m \
      @ku,15 @yq,f @1n,1b 6 @1c8,5 @1c7,6 @dm,4 4m @mj,15 @1c9,f @3,3 4m @yp,w @178,8 @yp,c @ip,5 3 4n @a3,m @1z9,a @18t,c 9 @bu,6 3i @dm,5 @1s,1p \
      @22t,4 @1s,1e 8 2i 2o @3j,7 @1p,6 1 2 4n @dn,m @22v,a @1cd,j @3g,a 9 i @c1,8 @1p,f @c4,5 @fi,a 5 0 7 7 5 2j 30 3d 3j 3v @3d,7 0 3 4n @bz,m \
      @21b,a @1ce,j @51,9 @1o,18 6 17 1p 3e 3j @24o,7 1 1 2 4 4o @8h,b l @do,b @dm,5 5 3 4 9 @6s,4 @m,9 @mg,5 5 7 8 9 2 8 0 0 7 1i 1p 3n 3q 3u 3w \
      @1ww,7 0 @24,1p 2 3u @1i6,4 @43,22 @6x,5 @43,1t @2jf,5 @43,1r 9 2l 31 3f @44,4 3x @88,3 4 2 @or,4 2 4o @h2,b @26,c @rb,5 5 6 7 9 @iv,4 @m,9 \
      @v1,5 5 2 3 9 @qi,4 3 30 3u @fp,3 4 @45,4 @20,1p 7 2i 30 3c 3m 3u 3v @op,3 @69,4 1 4 2 4o j @20,5 @29,4 @24,d @1i,d @m,9 @7z,4 @6a,6 6 0 0 4 35 \
      3z 40 @aa,3 @89,5 0 3 4o @i6,b @21,c @4,4 1 5 1 2 9 @8l,4 @m,9 @w5,5 5 5 6 @21,5 5 1j 1w 3m @43,6 @p,4 @22,1o 1 3v @40,4 3 @uu,4 4p @sy,i @y1,e \
      @8j,6 2 8 @y5,4 a 20 29 2d 2n 2q 32 34 3p 3s 3y @18d,7 @1t,1b g 29 2d 2f 2m 2n 2q 2r 2x 2y 32 34 3g 3k @1z,3 0 @2hd,5 @1z,4 p @bu,6 g f @1z,a \
      @up,b @9l,8 2 7 @wq,4 a 10 21 2g 2i 2t 35 @10b,7 @3r,5 2 4p @13q,i @15a,e @i,5 @13q,4 @tf,4 @2us,3 @rq,3 @1i2,5 0 @1o,1b 6 2v 3a @tf,7 3 @h3,4 3 \
      4q @1fj,u 3 5 @2rl,9 @1ds,b @1c5,4 @1p,1l 3 0 @1p,1h 2m 37 3g @13j,5 @1p,1f 5 2m 3f @1o,3 @39r,5 @a4,4 4q @1kj,u 3 @2wn,a 3 5 5 6 10 2i @18l,6 \
      @j,4 1 1 3 4q @1iw,u @1wp,8 2 2 5 4 6 6 6 11 2j @272,8 @1p,1m @6q,7 2 4q @1ix,u @21x,8 2 7 @1p,d @iq,4 1 2 3 4r @8g,q @f6,6 3 6 @8g,7 @53,d \
      @1p,1m @126,4 @1p,1e 7 2j 2k @26s,8 @bv,5 2 4r @bw,q @pq,6 3 @bw,8 @6t,d @1q,6 4r @a7,q @dn,4 0 0 @dn,8 @f9,4 @2h9,b @1n,1c @lz,9 @6p,5 0 3 4r \
      @1wf,q @ye,6 @bw,8 @ut,4 @2iy,a @1q,5 2 4r @dj,q @kc,4 @3e,5 @dj,6 3 5 5 5 @im,3 @il,5 @bv,4 2 2 4s @3ik,q @f3,a @2kk,o @1r,1k @2ki,7 @1r,19 \
      @2kg,e @3uc,5 @1s,3 @3m5,q @m2,a @2ke,k @1r,5 4s @3kn,q @413,c @2uw,4 @1y4,9 @6x,4 4 1 2 4t @ir,e @1ac,6 @52,4 @289,a @24,5 f 5 3 4 5 d 2b 2e 2g \
      2i 2p 2s 2t 33 35 @2fc,5 @ai,4 @1y,4 4t 6 @1u,7 f g @1w,5 @18j,7 @bx,6 @18j,6 @1w,5 h @3l,4 a 21 2a 2g 2t 2w 35 @zz,6 @3r,7 @1t,1k @1r,6 @1t,1c \
      d 2a 2e 2g 2l 2s @1v,4 @1q8,3 @1yd,5 3 @l3,4 4u @q5,s 3 @oh,5 @28y,8 4 @10b,9 @tj,6 @1p,1b @2cf,d @1s,1f 8 2b 2o 2z @1r,3 @424,5 @1q,5 2 4u \
      @tn,s @1r,7 @2cf,7 @397,8 @6v,9 @ry,s 3 @e5,5 @3oq,8 7 @426,a @1n,1e 5 @1n,3 3r 42 @6p,a @1o,19 2c 38 @1o,3 @6m,a @tj,s 3 @121,5 @3oo,8 @33k,d 1 \
      3 2 4v @42a,1o @1r,1k @42a,7 @1r,1c @4fm,b @3af,5 2 4v @42a,1i @1q,6 4v @42a,1g @1n,1f @33k,8 @6r,7 2 4v @40l,1g @38l,6 4w @2yc,q 0 j @bx,s \
      @1r,1o @54n,5 @1r,1e @4e7,e 2 1 2 4w @31u,q 0 l @4e7,r @1fq,5 4w @2yi,q 0 h @306,o @3h5,7 @1o,19 @4ck,c @fd,5 4x @38o,w @3mb,a 4 @ac,f @1r,1m \
      @5ez,6 @1r,1d @3pt,c @21x,4 2 4x @3c6,w @3pt,a @1e2,9 @m9,7 0 3 4x @38u,w @3mh,a 2 @5f5,b @ma,5 @1o,19 @ac,d @fi,4 4y @6u,16 @ko,h @1r,1l @ko,6 \
      @1r,1d @405,e 2 1 2 4y @ac,16 @4yv,g 0 3 4y @8o,16 @ko,c @409,5 @1o,19 @5pj,d @w,3 4 4z @1gx,u @4ah,r @1r,1n @3g7,6 @1r,1d @ac,a 4 @63,6 4z \
      @1kf,u @ac,m @1yn,5 1 @1p,3 @1h6,u @48u,n @53,5 0 3 4z @2cf,s @20l,c @c1,a"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block012
