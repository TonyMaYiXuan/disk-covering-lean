module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block005

private def payload : CompactData.Payload := ⟨8265,
    "3k 0 2 1 @2,3 3 1 3 22 0 f g h i j k l m n o f 0 @1,f 2 4 2 5 2 6 @8,3 7 2 8 5 5 6 7 a 21 2a 2g 2t 2w 35 37 3n 3q 41 0 2 2 @3,3 @1t,1c 8 2a 2e 2g \
      @1r,8 1 @3k,1s 2 0 @1t,1d 7 2a 2m 2x 37 3g @1q,3 3 1 @3j,1q 1 @1s,4 @1t,1d g @73,3 2l 2m 2s 2t 2w 2x 35 37 3f 3g @1z,6 @av,1f @1z,j @9a,1g @1z,h \
      0 1 3 1 3 2 1 2 2 22 3 g f n m l k j i h @1z,j 5 2 4 2 3 @8,3 2 2 1 5 3 4 5 d p 10 21 2g 2i 2p 2t 33 35 3c 3i 3m 3z @1w,6 2 1 @1w,1q @5o,4 @1w,4 \
      7 h @1x,8 @1w,j 6 @1y,4 @8,3 3 2 2 5 4 5 6 d u 11 20 2d 2j 2q 2u 34 36 3d 3e 3l 40 0 1 2 @3u,6 22 9 i @1x,8 @1w,j 7 @1y,4 @7v,5 3 @gx,g 1 3 0 \
      @1t,1e @kh,b 1 @3k,1s @ey,6 2 22 d j @1u,8 @1t,j 8 @1v,4 @9d,6 @3j,4 b u 1c 1u 2n 2u 36 3h 3i 3p 3r 42 0 1 2 @78,6 @1u,1o @79,6 @1u,19 7 2f \
      @1s,4 3p 42 @77,4 @5e,1r @x2,4 @1u,1s @5e,1p @v8,6 @1q,1a 6 2o 39 3h 3i @3f,4 @eb,7 @59,1l @v9,5 @1u,1d g 2c 2f 2h 2n 2o 2u 2v 2y 2z 36 38 @1z,8 \
      @92,1f @1z,h @pi,6 0 @1z,3 @v3,4 @vc,6 @1z,j 1 2 2 @re,5 4 2 5 5 2 3 4 8 29 2d 2f 32 34 3p 3s 3y @1r,6 @v1,4 @1r,18 a 20 29 2d 2n 2q @1t,b @t2,4 \
      @1t,18 6 29 2n 32 @1p,6 @5a,6 22 o @1o,8 l @1p,j 2 2 3 @ur,5 5 2 6 @wn,4 6 2g 2i 35 3c @wg,5 @58,6 @1p,19 @yc,f @r2,6 @3l,1j @1p,6 @3l,1q @uo,9 \
      q @1v,8 m @1w,j 3 @8p,4 @125,5 7 @11x,4 a @11w,5 34 @11u,5 @r3,9 @1t,1l @ni,8 @1t,18 6 2j 3a @1p,4 @lo,a @1p,18 b 2d 2j 2k 2q 2r @3i,4 3o @176,4 \
      2 1 4 @5,3 23 @1et,w @1s,6 2 8 @lj,4 a @pc,7 @zy,8 @1t,1d @zy,b @3j,1r @y3,4 @3j,1n 2 1 @3j,1e @we,f @5d,1f d @uf,4 @ue,3 @ud,3 @5g,5 2 1 4 \
      @ix,4 23 1 @1lp,8 g @1w,l @1lo,7 2 0 5 1 2 3 7 2e 2p 2w 33 3j 3n 3w @ci,6 0 3 2 23 @1ng,w @1li,6 2 1 @w2,g @5d,7 @1r,19 @w2,3 @w1,3 @1r,6 @3j,5 \
      23 @1p2,w @5e,6 2 2 @ub,f @3h,5 @1p,19 c @qq,a @sl,6 @3k,1m @1p,6 @3k,1p @u9,4 @1x,4 23 @18n,w @1wc,8 @1qq,i @3q,6 @1t,1l @w2,4 @1t,1r @3m,1s \
      @2k6,4 @1t,1c @2k6,f @3k,1o @2ig,5 @1t,1n @2ig,6 @1t,1c @2ig,n @1z,1v @7k,1g @2ig,j @ra,4 @rd,4 @1lm,w @17m,8 @1en,k @1w,4 2 @m9,3 @1w,1o @v4,6 \
      2 23 @1b8,w @1id,6 2 7 @2gk,j @1t,1e @2gk,d @3k,1r @d2,5 3 3 24 @15v,15 5 7 @rn,i @1t,1o @ep,6 @1t,1p @3m,1s @rn,4 @1t,1c @rn,f @3k,1o @rn,5 \
      @1t,1n @rn,6 @1t,1c b 2e @nn,4 35 @ri,b @1u,1q @7a,1g @1u,c 0 1 3 3 @i6,5 24 @1il,15 3 5 5 a @pb,4 2t @39l,8 @2ge,4 1 @1t,1n @5d,4 @3m,4 @342,w \
      @1z,6 @342,4 7 7 6 2a 2w @37i,9 @1p,1d @37i,e @3g,1m @e7,5 @6y,3 @11y,15 6 8 8 8 @1yi,3 @35h,b @1r,1c @25j,d @3h,1n @33k,5 @3h,1k @my,7 @1q,1b b \
      2c 2n 2o 2y 2z @2xx,7 @1s,4 @1k3,4 24 i @16w,9 @1u,j 0 2 1 @23l,5 3 2 4 5 1 3 @23l,a @3i,5 @c7,4 @1q,18 8 17 1p 2w 3e 3j 3n 3r @25c,4 @3i,4 3 2 \
      24 @1ac,15 2 4 @25c,d @fp,7 @1r,18 @2zl,b @3h,5 24 @2ub,w @qg,6 @2ub,4 5 @25a,c @ag,6 @1p,18 8 p 10 2i 2p 33 @23h,7 @3g,1m @hd,9 @3g,1h @fn,a \
      @1r,19 2b @1q,5 3t @1r,4 @1s,4 2 3 25 @yx,c 3 @1s,g @1v,4 @1gx,5 2 8 5 0 7 8 g 29 2a 2g 2i 2j 2p 2q 2w 2x 30 37 3d 3j 3m 3s 3v @1y,5 @1z,1u 0 \
      @1v,4 @4t,4 25 @z8,c 3 1 @1z,j @2ck,5 2 1 @2n3,e @1q,4 3 1 @1q,1n @l8,4 @1q,19 b p 17 1p @1s,3 @lb,7 @1u,4 2 @3k,1b @1u,d @az,5 0 @3o,3 @2jq,c 3 \
      2 @93,l @2jq,6 @2sh,f @77,6 25 @12u,c 3 @av,j @u5,6 2 3 @2qq,e @5c,6 @1p,19 @3l1,h @3l,1n @1p,6 @3l,1q @cl,9 @xt,c 3 5 @1w,j @3u0,5 2 4 @1w,4 \
      @1h2,e @ck,7 @1t,1l @r4,5 @lm,3 f @36m,5 @5k,4 @1t,n @435,5 2 5 @2ue,k @1t,1p @1q3,6 @1t,1p @3m,1s 2 1 @1t,1q @210,4 @1t,1o @yf,a @1t,18 @210,h \
      @1u,1p @nl,a @13u,c 3 7 @1u,j @1cd,5 2 6 @1u,4 @1vk,c @1p,1d @1vk,e @3g,1k @29s,6 1 4 2 26 @159,w @265,6 0 0 5 0 7 7 @159,j 2 @3sb,5 2 26 @zz,w \
      @24h,6 0 0 @1n1,4 4 3a 3e 3j @1mx,4 4 @155,4 @1n,1l 2 1 @1n,1j @38e,5 @1n,19 @14w,f @55,6 26 @14w,w @16s,6 0 0 @1qa,4 7 29 2m 2x 32 3g @14v,6 \
      @59,5 26 @zl,w @2d4,8 @1mv,5 2i 39 @12z,8 @1p,1m 1 4 @3ob,6 26 e @dq,5 @dz,4 o f 3 4 @1p,l @1vk,5 @54,4 @4ws,d 4 @o,4 @6x,3 @1t,1l @1q,4 4 0 3 \
      26 @262,c @1t,n @3xi,5 5 4 6 6 5 11 2j 3d @4ns,5 @70,6 @1o,1f"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block005
