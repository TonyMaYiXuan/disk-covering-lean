module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block009

private def payload : CompactData.Payload := ⟨8115,
    "3k 0 2 1 4 1 1 2 2 2 30 q n f g h i j k l m o f 0 @1,b @s,3 3 @6,3 4 3 5 2 5 2 6 2 7 5 5 7 7 4 2a 37 3q 41 0 @1j,4 1 3 1 3 31 0 @1m,8 n @1n,c \
      @1l,4 2 4 @8,3 5 2 6 @6,3 7 2 8 5 3 5 5 c p 10 21 2g 2i 2p 2t 33 35 3c 3m 3z 0 2 1 @1v,1s 1 @5a,4 @1v,1d d 2b 2e @1u,3 2s @1v,5 3t 3z 0 @1s,4 \
      @5q,4 31 3 g f n m l k j i h @1w,d 7 2 6 2 5 @79,4 @7f,5 2 2 1 @79,4 a 21 2a 2g 2t 2w 35 37 3n @7f,5 @1u,6 31 7 h @1u,8 @1t,d 8 @1v,4 @3p,5 \
      @3v,4 3 2 2 5 6 8 8 8 u 1c 1u 2u 36 3h 3r 42 0 @5d,5 @1r,1c a @1r,3 2n @1s,3 3p @1t,4 @1u,5 0 3 31 o m @cn,8 @1t,d @a1,5 @1n,5 @7f,7 5 1 3 3 5 \
      1e 2w 3j 3n 3w @cn,4 @1p,4 2 31 @ea,m @1m,4 @ea,6 @77,5 @ea,4 2 4 4 8 20 29 2d 2q 32 34 3s 3y @6z,5 @z,3 3 32 @ao,q @8,4 @fz,8 @ee,m @1v,1t 3 0 \
      @1v,1f 5 10 2i @g2,6 @1o,1f @g2,h 2 2 1 @5,3 32 @g2,q @1w,7 4 @cg,4 @g2,l @1u,5 32 @eb,q @1t,5 6 @ed,4 @g2,l @1r,1e @g2,c @78,7 2 32 @ee,q @1t,5 \
      4 @eg,4 @ee,k @1,4 1 3 33 @90,b e @90,e @1l,6 @p0,8 4 @sq,j @1t,1o @so,5 @1t,1b @sm,i @5i,5 33 @ck,b @1u,c @sm,5 @sk,c 6 @sk,h @1r,5 @ar,b @1r,c \
      @qt,5 @qr,c 7 @si,f @1p,1b @sg,e @6z,4 0 3 33 @sg,b @1r,c @qu,7 @se,a 2 @se,b @1n,4 2 33 @e0,b @1m,c @1k,7 @sc,a 3 @dy,b @39,5 @v,3 34 @my,i \
      @vl,c @g,5 @my,6 2 4 4 7 29 2m 2x 32 3g @1q,7 @ms,4 @1q,19 a @3h,3 2n @3i,3 3p @1t,7 2 0 @1t,1b 8 29 2d 2f @1r,5 1 1 @3k,1g g @1r,3 2m 2n 2q 2r \
      2x 2y 32 34 3g 3k @3q,5 3 2 @23,5 34 e @1v,5 @24,4 @1z,9 @hb,9 @9a,c @or,c 3i 3p @cd,3 3 1 @1u,4 3 34 l @hg,5 @e8,4 @1t,9 @ha,9 @eg,c @7c,h \
      @au,6 2 34 @qk,i @e2,4 @xv,a @42,6 2 7 @16m,4 4 3a 3e 3j 3w @12z,6 @1n,1c 6 17 1p @fw,5 @an,7 @1p,1a 7 2e 2p 2w 33 @hm,7 @vo,4 3 35 @1ix,u @xh,4 \
      @qb,7 6 8 8 9 @mq,6 3i @mr,5 @1s,1p @tt,4 @1s,1e c 2c 2h 2o 2u 2v 2z 36 38 @3n,5 1 @e3,4 3 2 2 35 @1mg,u @113,4 @tw,7 @1ff,g @1s,5 35 @1kn,u \
      @187,4 @s7,7 @1a1,4 @za,a 3i @1fg,6 @1w,1u @7c,5 0 3 35 @1mm,u @5j,7 @u8,4 4 6 6 5 11 2j 3d 3l 40 @1kv,7 @3k,3 @1mm,u @3k,7 @20w,7 8 @113,4 35 \
      @210,4 2 @cm,4 0 2 3 36 @p0,s @90,6 @at,7 @qr,c @1r,6 1 1 @1r,1a @ub,f @z,3 0 @1t,1a 6 29 @xt,5 @s6,4 @3i,1e @u9,k @22,6 36 a @1w,6 f g @g6,9 \
      @12x,a @ub,c @1mk,g @g7,4 @ed,4 36 p @hw,6 g f @3s,a @183,9 @ub,c @ec,4 a @eb,4 2t @g5,8 @at,5 2 36 @qx,s @zw,c @qx,d @7a,7 @1q,1a 4 17 1p @vz,5 \
      @am,5 @1n,1a 6 2v @xn,3 3r @u9,4 @2gy,5 4 37 @qp,m @1f,5 @1kk,e 4 6 6 a 11 20 2d 2j 2q 34 3d 3e @jg,3 @12u,4 @1t,1q 2 @ra,5 @1t,1a 6 2j 3a @1p,4 \
      1 @1pu,6 @1p,1b b 2d 2j 2k 2q 2r @3i,4 3o @os,3 4 @1u,5 2 37 @vz,m @8k,7 @1pv,c 4 6 6 9 u 11 2j 2u 36 @5b,5 1 @2rh,4 @o,3 37 9 @19y,6 l k j \
      @1s,h @1o9,7 @1aj,6 @zm,4 6 1c 1u @zg,7 0 @1p,1f 2o 39 @14s,7 @3e,1f 8 @1f7,3 @1f5,3 @3g,4 @8p,5 0 3 37 @xd,m @1r,5 @1rl,e @qe,a @1p,7 @8m,3 \
      @1p,18 4 29 32 @1rk,9 2 3 38 @1rk,1n @1q,1b @1rk,i @1t,1b @1rk,g @1r,1b @xb,o 3 2 38 @xb,s @g,7 @xb,m @1u,7 38 @1td,1l @au,6 2 38 @1rk,1j @1n,1d \
      @x8,7 @al,5 @1n,1a @1ri,b @2ch,4 1 3 39 @2ud,s @2ht,e 5 5 9 p 10 2i 2p 33 @1k8,8 @1s,1p @2zl,4 @1s,1d @2zl,b @1o,1d b 2b 2i 2o 2p 2z @3h,4 \
      @2mz,8 1 3 2 39 @2zj,s @2n1,e 7 7 6 2a 2w @2mx,b @3j,3 @2xo,s @2la,e 8 8 7 @tp,4 @2l7,5 @59,8 @1q,1h @8n,9 @1q,18 5 15 @1p,3 @21t,4 @1o,1f 8 2c \
      2n 2y 38 @32q,8 @8k,6 @32q,s @2os,e @yt,4 2n 32 @px,4 @1ek,4 1 3 2 3 3a @199,u @iz,8 @1ek,m @1t,1o @1cv,5 @1t,1d 8 2d 2k 2r 34 @1cs,6 3 @2l3,5 2 \
      3a @1cs,u @17i,6 @1cs,8 8 @1cs,6 @1cr,6 @1t,5 3a @19d,u @ao,8 @v8,6 @dy,9 @30r,4 @1q,1d @1cs,b @3f,1n @54,5 0 2 2 3a m @10b,7 j k @1q,h @1sq,b 2 \
      5 @1si,f @1q,4 3 3a @1cr,u @fr,8 @1eg,g @54,7 @1p,18 @1eg,8 @aq,4 1 3 3b @3gc,i @37l,c @g,5 @194,5 3 @1co,c @3i2,7 @1r,19 @1av,j @1,4 0 2 3 3b \
      @26d,b @1x,8 @3ue,9 @an,a @3k0,4 6 2i 39 @124,6 @3k,8 @1n,16 @2ma,e @5e,a @1u,16 g @3nh,4 2o @3ni,3 2z @1w,5 @10l,3 @1w,7 2 3b @3gr,i @3i9,c \
      @g,5 @19b,5 2 3 b p 17 1p @19d,3 3e 3j 3n @e6,8 @l,3 3c @21d,w @1k0,9 @41w,g @l3,4 @1t,1c 8 2a 2e 2g @1js,7 @59,4 @3k,1o 2 @2dn,4 @3k,1l @vm,4 \
      @1r,1e g @1r,3 2l 2m 2s 2t 2w 2x 35 37 3f 3g @7a,6 @2kv,5 3 3c @28m,w @14l,6 2 1 @1da,4 6 2g 2i @43r,5 @1p,6 1 2 @1p,19 @32n,f @dm,5 1 1 3 3d \
      @3a1,s 2 5 @39z,4 @lt,7 @4cr,f @1r,1o @2hi,5 @1r,1d 9 2c 2h 2u 2v @3dh,3 @4eh,7 @62,4 3d @3dg,s 2 4 @37v,4 @1kb,7 @4sv,i 3 @1r,3 @3bk,s @3b9,4 \
      @cv,7 @b,4 @4sv,k @1v,1r @3q,5 0 3 3d @3de,s 2 3 @5h,7 @3de,g @5f,6 3d @3de,s @5e8,4 @e,5 @3de,i @32k,7 3e @ao,k @9l,4 @2g4,u @8w,7 @1q,19 \
      @1md,8 @32m,8 @1p,19 @2g0,b @3g,1g 8 29 2n 2y 32 @14x,4 @1r,a @c7,k 3 @3pm,b @1kk,8 5 0 7 7 6 2i 2p 30 3j 3m 3v @491,6 1 2 3 3e @2fo,i @4xi,5 \
      @3eq,f @491,k @1t,7 @491,i @4xi,5 @14y,f @1dq,6 @jb,d @gb,5 3e @dx,k @1qh,5 @2hf,p @ky,8 @1n,19 @48z,8 @c2,7 @1p,1a @2hh,b @21v,5 3 3f @10y,15 \
      @3eq,k @1t,1p @3eq,4 @1t,1c @3eq,d @1p,1c @21v,c @28y,5 2 3f @14c,15 @21v,h @1t,4 3f @3b8,w @1l0,8 @hf,4 4 @3em,3 @21s,6 @1n,1d @21s,7"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block009
