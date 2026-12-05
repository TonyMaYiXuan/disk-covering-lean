module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block007

private def payload : CompactData.Payload := ⟨8534,
    "3k 0 1 2 @1,3 0 4 2 2d q n f g h i j k l m o f 0 @1,9 2 @w,4 3 2 4 @e,7 6 2 7 5 2 3 4 5 29 32 3p 3s 3y 0 1 2 3 @v,3 1 3 2e 0 @1n,8 n @1o,d 2 2 3 \
      @6,3 4 2 5 2 6 @8,3 7 2 8 5 4 6 6 d u 11 20 2d 2j 2q 2u 34 36 3d 3e 3l 40 0 2 1 @1w,1u 3 0 @1w,1f 6 2d 2j 34 3d 3l 40 1 1 @3l,1g g 2d 2f 2h 2j \
      2k 2q 2r 2u 2v @3n,5 3o 40 0 @1y,7 2 2e 3 g f n m l k j i h @1z,d 7 @1r,5 5 2 4 @27,5 2 2 1 @5k,j @9c,9 7 h @1x,8 @1w,d 8 2 7 @as,5 5 @b4,4 2 3 \
      2 2 5 5 7 7 a 21 2a 2g 2t 2w 35 37 3n 3q 41 @99,a @1t,1k @96,9 @1t,18 6 2a 2m 37 3g 3q 41 @96,a @1p,18 g 2a 2e 2g 2l 2m 2s 2t 2w 2x 35 37 3f 3g \
      @3o,4 @96,9 @ia,q @1r,5 4 2 5 @ia,7 3 5 5 d p 10 21 2g 2i 2p 2t 33 35 3c 3i 3m 3z @k6,5 1 1 2 4 2f @d1,q @k4,7 l @1u,4 @d1,6 a @b1,5 34 @az,7 \
      @lz,4 @1t,1b g 1 c u 11 2d 2f 2j @eu,4 3a @ke,7 @3s,1r @ow,5 @3s,1t 1 1 @3s,1g 8 2d 2k 2r 34 @kd,6 4 2 @10,4 2 2f @kd,q @b1,4 @1,3 j @d4,4 @kd,6 \
      b 20 @3n,3 @kc,5 @9c,4 4 @3k,4 @1u,1b 8 u 11 2j 2u @1r,5 @cv,5 1 4 2 2f j @1n,5 @1w,4 @1r,d @1f,5 @b,5 f @h3,4 2 6 5 0 2 2 i i j 10 1i 20 21 29 \
      2a 2d 2i 2j 2t 30 32 3c 3l 3q 3u @m,3 @7b,4 0 3 2f o m @gu,8 @21,d @gv,7 @3s,5 @s4,5 5 2 4 4 6 29 2x 32 3g @z4,3 @az,6 @1p,1b a 20 29 2d 2q 2x \
      32 34 @1t,4 @v,3 3 0 @4,3 2g @av,b l 0 0 0 o 0 h @av,6 @5n,4 5 3 4 9 @12p,8 @m,5 @vs,5 5 7 8 9 2 8 0 0 5 3n 3q 3u 3w @md,3 2 2 3 1 1 @22,1p 4 1i \
      1p 3u 3w @21,5 2 0 @43,1q 3e 3l 3u 3w @iz,5 @65,1z @22,4 @65,1x @21,4 @65,1x @n5,4 @43,1t 31 3u 3w 3x 0 1 @41,5 2 2 2g @ll,b @21,6 n @1f,5 \
      @10j,5 5 6 7 9 @lr,7 @21,6 @184,5 5 2 3 9 @km,4 7 2j 30 3d 3l 3u 3v @19w,4 2 1 @4,3 @24,1o 3 30 3u 3v @20,4 2 0 @44,1r 2i 30 3c 3m 3u 3v @12y,4 \
      @69,6 2g @16t,b @24,6 @mi,5 @7d,4 @7n,7 6 @24,b @175,5 @8v,5 2 0 0 3 3q 3u @kh,4 @65,6 @20,1n 2 1i 3u @1z,5 @64,4 @3z,1o 3l 3u @1pj,5 @5z,1x \
      @20,4 @5z,1v @1z,4 @5z,1x 3 0 3 @5z,5 a @k4,6 f g @e2,8 k @1e,5 @1gi,5 @e2,5 7 @20,b @4,4 1 5 1 2 @20,6 3m @dy,3 @m5,4 @a3,4 @20,1n 9 @1de,3 3m \
      3s 3v 3y 3z @166,4 @47,6 2g e @25,8 @66,8 @6,4 @nr,f @26,9 1 @i8,9 3 @66,8 @47,7 @20,1n 9 2t 35 @188,4 3z 40 @cb,3 @sh,5 0 3 2g @16m,b @ac,c \
      @5q,d @ac,d 5 5 5 6 @ay,5 3 1j 1w @oe,3 @10n,6 2 2g @1r4,b @20,6 g @3k,i @20,9 @8y,d @si,a @45,6 @24,1o @si,6 @qe,8 @20,1m 6 @si,4 3v 3z 1 1 \
      @1gi,4 1 3 3 2h @1nv,g 3 @n,3 @7v,b k @1p,4 @1nv,5 1 8 8 5 2b 31 3k 3t 3x @1l,4 @m6,4 @1o,1a 8 2b 2l 2s 31 3f @1r,3 0 @1o,5 0 3 2 2h 9 @1lv,6 l \
      k j @1r,7 2 2 1 @b9,b m @58,4 @2a2,4 @5,3 4 8 29 2d 2f 32 34 @2j3,4 @1r,5 1 2 @1r,1a 4 29 32 @1jt,4 3 @aw,4 @1n,3 @h6,b @1n,6 5 @2ex,6 @1,7 @k,3 \
      @2mq,6 @244,4 a @243,4 @gw,3 @241,4 @1p4,4 @58,4 2h d @1r3,7 l k @1t,7 @1qz,a @1,4 n @6y,5 5 2 4 @1t,4 6 2g 2i 35 3c @1p,4 @3j,7 2h i @3h,8 \
      @55,8 6 @87,4 @1p,9 g @cm,4 @1yi,4 @1ul,e @27h,6 @ae,3 @1ul,g @69,4 @dt,b @1r,4 @1ul,6 @2gn,h @1t,1s @e0,8 @1t,1k @73,4 @1t,1o @275,7 @1t,1b b \
      2e @2ii,4 35 @2if,5 @jg,a @1u,18 5 2e 35 3g 3n @1d9,8 2 3 2i @2v8,s 3 @1h9,5 @l4,7 @2k3,i @196,6 @1w,1q @n1,4 @1w,1d 5 10 2i @hx,3 @2ri,4 @1o,1e \
      g 2b 2e 2g 2i 2o 2p 2s 2t 2z @3m,5 3t 3z @1qs,6 2 3 2 2i @30o,s @1z,7 @2eh,6 @ej,f @98,9 @2va,s 3 @pf,5 @bc,4 2 2 5 6 8 8 8 u 1c 1u 2u 36 3h 3r \
      42 @93,a @1r,18 a @1r,3 2n @1s,3 3p @1t,3 @90,9 @1t,18 5 15 2n 3h 3p 42 @90,a @1o,18 d 2c 2f 2h 2n 2u 2v 2y 36 38 @3k,5 @8x,9 @30f,s 3 @23q,5 \
      @wr,4 @3ip,4 4 4 8 @2hx,4 32 34 3s 3y @ll,4 1 4 1 2 2 2j @cn,c @16d,b @1x,6 @324,9 2 8 5 0 7 8 8 29 2j 2q 30 3d 3j 3s @18p,4 2 1 4 0 3 2 2j \
      @cf,c 3 @xs,a @1r,6 @35u,9 @1f5,5 3 6 2v 3a 3e 3j 3r @2h8,5 @3g,6 @1p,18 5 17 1p 3e 3j @2cr,5 @3e,5 2j @8r,c 3 @14m,b @1o,5 @2ud,5 @8r,7 2 3 \
      @2qh,a @3e,7 @1p,19 @16i,7 @xo,4 2 1 4 2j @14p,c @9r,6 @c9,g @14p,7 4 5 @34y,g @1t,1r @316,5 @1t,1n @1t1,5 @1t,1n @fo,5 @1t,1d b 2d @3sx,4 @1t,4 \
      3o @1u,3 @5g,1g @1u,c 0 @ft,5 @fw,4 @1dv,9 @1u,4 @266,b @1u,5 @3lo,b @1u,4 9 @1dw,6 @92,7 @g0,5 2k @xr,i @1i,a @mr,6 @m,6 @36h,b @16k,6 4 1 2 \
      @1p,19 8 29 2m @1q,3 3k @hr,5 4 @8y,5 2k 1 @l3,8 g @1r,9 @3zs,9 @l0,6 @1r,7 5 7 7 4 2a 37 @z2,5 @55,6 2k 6 @3c,7 f @1n,a @38,b @q1,4 @1n,7 \
      @3mp,j @1t,1q @jl,5 @1t,1n @1j0,5 @1t,1n @ji,6 @1t,1c @hr,g @1u,1q @qu,5 @zc,4 2k @12u,i @3kn,4 @1ds,8 @115,6 @1u,5 1 3 @zc,9 @fy,7 @1p,1a @zc,7 \
      @fv,7 2 2k r @fv,8 f @1o,9 @xd,9 @1u,5 @11k,7 @57,4 @l4,b @44p,5 @1,3 2l @jf,b d @16,6 @1w,5 @20g,5 @17t,6 @1o7,n @1s,1p @cd,5 @1s,19 @1mb,i \
      @1t,6 0 3 2l @n3,b @1v,c @tt,5 @181,6 2 @73,5 5 11 2j @260,8 @3f,5 @19r,b @1k,c @42c,5 @1m,8 @4ix,6 2w @1nn,7 @1l,7 @17z,b @1l,c @1y7,5 @1n,8 \
      @1ls,g @8h,9 @1p,1f @8e,a @1p,14 @1lp,f @8b,9 @2x0,b @1s,c @54g,9 @43i,5 @h2,4 1e 2w 3j 3n @1i2,5 @3c,6 @iq,b @1k,c @1i,b @1n5,f @2u3,7 2 3 2m \
      @dd,b @36d,6 @3sk,z @j5,5 @44y,8 @1qx,6 @20,1l a 1i 1p 3e 3l @24,4 @34c,3 @3kn,6 @45,1o @450,8 @65,1y @22e,8 @65,1x @3kt,6 @65,1u @24q,8 @20,1l \
      7 1i 1n @3ek,3 40 @55m,5 @22,1q e 2k 2l 31 3e 3f 3l 3n 3o @6a,3 3x @cg,4 @af,6 2 2m @qj,b @29,6 @430,z @4b,5 @478,d @22,1o b 2i 2j 30 3c 3d 3l \
      @459,4 @26,5 @3ew,5 @48,1m @47c,8 @3r8,6 @22,3 @382,b @22,6 @3p2,z @1,4 @3r6,b @1y,1n @3r4,a @3ix,9 2n @2e2,i @3h9,d @2m,5 @2e2,6 2 2 5 2d \
      @514,3 3u @2zh,9 @1o,19 8 2d 2m 2t @52u,7 @3ix,7 2n @3h6,c @i,3 @1r,6 @1q,c @3h6,8 @1ge,d @3iv,6 @1p,19 @1ge,3 @2he,5 @3iw,7 2n @3iw,c @2m5,a \
      @1o,d @3iw,6 @59z,f @55,6 2n @253,i @3iu,d @6v,6 @253,4 @57y,c @3h,7 2n @3iu,c @30h,a @1p,d @3iu,6 @1zq,e @a7,4 @39o,c @2t4,a @1n,d @39o,6 \
      @1zq,k @1t,1p @dt,8 @1t,1k @3iq,8 @1t,1k @3iq,9 @1t,19 @5pv,9 @j6,a @1r,18 6 @1q,4 3o 40"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block007
