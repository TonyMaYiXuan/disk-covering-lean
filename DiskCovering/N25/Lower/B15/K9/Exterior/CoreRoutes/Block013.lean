module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block013

private def payload : CompactData.Payload := ⟨4895,
    "28 1 @1,3 3 1 2 2 3 50 0 f g h i j k l m n o f 3 0 @1,c 2 3 2 4 @6,3 5 2 6 2 7 2 8 5 0 7 8 6 2i 2p 30 3j 3m 3v 0 1 3 2 2 1 3 0 3 50 3 g f n m l k \
      j i h o f 3 1 @1p,d 6 2 5 @6,3 4 2 3 2 2 2 1 5 1 2 3 5 1e 2w 3j 3n 3w @1o,7 1 2 @1o,19 7 17 1p @1p,3 3r @1q,3 2 @1s,6 50 9 i h @1s,7 o f 3 @54,d \
      2 8 2 7 @1w,6 @1u,4 5 3 4 5 8 p 10 2i 2p 33 3c 3m 3z 0 2 1 @1r,1p @8j,6 @58,3 o m n @8n,7 o f 3 7 @1r,d @y,3 @8r,6 @8p,4 5 5 6 7 6 2a 2w 37 3n \
      3q 41 @57,4 2 @3,3 4 51 @aa,c @a9,d @1j,7 3 6 @aa,7 4 6 6 a 11 20 2d 2j 2q 34 3d 3e 3l 40 @59,4 @1t,1e 6 11 2j @1p,4 @ds,4 @1p,1e 3 @3b,4 1 4 \
      @55,6 51 @c1,c @1m,f @8e,5 3 @c1,8 4 6 6 8 u 11 2j 2u 36 3d @1r,4 3 0 @1t,5 51 @ab,c @1r,f 8 2 7 2 6 3 @ab,8 6 8 8 6 2o 39 3h 3i 3r 42 0 @50,6 0 \
      3 51 @a9,c @1p,f 1 2 2 2 3 3 4 @a9,7 2 4 4 6 29 2x 32 3g 3s 3y @a9,5 3 1 3 2 52 @6r,o 3 3 @6r,6 @5d,5 @6r,4 3 5 @fg,e @1r,1n @a9,5 @1r,1e 2b \
      @1q,5 3t @h7,3 @1p,5 1 2 52 @ae,o 3 7 @ae,6 @c8,5 @ae,4 5 7 @h7,8 @3g,a @ac,o 3 @ac,7 @rj,5 @ac,4 0 7 7 5 29 30 3j 3s @rg,3 @3d,8 @ab,o 3 @jt,5 \
      2 3 @pu,5 @ab,4 1 3 3 4 17 1p 3j @pp,4 2 3 @3e,4 53 @6r,m @1h,4 2 4 3 5 @a9,q @1r,1o @6s,6 @1r,1c 2 3c @ra,4 @t3,6 53 @a3,m @88,4 2 5 3 @a3,f 4 \
      2a 37 @r8,5 @1o,6 53 7 @a0,8 i @1n,d @k9,9 @y7,8 @kd,4 4 1c 1u 3h 42 0 @y1,4 @1n,1k @6g,5 0 3 53 @bn,m 2 @lw,5 @gv,4 @bn,c @133,8 @1p,6 2 53 q \
      @1n,8 m @1o,d @ni,9 @16i,8 @nm,4 4 29 32 3s 3y @ub,6 2 1 4 54 @183,f @14s,b @zc,8 @8m,5 @183,4 7 8 29 @184,5 @gp,4 4 @1r,5 2 54 @16h,u @6l,4 \
      @by,5 1 @52,4 @16h,c @1s,5 54 @14q,f @14s,b @8j,6 @8h,8 @r1,h @1r,1o @6x,6 @58,3 @16h,f d @8q,g @8o,8 @pa,b @xx,5 1 3 2 3 55 @ih,q 3 4 @a,5 \
      @1gr,8 @16h,h @1t,1f @16h,a @1p,1f 3 3l 3o @14q,4 @fg,5 2 55 @m0,q 3 6 @a,5 @16h,l @3b,6 0 3 55 @iu,q 3 2 @fp,c @14s,c @1p,6 1 2 @1p,19 @iv,5 \
      @ax,6 0 2 4 56 @6p,k @4o,4 @12v,8 @5h,7 8 5 0 2 2 4 j 1c 30 3h @1n,6 1 1 @1n,1a b i j 1i 20 29 2d 2j 30 32 3l 3u @1u,6 2 0 @1u,1a 7 j 29 @1q,5 \
      @o1,7 @3k,1b 7 @3g,9 @1o,4 1 4 2 56 j @bw,5 @c5,4 @1q,b @bo,7 @8l,5 @ce,7 @c0,4 2 11 3d @1l,4 @1m,5 56 @di,7 g f @3b,c @pe,5 @y,4 @1l,7 8 2 7 \
      @ke,5 2g 2w 35 37 3n @19o,6 @49,4 57 @50,b e @215,i @213,b @19m,9 @5u,5 0 3 57 @gw,b e @sx,m @sv,8 @210,b @5o,4 @1m,18 @1b6,3 @uf,4 @1n,6 2 57 5 \
      @12u,a e @ga,6 @1m,9 @1g9,7 @12s,5 @ib,5 2n 32 3p @ib,8 @1n,4 @ub,b e @20s,i @20q,a @u9,g @1em,4 57 s @12v,a e 3 8 @1p,d @da,7 @12t,5 6 8 8 7 1c \
      1u 2n 3h 3p @1s5,5 @25y,5 3 58 @1my,u @qq,b @1qg,h @1r,1m @dc,5 @1r,1d 5 2b 33 3c @1qd,4 @qs,5 1 2 58 @1qd,u @ua,b @1ga,b @u6,6 58 @1on,u @sh,b \
      @1d0,c @3d,6 @1o,19 @1qb,9 @1q,4 3 59 @10u,q @1g5,6 @1qb,p @1r,1n @a3,5 @1r,1d @a4,9 @5y,6 59 @14e,q @1ym,6 @1qe,i @39,6 0 3 59 @12l,q @3h,c \
      @a4,d @1o,6 1 2 @1o,19 @a4,b 2 1 4 5a @6m,w @1n4,9 @a4,i @1r,1l @a4,6 @1r,1c @a4,8 @1n0,4 @3,3 5a @a4,w @1qj,9 @a4,c 2 1 4 0 3 5a @8g,w @1my,9 \
      @a4,d @1om,5 @1o,19 @a4,9 @xs,4 3 5b @271,u @c,5 @gq,7 @308,e @1r,1o @2v0,6 @1r,1c @k8,b @5a,4 5b @2am,u @c,5 @k8,7 6 @a4,9 @1o,6 5b @28z,u @c,5 \
      @28z,7 7 @28z,8 @4w,5 0 3 5b @28z,u @1n,7 @a3,5 @3c2,8 @gq,9 5c @6m,c 2 0 @19h,d @gq,e @27c,c @1ww,5 @1r,1m @ik,9 5c @8g,c @1r,h @293,o @1of,5 \
      @1q,4 d @1mq,7 l k o f 2 @2ff,5 @8p,g @1y,6 @23w,f @3mg,5 @2q1,4 5d @dn,g @1i7,a @2yf,f 1 8 8 d 2b 2c 2h 2k 2r 2y 2z 31 38 3k 3o 3t 3x @1gq,6 \
      @1w,4 @2wv,g @1ih,a @2wv,f 2 4 4 a @1vo,3 2n 2q 32 34 @1ij,3 @3p,a @1t,19 29 2d 2f @1t,7"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 80 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 80 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block013
