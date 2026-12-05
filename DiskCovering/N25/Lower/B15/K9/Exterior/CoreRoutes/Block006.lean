module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block006

private def payload : CompactData.Payload := ⟨8193,
    "3k 0 1 3 0 4 2 1 2 2 26 k l m n f g h i j k o f 3 6 0 @1,j 2 3 2 4 0 0 5 4 6 6 6 2j 3a 3d 3e 3l 40 0 1 @1m,4 1 2 4 26 j l k j i h g f n m @1p,p 8 \
      2 7 0 0 5 6 8 8 b u 1c 1u 2n 2u 36 3h 3i 3p 3r 42 0 1 2 2 2 1 @1u,1p @1r,4 @3o,1q @5h,5 @1u,1q @1t,4 @1u,1p 3 @1s,4 @1u,1s @5i,1r 3 @1t,4 @1u,1q \
      @1t,4 @1u,1o @1r,5 @7c,1d g 2c 2f 2h 2n 2o 2u 2v 2y 2z 36 38 @1z,8 @cz,1f @1z,h 0 1 2 @m6,6 26 o @m4,8 l o f 3 7 @1z,l 4 2 5 0 0 5 5 7 7 7 2a 2m \
      2x 37 3g 3q 41 @m6,5 1 3 2 3 27 0 @1o,7 m n o f @1o,l 5 2 6 2 7 2 8 @m6,j 1 3 0 @1u,1c 4 39 3h 3i @nt,5 1 @3h,1s 2 2 @3h,1j @ak,4 @3h,1q @59,4 \
      @3h,1l @6y,1s @sx,4 @3h,1k @le,4 @3h,1p @sq,4 @1u,1p @n8,5 @1u,1d @n8,l @3t,1e @n8,j 3 2 3 @10h,4 27 3 @p2,4 @pb,5 @1z,n 4 2 3 @11l,4 5 2 4 4 7 \
      29 2m 2x 32 3g 3s 3y @1q,6 3 1 @1q,1n @sr,4 @1q,19 a 20 29 2d 2n 2q 32 34 3p @1t,8 2 @3j,1b @1t,c @ax,5 0 @3m,3 7 @w5,5 @1u,4 @91,p @1v,5 5 3 5 \
      5 6 2i 39 3c 3i 3m 3z @sf,5 @73,4 27 9 @xv,6 l k j @1p,n 6 @1r,6 @1i4,4 5 11 2j 3d @1i3,6 @58,5 @1o,19 d u 11 20 2d 2j 2q 2u 34 36 @1jz,6 @oz,5 \
      @1w,1b @1lo,8 @fx,6 @59,1i @1o,6 @59,1r 2 @1hy,5 4 28 @jj,m @t,3 3 @14k,6 @1,3 a @jj,5 5 7 7 a 21 2a 2g 2t 2w 35 37 3n @14v,5 @1,4 0 @1t,1a b w \
      2a 2g 2w 2x 35 37 3g @1u,4 @ug,4 @3n,1p @1t,5 @3n,1o @1e1,5 @3n,1d g 2a 2e 2g 2l 2m 2s 2t @1y,4 3f @5m,5 1 4 @17,4 2 2 28 @lk,m 2 7 @ax,6 @d,5 6 \
      @lk,5 3 5 5 g 0 7 p 10 2e 2g 2i 2o 2p 33 35 @k1,7 4 @40,5 @1z,1a d p 10 21 2g 2i 2p 2t 33 35 @lx,7 @3w,6 28 @nm,m @1jj,4 @1y,4 @d,5 8 @nm,5 4 6 \
      6 b 20 2d 2f @ez,6 @ey,5 @3r,6 @1u,19 8 u 11 2j 2u @1r,5 2 @7h,7 @3l,1m 2 @7c,7 @1u,19 c @kf,a @1v,4 @d2,5 0 3 28 @1p6,c @1v,b @fv,6 3 @d,5 7 \
      @141,4 @uw,5 2g 2i 35 3c @8z,3 @gl,5 3 @gn,3 @as,7 g f @et,e @y4,7 @d,5 1 @3y,4 5 0 2 2 8 21 2a 2i 2t 30 3c 3q 3u @1r,5 1 @gk,4 @1r,18 m i j 10 \
      1c 1i 20 21 29 2a 2d 2i 2j 2n 2t 2u 30 32 3c 3h 3l @25,3 @io,7 2 28 q @5k,8 m @25,d @5j,5 @er,7 8 @19k,4 @7g,4 a @7f,5 34 @rs,a 0 @1t,1b g 1 \
      @9b,3 @b6,3 2u 2v 34 36 @xb,5 @1d9,4 @b9,5 29 @1da,o @1x,8 3 6 @1da,7 @d2,4 2h 2j 2k 2u 2v @vk,4 3o @b7,4 @b6,5 2 29 1 @kc,8 g @1u,f @kb,7 3 \
      @7z,5 2 0 @163,c @1p,5 @3j,4 @1p,18 8 p 10 2i 2p 33 @cy,7 @3h,5 29 5 @1bc,n @gg,8 3 @1bc,8 @17u,c @aq,6 29 @1b7,o @i6,4 @1o,5 @1b7,8 @x2,j \
      @1t,1o @2b2,7 @1t,1b b 2e @wz,4 35 @ww,7 @165,7 29 b @181,n @2cm,6 @ce,5 @181,6 6 8 8 a @1th,7 @1yr,8 @1t,1q @7a,7 @1t,19 @2pt,h @1u,1p @165,9 \
      @1u,19 d @1wy,4 @1wx,3 @1ww,3 @1w,5 @5k,1g @1yu,j @162,7 29 m @ww,l @pk,6 @i9,7 4 @ww,5 @1ve,g @145,7 29 @rb,m @1bv,6 @1t,5 5 @22o,6 @lt,4 9 \
      @17u,4 2t @ys,6 @3m,7 @1s,1k @5b,6 2 3 2a @sw,b e @1s,c @sy,6 @264,9 4 5 @wm,f @1s,5 @1r,1l @27n,5 @1r,19 @1vc,9 @1ii,6 @1n,19 2d 2j 34 @1vb,7 \
      @51,1o 2 @3f,6 @51,1f @35j,6 @1n,1a b 2d 2j 2k 2q 2r @3e,4 @130,3 1 @yd,4 2 0 3 2a @1nd,b @1s,g @j4,7 @zi,6 5 @zi,9 @1m,5 1 2 @1m,17 9 @1l7,6 \
      @bs,5 @1r,6 2 2a 5 @xm,a @1q,g @1qt,7 @xk,6 6 7 6 2a 2w @21r,6 1 @2a,5 2 2a @25g,b @1n,g @1l5,7 @o7,6 7 8 5 1c 1u 3h @36e,7 @1m,1b 8 @ti,3 \
      @2of,8 0 @1p,1c 6 2o @2xn,3 @32s,7 @3c,1m @dc,5 @bm,3 @1pt,b @1p,g @1ij,7 @sv,6 3 4 6 29 @2py,7 @1n,5 @bn,3 @1n,18 2n 32 @ue,6 @o,5 1 @1n,17 4 \
      29 32 @1l,4 @1m,7 2a @u7,b @1l,g @1j,9 @u5,4 4 @1hq,c @lk,6 @1p,18 5 10 2i @vq,5 @qk,6 1 2a s @1m,15 9 @3b,6 @1mt,3 @3st,9 2b @1qc,c 2 0 @12g,5 \
      @1,f @nc,7 0 7 7 g 29 2a 2g 2i 2j 2p 2q 2w 2x 30 37 3d 3j 3m 3s 3v @3st,9 @1z,1q 0 1 4 @7c,6 2b @2ct,c @1z,n @nw,6 1 3 3 4 3a 3e 3j 3w @1n,4 \
      @ap,5 @1n,19 b p 17 1p 2p 2w 33 3e 3j 3n 3r @1u,6 @7g,4 @1u,1n @1a9,7 2b e @76,5 @7f,4 o f 2 4 @216,7 @1u,e @g3,5 @1c2,i @1qu,6 2b @41w,c 2 5 \
      @2c8,7 @1t,e @mv,5 @4gp,n @1u,1p @3rh,5 @1u,1q @2cs,5 @1u,1m @1y6,9 @1u,19 @498,k 1 3 1 2 2 3 2c @3nz,q @2ar,6 @17p,9 @34g,g @3m1,5 @1t,1b 8 \
      @2yz,3 @25i,8 @3k,1r @1b4,4 @3k,1m @3yu,5 @1r,1d @34a,j 3 2 @4et,5 2c @3pu,q @2ek,6 @1de,9 @2t5,b @1p,6 1 2 @1p,19 @340,h @1y,6 2c @3j0,q @21v,6 \
      @18o,9 @co,j @1t,1d @co,e @3k,1r @av,4 @8y,3 @323,m @1t,5 @259,5 @192,9 @8y,d @1p,4 @8y,3 @1p,18 @8y,h @1,3 0 2 4 2d @3is,z @1of,4 8 @17r,4 \
      @40k,a @wn,6 @1p,19 @19g,a @3rq,9 @1s,19 4 @1ct,5 @10n,5 @54,1k @2ox,8 @54,1k @3t7,8 @54,1e @2mv,9 @1n,19 b 2b @3qw,3 2z @3g,4 3t @3qw,4 @2ad,6 \
      2d @3qw,z @12q,5 @209,4 5 2a @hb,6 @2mi,7 @1o,19 @21x,9 @1hg,7 @1p,19 @5a9,b @54,6 2d @3oo,z @1fr,5 @1yr,4 4 2n 3h 3p @14e,4 @53,6 @1n,19 @25c,4 \
      @535,5 @3b,1l @2ra,8 @1n,19 7 @23p,6 @1d8,a 2d @1be,c @1q,b @3gb,7 @8s,a 5 1 2 3 a @1md,9 3w @3gn,9 2d @3va,z @148,5 @1t,4 5 1e 2w @1o,7 @3i,5 \
      2d @3ti,z @5l,5 @23x,4 5 2q @1nv,d 2d @3r8,z @1x0,5 @25l,9"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block006
