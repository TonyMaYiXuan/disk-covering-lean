module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block011

private def payload : CompactData.Payload := ⟨8024,
    "3k 1 1 1 2 3 1 2 1 3 3x 0 f g h i j k l m n o f 0 @1,9 2 2 2 3 2 4 @8,3 5 2 6 @6,3 7 2 8 5 3 5 5 b 2b 2i 2o 2p 2z 33 3c 3i 3m 3t 3z 0 1 @1s,5 2 2 \
      3x 3 g f n m l k j i h @1u,d 7 2 6 2 5 @8,3 4 2 3 @28,5 1 5 5 7 7 6 2a 2w 37 3n 3q 41 0 @3i,7 2 3x 7 h @1q,8 @1p,d 8 @1r,4 @3j,5 @3p,4 3 2 2 5 6 \
      8 8 7 1c 1u 2n 3h 3i 3p 42 0 2 @3g,7 @1q,19 8 @1q,6 3r @1r,3 @1q,5 0 3 3x o m n @72,7 @1r,d 0 2 1 2 2 @1l,5 @76,7 5 1 3 3 5 1e 2w 3j 3n 3w @55,a \
      q @1n,8 m @1o,d 1 @8q,4 @6u,5 @70,4 6 2 7 5 2 4 4 4 29 32 3s 3y 1 1 2 1 4 @5,3 2 3y @ab,m @35,6 3 5 @1l,8 2 8 @8h,4 d 2a 2e 2g 2l 2s 2t 2w 35 37 \
      3f @8o,4 2 2 1 1 4 0 3 2 3y 1 @ac,8 g @1w,f 5 2 4 3 @ab,9 2 0 @3j,4 8 29 2d 2f 32 34 3p 3s 3y @1r,6 @3n,4 @1r,18 @5a,5 @1n,4 @1q,5 3y b i @ad,8 \
      @1n,f 8 2 7 3 @ag,9 2 3 @5a,4 a 21 2a 2g @58,4 @57,4 3 @70,4 @1t,1n @8w,4 @1t,1e @8w,g 1 2 3 2 1 1 3 3z @as,k 3 @dx,7 @aq,4 @jn,7 8 @75,4 a 20 \
      29 2d 2n 2q @8y,7 @1t,4 2 0 @1t,1a 6 29 2x 32 3g @ea,4 @3i,1g g @ce,3 2m 2n 2q 2r 2x 2y 32 34 3g 3k @cm,6 @1y,4 @1z,3 p @ck,7 f @1z,c @fz,4 3 \
      @ce,4 @7p,a @qk,4 a 10 21 2g 2i 2t 35 @qk,3 @qj,3 @3r,6 2 3z @jp,k 3 1 @sf,a @1t,5 @jp,4 1 3 3 8 17 1p 2w 3e 3j 3n 3r @lg,5 @77,4 @1r,1a 6 2v 3a \
      3e 3j @1p,5 @1,6 40 @78,b d @ck,b @1n,5 @ol,4 @74,5 4 6 6 6 11 2j 3d 3e 3l 40 @nv,6 @1l,18 a 11 20 2d 2j 2q 34 @1p,4 @ai,4 @1p,1a b 2d 2j 2k 2q \
      2r @1p,4 3o @3f,3 @1,5 0 3 40 @mv,b @1q,c 6 @hc,6 @mr,7 3 5 5 6 2g 2i 35 3c @a1,3 @50,9 @x5,b @1l,c @x5,5 @1p,8 @10g,b @4w,a @1l,14 b 2a 2l 2m \
      2w 2x 37 3f 3g @ti,6 @4w,7 @yp,b @1q,c @x3,7 @6q,6 @ip,b @rp,4 3 @u,3 3 41 @ip,i @104,a @ip,d 3 4 5 6 2i 39 @gm,5 @1p,5 1 1 @1p,1a d p @ig,4 2p \
      2t 33 @ii,5 @ro,4 @1w,1e g 2b 2e 2g @1ax,3 2s 2t 2z @1y,5 @1b0,3 2 @vh,4 1 3 2 41 a @1w,6 f g @1b0,9 @13u,a 2 8 @2h,a 5 6 7 8 b u @17m,3 2u 36 \
      @17o,7 @160,5 @3t,3 @o4,i @193,a @o4,d 2 3 @tl,e @7j,4 0 2 3 42 @5m,m @17p,a @5m,a 5 @97,b @1cz,4 1 @1p,1a @97,h @1w,1f @97,n 2 @1z,3 @97,m \
      @1lr,8 @97,c 8 @97,f 3 @14o,5 3 42 @97,m @19p,8 @97,c @12s,f @12t,4 0 2 3 43 @5m,f @4,3 @35,4 3 3 @et,i @97,c @1ir,4 1 @1p,1a @ie,i @1w,1e @ie,o \
      @5k,3 @97,f i @97,6 3 6 @ie,i @97,h @n,3 @3t,4 @97,f m @1iy,a @97,t 1 @ux,6 3 2 44 @5m,b e 3 @1c,6 @1,7 @zu,a 0 0 5 0 7 7 8 29 2i 2p 30 3j 3m 3s \
      3v @16g,6 2 0 3 44 @1yq,b e @168,4 @1p,b @wl,9 0 0 @1ti,e @10d,5 @1m,17 7 @19r,3 @19q,6 @1p,6 2 44 5 @zv,a e @1f1,4 @1o,b @zx,9 0 @1pu,5 6 29 2n \
      32 @ft,4 @a6,5 @1n,4 9 @1ma,a e 3 @6n,d @11m,a 0 @14q,5 8 p 10 2i 2p 33 @14s,6 @1p,1n @9y,6 @6p,3 @136,b e 3 7 @1p,d @138,9 0 0 @26z,e @1o,6 44 \
      s @1ge,a e 3 @eu,7 @1n,7 @14t,9 0 0 @26x,9 @f4,4 @1sz,6 2 4 45 @21v,o @11d,a @21v,a @1wl,c @6t,4 @1t,1o @gx,6 @1t,1c b 2e 2l 2m 2s 2t 35 @1bx,6 \
      1 4 @5h,6 45 @2fs,m @1u,5 @ac,7 @gm,6 @1r2,h 3 0 @1v,5 45 @c9,b @1t,g @2ea,b @208,6 8 @208,3 @77,6 @5c,6 0 3 45 @2e6,m @cb,a @zl,8 @1kh,f @tl,4 \
      2 46 @2mv,u 0 0 @rx,8 @1nw,4 d u @1pm,5 2u 34 36 @1po,8 @1w,1e g 2d 2f 2h @1pu,4 2u 2v @1y,5 @1px,4 @1z,8 @2lh,u @20i,4 @1mv,a @cr,e @1t,1f g \
      @29c,4 @ct,3 2w 2x @29e,3 @cw,6 @23z,6 3 47 @5r,u @5p,4 @119,7 4 6 6 9 u 11 2j 2u @7j,5 @2b7,9 @1s,1j @29h,9 @1s,19 b @99,3 2u 2v @96,7 @1fr,4 \
      @68,4 47 @2y2,u @2m0,a @22m,f @2wg,5 @1u,4 47 @96,u @94,4 @2wg,7 @pj,g @5e,5 0 3 47 @2wi,u 3 4 @2wi,9 @1xx,c @1xw,5 2 3 48 @2gm,m @2b1,g @2gm,6 \
      7 29 2m @1q,a @59,4 @1q,19 8 @19v,3 @19u,3 @19t,5 @1r,1f c 29 2d 2m @2k1,3 @2k0,4 @1v,c @8u,k 3 @i0,b @38t,6 2 2 @1bq,5 2a 2j 2w 30 37 3d 3j 3v \
      @1xm,5 @1v,4 48 e @1h1,8 @1r,c @1h0,h 2 3 @371,5 @1h2,3 @1h1,4 42 0 @8t,7 2 48 @2jx,m @sr,8 @1r,5 @1fa,5 @1bx,4 4 @2jw,3 3w @1n,4 @dz,5 @1n,19 8 \
      p 17 1p 2p 33 @1r,5 @22r,5 2 3 49 @jd,q @1mh,e @24l,4 @16z,9 @3dw,6 @1q,1k 3 @4g,6 @1q,1a 5 15 @1p,3 42 @a5,4 @1o,1e 8 2c 2n 2y 38 @1c4,6 @1r8,5 \
      3 2 49 @oe,q @1ri,e @29m,4 @1ki,a @1q,6 49 @oa,q @18f,6 @xg,9 3 4 @1kk,d @1r,1p @6x,7 2 49 @3kt,q @1dr,6 @3ja,4 @dt,5 5 6 @1ko,b @10q,5 2 4a \
      @1wb,c @1p,a 0 0 @21z,8 @8l,7 @1pp,h @1p,1k @1is,6 @1p,1b 2b @1o,5 @3yf,4 @1n,5 1 2 4a @1y3,c @1p,d @2wa,b @3yd,g @1o,6 4a @a6,b @1n,e @2xz,e 6 \
      8 8 5 1c 1u 3h 3r @gz,4 @4y,7 @1wc,c @1m,d @2zn,d @sx,4 5 29 30 3j @24k,5 @3b1,6 4a @1w9,c @1m,d @pk,7 @1jw,7 @24k,c @6h,7 @1m,17 17 1p @3cj,5 \
      @1n,6 2 4a @ev,b @1m,e @zs,7 @et,7 @3uc,a @3qp,6 2 4b @1l6,w @119,9 @1a1,h @2b5,4 @1t,1b g 1 c u 11 2d 2f 2j @1mz,4 3a @3em,9 @3s,1d 8 2d 2k 2r \
      34 @3en,8 @1v,4 4 4b j @2id,8 @lz,e @2ic,f 2 6 5 0 2 2 i i j 10 1i 20 21 29 2a 2d 2i 2j 2t 30 32 3c 3l 3q 3u @fl,5 @4fn,4 4c @ix,m @4hh,c @7i,o \
      @1r,1m @7a,6 @1r,1a @3ly,d @ee,4 @5e,4 4c @mi,m @4kx,c @1mt,8 @1s7,e @1r,5 4c @ml,m @24y,e @3m5,d @3h5,6 2 0 3 4c @je,m @4j4,c @1mk,g @aa,6 1 3 \
      4d @4rr,15 @ac,l @1t,1m @ae,7 @1t,1b @ag,e 3 @2,3 2 2 2 4d @4vd,15 @ai,g @1t,6 4d @4tq,15 @ak,f @1x6,4 4d @4to,15 @am,f @1t,4 4e @he,s @6y,c 5 \
      @se,i @1r,1l @41w,7 @1r,19 @ag,g @5c,5 4e @kw,s @ae,c 5 @ae,g @1q,5 @kw,s @ac,c @1fu,a @53,6 0 3 4e @kw,s @aa,c @1mo,4 @aa,9 @1vb,4 3 4f @1q4,w \
      @5cn,c @1hj,c @1r,1o @aa,4 @1r,1f @1hn,a 3 @1q7,5 2 4f @1tm,w @5g2,o @1q,4 4f @1rv,w @5ec,c @1hr,6 @2uj,6 3 0 3 4f @kl,q @q2,e @1g7,b @1o,6 \
      @3c,3 @1o,18 @3kt,a @1r,6 2 4f @1v6,w @5fz,h @nx,6 1 3 2 4g @kf,u @1cj,9 @209,f @1p,1m @nt,6 @1p,1b @1v4,b @m0,6 4g @nq,u @1g7,8 @21u,e @1o,6 4g \
      @nn,u @1ab,8 @2c3,5 @dd,b @1m,1a @2h5,a @4t1,6 3 4g @pa,u @k9,8 5 1 2 @1v6,b @1bu,5 4g @1tk,m @qu,e @4n6,6 @d7,8 @3t1,6 4h @28b,1l @1p,1j"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block011
