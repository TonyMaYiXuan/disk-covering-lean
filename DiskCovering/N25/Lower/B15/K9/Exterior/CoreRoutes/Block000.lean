module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block000

private def payload : CompactData.Payload := ⟨7986,
    "3k 0 1 1 2 @1,4 3 1u 0 f g h i j k l m n o e 0 @1,h 2 5 2 6 2 7 2 8 5 6 7 8 b u 1c 1u 2n 2u 36 3h 3i 3p 3r 42 0 1 2 @1t,5 @1s,1o 3 1 @1s,1p @3l,5 \
      @1s,1o @1t,4 @1s,1o 3 0 @1s,1a 4 39 3h 3i @1l,4 @1k,4 @1l,19 7 2f @3b,4 3p @1o,5 @c8,4 @51,1n 3 2 @51,1i @50,5 @1l,19 6 2o @1m,3 @38,4 3 0 \
      @dl,1c @1n,a @iu,5 @6n,1m 3 @iu,5 @1s,1n @8e,4 @bv,1j 3 2 @bv,1q 3 2 @bv,1i @4z,5 @1l,1a 5 15 2n @4z,4 @4x,5 @4z,1n 2 1 @r7,1q 2 @us,6 @1s,1o \
      @dr,1p 2 @pn,6 @ab,1f @m7,6 @fc,1h @zr,4 @51,1q @r7,1j @gv,5 @pk,1i 2 2 @r7,1l 2 @h1,6 @6n,1m @f9,6 @1s,1o @dg,1j @8g,6 @dg,1i @6u,6 @51,1n \
      @ss,1k 3 1 @3d,1p @14r,4 @1s,1b @uk,7 @3d,6 @3e,1n 1 @dk,1q @16i,4 @1s,1p 2 @8q,1p 1 @73,6 @1s,19 g 2c 2f 2h 2n 2o 2u 2v 2y 2z 36 38 @1x,9 \
      @o8,1c @1x,k @11y,1d @1x,l @b3,1c @1x,k @ge,1d @1x,j @u9,1e @1x,l @5r,1v @ra,1e @1x,h 0 3 @1x,4 1 1 4 1u 1 f n m l k j i h g @1x,l 3 @23z,5 0 5 \
      1 2 3 b p 17 1p 2p 2w 33 3e 3j 3n 3r 3w @1lz,a 3 g @1t,8 @1s,l 4 @1u,6 5 2 3 4 7 29 2m 2x 32 3g 3s 3y @1o,7 3 2 @1o,1l @4,3 @1o,1k 1 1 @50,19 a \
      20 29 2d 2n 2q 32 34 3p @1r,9 @53,19 @1r,h 2 1 @3i,1p @p,3 @1r,1o 3 0 @3i,18 6 29 @8n,b 3 1 @3e,1o @dr,4 @1r,17 8 29 2d 2f @1p,c @ac,19 @1p,f 1 \
      @aa,1p @ab,4 @1r,1o 2 @aa,1l @3f,4 @3e,1j @m,4 @z9,4 1u 5 @55,1i @3j,6 2 1u 5 h @1s,8 @v4,n @1t,5 5 3 4 5 d p 10 21 2g 2i 2p 2t 33 35 3c 3i 3m \
      3z @2r3,5 @dv,5 7 @1u,15 6 2i 39 @1n,b @dt,3 @1n,1j @6v,4 @1n,16 @54,k @du,4 @1u,1q @dx,4 @5b,17 2g 2i 35 3c @1n,9 @dx,3 @3h,1l @2ab,4 @af,1j \
      @1n,6 @af,1h @1n,5 @af,1p @1u,6 @af,1o @1u,5 @af,1j @ag,6 2 1u 9 i @1o,8 @1n,l 6 @1p,6 5 4 5 6 d u 11 20 2d 2j 2q 2u 34 36 3d 3e 3l 40 @3ma,5 \
      @10i,4 @1u,1s @3o,1p 3 @1jm,5 @3o,18 6 2j 3a @1n,b @3h,19 @1n,8 @1e7,5 @6y,1p @1u,6 @am,1q @tu,6 1u b @1u,15 5 11 2j 3d @1m,9 @oh,3 @1m,16 @ae,h \
      @je,6 @1u,1n 4 @c8,5 @1u,18 @al,a @6x,1k @c3,4 @1m,1k @2oq,5 3 1u e @22f,5 @22o,4 @1m,l @3df,5 2 3 @20m,4 4 3a 3e 3j 3w @1l,4 @2bw,4 @1l,18 \
      @227,d @1s,6 @ww,3 @1s,1o @iy,4 @1s,1o @1tr,4 @1s,16 5 1e 2w 3j 3n @1m,6 @10f,5 @3e,1m @1jh,6 @1s,1j @2ej,5 @o2,4 d @2ck,4 @dq,5 @1s,l 7 @dr,6 5 \
      5 6 7 a 21 2a 2g 2t 2w 35 37 3n 3q 41 @4mn,5 @1r,1p @yj,6 @1r,1k 3 @2gy,6 @1r,17 8 2a 2e 2g @1p,8 @v1,6 @3g,1l @2g9,5 @1r,18 7 2a 2m 2x 37 3g \
      @1o,3 @2g7,5 @3f,1m @2eg,5 @1r,1o @15f,6 @56,1h @13m,7 @3f,1i @35h,5 @1r,1b g @c1,3 2l 2m 2s 2t 2w 2x 35 37 3f 3g @fp,7 @13u,5 1u f @hg,1k \
      @3u3,6 g @mp,8 @yn,m @2v,6 4 @2sj,e @1o,5 @vc,3 @1o,1k 3 @q2,3 @1o,1l @8o,3 @1o,1k 4 1 @1o,1l @13s,5 @1o,16 @2ej,d @108,6 @3f,18 @1r,h @13q,4 \
      @1r,1o @8l,19 @1r,h @15g,4 @1r,16 @2ox,9 @1n,5 @ab,19 @3e,g @2ax,5 @1r,16 @2xi,b @1p,5 @ac,19 @1p,f @18u,4 @55,1n @2ay,4 @1r,1n @1o9,4 @aa,1i \
      @1t5,5 @1n,18 2n 32 @2z3,5 @1ml,7 1u i @51,1i @wf,7 1u h @3s6,5 @wf,4 @1r,l 8 @wg,6 @629,m @1s,1m"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block000
