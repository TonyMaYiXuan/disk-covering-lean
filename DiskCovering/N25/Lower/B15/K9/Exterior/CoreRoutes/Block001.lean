module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.CoreRoutes.Block001

private def payload : CompactData.Payload := ⟨7992,
    "3k 0 1 2 1 3 1 3 2 2 1u h k j i h g f n m l o e 0 @1,h 2 8 2 7 2 6 2 5 5 6 7 8 b u 1c 1u 2n 2u 36 3h 3i 3p 3r 42 @1s,4 4 0 @1s,1a 4 39 3h 3i \
      @1l,4 2 1 2 @3d,1p 2 2 @55,1q 2 3 @55,1j 3 0 @55,1b 7 2f @3b,4 3p @1o,5 1 @51,1q 3 2 @51,1i 3 0 2 @51,1b 6 2o @1m,3 @38,4 3 0 @f6,1c @1n,a 1 \
      @dg,1q 3 @in,4 @1s,1p @dg,1j 3 2 @dg,1m 3 2 @dg,1q 3 2 @dg,1i 2 0 2 @dg,1c 5 15 2n @4z,4 2 1 @lq,4 @4z,1m @6p,4 @6r,1o 2 1 @ud,1j 2 1 @ud,1q 2 \
      @w6,4 @1s,1q @gx,1i 2 @pd,4 @gx,1j @14i,4 @51,1q @ud,1j 2 @gy,4 @sq,1i 2 @gz,4 @50,1o @dm,4 @1s,1q @bt,1j @56,4 @3d,1m 1 @1,3 @8k,1c g 2c 2f 2h \
      2n 2o 2u 2v 2y 2z 36 38 @1x,8 @kn,1d @1x,l @8z,1c @1x,j @aw,1e @1x,h 0 @7n,7 2 1u i l m n f g h i j k @1x,l @12,4 4 2 5 5 3 4 5 9 p 10 2i 2p 33 \
      3c 3i 3m 3z @1kp,5 @n1,4 1u k @1q,15 6 2i 39 @1n,a 1 1 @1n,18 d p 10 21 2g 2i 2p 2t 33 35 @1u,b @57,3 @1u,1q 2 0 @5b,19 2g 2i 35 3c @1n,9 1 \
      @3h,1t 2 1 @1u,17 @ai,b @10u,4 @ai,1j @1n,6 3 @57,18 @1n,d @c5,1p @1u,6 @c5,1o @1u,5 @c5,1i @1n,6 @c5,1n @ua,6 @75,1a g 2b 2e 2g 2i 2o 2p 2s 2t \
      2z @1w,5 3t @e2,3 @e3,7 1u m @1w,8 @qh,m @1v,5 2 6 5 4 5 6 a 11 20 2d 2j 2q 34 3d 3e 3l 40 @2cn,4 @ch,4 4 @1r,17 5 11 2j 3d @1m,9 @5a,3 @1m,16 d \
      u @3e,5 2u 34 36 @3g,b @57,1m @263,8 @1r,16 6 2j 3a @1n,5 @1ua,9 @1n,17 2d 2j 34 @6v,4 @1ub,6 @8h,1g @1m,6 @8h,1o @1xr,9 @8h,1i @1k7,6 @3l,19 \
      @8h,9 @1lu,8 @1n,1d @1ex,7 @3a,19 g 2d 2f 2h 2j 2k 2q 2r 2u 2v @6x,5 3o @1x,8 @3k,19 b 2d @1v,4 @6y,4 3o @h7,4 @199,5 3 1u o @kn,1e @17e,6 \
      @1m,17 @kn,h @15r,6 @1u,1n @yt,4 @5a,1i @1m,5 @5a,1o @pw,4 @3g,1i @1m,6 @3g,1p @19a,7 @3g,1d @1qn,5 @3g,1b @hh,h @123,6 @z,3 1u q @1w,8 m @1x,l \
      @1v,5 2 7 @1sl,4 a 21 2a 2g 2t 2w 35 37 3n 3q 41 @yn,6 @1r,1o @10f,6 @1r,1l @10f,6 @1r,17 7 2a 2m 2x 37 3g @1o,4 @1n,4 @1o,1a 8 2a 2e 2g @3d,7 \
      @36k,4 @54,1n @336,4 @54,1j @15j,5 @1o,1a 6 2a 2m @1n,6 @1fs,7 @52,1j @2wg,5 @1r,1o @bx,1m @13v,5 @bx,1k @2pr,5 @54,1n @17c,7 @54,1f @15f,6 \
      @1o,1a g @54,3 2l 2m 2s 2t 2w 2x 35 37 3f 3g @3l,3 @2m9,6 @1x,1t @79,1e @1x,h @15y,6 2 3 1 1u s @l3,1i @vg,7 1v 0 @1q,8 n @1r,l @1p,5 2 8 @4a7,k \
      @1s,1s 3 @2vf,4 @1s,1m @ax,6 @1s,1n @2yz,5 @1s,1n @3g9,5 @1s,17 @4c6,b @1l,1a @4c6,e @51,1p @427,6 @51,1e @141,7 @1l,17 @4c6,d @1n,1k @mg,6 \
      @6n,1l @4c6,4 @1s,1p @vi,6 @bv,1h @4al,4 @3g,1q @bv,1i @1as,8 @1l,17 @4al,c @4z,1n @4al,5 @1s,1p @r7,1q @490,5 @1s,1q @r7,1i @1fy,8 @fc,1g \
      @490,5 @51,1p @r7,1j @1jb,8 @pk,1f @1j9,8 @50,1l @4mm,7 @1s,1n @bt,1j @1mn,7 @bt,1h @4fu,7 @51,1m @r5,1k 3 @1o6,4 @3d,1l @1rs,9 @1s,17 @4e1,n \
      @1x,1v @e0,1c @4e1,l @3u,1v @hu,1e @1x,k @eq,1d @1x,h"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NineExterior.CoreRoutes.Block001
