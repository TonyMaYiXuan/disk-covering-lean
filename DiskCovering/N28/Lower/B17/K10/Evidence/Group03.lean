module

public import DiskCovering.N28.Lower.B17.K10.Evidence
public import DiskCovering.N28.Lower.B17.Port10.Group04
public import DiskCovering.N28.Lower.B17.Port10.Group05
meta import DiskCovering.N28.Lower.B17.K10.Evidence
meta import DiskCovering.N28.Lower.B17.Port10.Group04
meta import DiskCovering.N28.Lower.B17.Port10.Group05

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block024
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨605, "3d 0 0 6 d bl f9 ix ml tn 1 0 1 iu 2 0 5 42 @c,4 3 0 1 bg 4 0 1 f5 5 0 1 mj 6 0 3 ix ml tn 7 0 3 7r iu tx 8 0 2 iu tn 9 0 3 bl iu tx a 0 1 q8 b 0 4 42 iu tx uj c 0 4 ix ml q9 tx d 0 1 42 e 0 1 7r f 0 1 bg g 0 1 f5 h 0 1 iu i 0 1 mj k @2q,8 l 0 1 42 m 0 1 7r n 0 1 bg o 0 1 mj p 0 1 q8 q @3j,8 r 0 2 f5 tn s 0 4 d f5 q9 tx u 0 1 7r v 0 1 bg x 0 1 mj y 0 1 q8 z 0 1 tn 10 0 2 f5 q9 11 0 1 42 12 0 1 7r 13 0 1 bg 14 0 1 f5 16 0 1 q8 17 0 3 bl f9 mj 18 @6,4 tn 19 0 1 42 1a 0 1 7r 1b 0 1 bg 1c 0 1 iu 1d 0 1 mj 1e 0 1 q8 1f @6d,8 1g @2u,4 1h @2u,6 1i 0 1 42 1j 0 1 7r 1k 0 1 bg 1l 0 1 iu 1m 0 1 mj 1n 0 2 f5 q8 1o 0 1 tn 1p @33,4 1q 0 4 bl f9 ix q8 1r 0 1 7r 1s 0 1 bg 1t 0 1 iu 1u 0 1 q8 1v 0 3 f5 q9 tx 1w @8p,8 1x 0 3 42 f9 tn 1y 0 1 mj 1z @5g,4 20 0 1 7r 21 0 1 iu 22 5oa 5 f9 @7r,4 23 @61,4 24 0 5 @9x,5 25 @18,5 26 0 1 mj 27 0 5 42 f5 q9 tx uj 28 5oa 7 l 49 7x @a,4 29 0 4 bg ml q9 tx 2a @78,6 2b 0 1 q8 2c 0 2 bg tn 2d 0 1 d 2e 0 1 42 2f 0 1 7r 2g 0 1 bg 2h 0 1 f5 2i 0 1 iu 2k 0 1 q8 2l 0 1 42 2m 0 1 7r 2n 0 1 bg 2o 0 1 f5 2p 0 1 iu 2r 0 4 @cx,4 2s 0 1 42 2t 0 1 7r 2u 0 1 bg 2v 0 1 f5 2w 0 1 iu 2x 0 1 mj 2y 0 1 q8 2z @dw,8 30 0 1 7r 31 0 1 bg 32 0 4 @eb,4 33 @as,4 34 @a1,4 35 0 1 q8 36 0 1 42 37 0 1 7r 38 0 1 bg 39 0 1 f5 3a 0 1 iu 3b 0 1 mj 3d @fm,8 3e 0 1 42 3f 0 1 7r 3g 0 1 mj 3h 0 1 q8 3i 0 5 d @5e,4 3j @gj,8"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block024.certified)
private theorem ok : specs.all (audit Port10.Block024.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block024.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block024

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block025
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨559, "37 0 0 1 iu 1 0 3 bg ml tn 3 0 1 7r 5 0 1 iu 6 0 1 mj 7 0 1 q8 8 @m,4 q9 9 0 2 ml tn b 0 1 7r d 0 1 iu e 0 1 mj f 0 1 q8 g @r,5 h @r,4 j 0 1 7r l 0 1 mj m 0 1 q8 n 0 1 iu o 0 1 tn p @1m,5 q 0 1 42 r 0 1 7r s 0 1 mj t 0 1 q8 u 0 3 d q9 tx v 0 6 d bl f9 ix ml tn w 0 1 iu x @3d,5 y 0 2 f5 tn z 0 1 42 10 0 1 7r 11 0 1 f5 12 0 1 iu 13 0 1 mj 14 0 1 q8 15 0 5 d bg ml q9 tx 16 @3s,4 17 0 1 d 18 0 1 42 19 0 1 7r 1a 0 1 f5 1b 0 1 iu 1c 0 1 mj 1d 0 1 q8 1f 0 4 49 bg ml tn 1g 0 1 42 1h 0 1 7r 1i 0 1 f5 1j 0 1 iu 1k 0 1 q8 1l @1w,7 1m 0 1 mj 1n 0 1 tn 1o 0 1 7r 1p 0 1 f5 1q 0 1 mj 1r 0 4 @2n,4 1s 0 4 @45,4 1t 0 4 42 bg ml tn 1u 0 1 iu 1v 0 4 d bg ml tn 1w @2f,6 1x 0 1 q8 1y 0 1 42 1z 0 1 7r 20 0 1 f5 21 0 1 mj 22 0 1 iu 23 0 2 bg q8 24 0 3 d bl q8 25 0 1 tn 26 @8k,5 27 0 1 7r 28 0 1 f5 29 0 1 iu 2a 0 1 mj 2b 0 1 q8 2c @2w,6 2d @2w,6 2e @aa,5 2f 0 1 f5 2g 0 3 bl f9 tn 2h 5oa 5 f9 ix ml q9 tx 2i 0 5 7r @8,4 2j 0 6 42 @6u,4 uj 2k 5oa 7 l 49 @a,5 2l 0 2 iu tn 2m 0 3 42 f9 tn 2n 0 1 mj 2o 0 2 iu tx 2p @7x,7 2q 0 1 q8 2r 0 2 7r tn 2s 0 2 bg tn 2t 0 1 42 2u 0 1 7r 2v 0 1 f5 2w 0 1 iu 2x 0 1 tn 2y @ct,5 2z 0 1 d 30 0 1 42 31 0 1 7r 32 0 1 q8 33 0 4 49 7x f5 tn 34 0 1 mj 35 0 3 49 bg tn 36 0 1 d 37 0 1 42 38 0 1 7r 39 0 1 bg 3a 0 1 f5 3c 0 1 mj 3h 0 1 7r 3i 0 1 f5"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block025.certified)
private theorem ok : specs.all (audit Port10.Block025.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block025.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block025

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block026
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨586, "3b 0 0 1 q8 1 0 1 mj 2 0 1 tn 3 0 3 bg ml q9 4 0 1 42 5 0 1 7r 6 0 1 f5 7 0 1 q8 8 0 2 bg tn 9 0 6 d bl f9 ix ml tn a 0 1 iu b 0 1 mj c @18,5 d 0 1 42 e 0 1 7r f 0 1 f5 g 0 1 iu h 0 1 mj i 0 2 bg q8 j @23,5 k 0 2 ml tn l 0 4 bl f9 ix q8 m 0 1 42 n 0 1 7r o 0 1 f5 p 0 1 iu q 0 1 q8 r 0 5 d bg ml q9 tx s @2r,4 t @2r,8 u 0 1 mj v 0 1 7r w 0 1 iu x 0 3 f5 q9 tx y 5oa 5 f9 ix ml q9 tx z 0 2 f5 tn 10 0 6 42 @1h,4 uj 11 5oa 7 l 49 @a,5 12 0 5 @4d,5 13 0 3 42 f9 tn 14 0 1 mj 15 @2i,7 16 0 1 q8 17 @5d,4 18 0 1 d 19 0 1 42 1a 0 1 7r 1b 0 1 bg 1c 0 1 f5 1d 0 1 iu 1e 0 1 42 1f 0 1 7r 1g 0 1 bg 1h 0 1 f5 1i 0 1 iu 1k 0 4 @6l,4 1l 0 1 42 1m 0 1 7r 1n 0 1 f5 1o 0 1 iu 1p @7d,4 1q 0 1 mj 1r @88,5 1s 0 1 q8 1t 0 3 bl f9 tn 1u 0 1 42 1v 0 1 7r 1w 0 1 bg 1x 0 1 f5 1y 0 1 iu 1z @q,4 mj 20 @w,5 21 0 1 d 22 0 1 42 23 0 1 7r 24 0 1 bg 25 0 1 f5 27 0 1 mj 2a 0 1 iu 2b 0 1 mj 2c 0 1 q8 2d @9t,8 2e 0 6 d 7r @6l,4 2f 0 4 d f5 q9 tx 2g 0 5 42 @ah,4 2h @70,4 2i 0 6 l 7r f5 q9 tx uj 2j 0 3 42 f5 q9 2k 0 4 7r ix ml tn 2m 0 1 iu 2n 0 1 mj 2o 0 1 q8 2p 0 1 tn 2q 0 2 f5 q9 2r @s,5 q9 2s 0 1 d 2t 0 1 42 2u 0 1 7r 2v 0 1 f5 2w 0 1 iu 2x 0 1 mj 31 0 1 iu 32 0 1 mj 33 0 1 tn 34 @1c,4 35 @1c,6 36 0 1 d 37 0 1 42 38 0 1 iu 39 0 1 mj 3a 0 1 q8 3c 0 1 tn 3d @3e,8 3e 0 1 d 3f 0 1 42 3g 0 1 7r 3h 0 1 f5 3i 0 1 iu 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block026.certified)
private theorem ok : specs.all (audit Port10.Block026.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block026.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block026

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block027
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨645, "3d 2 0 1 42 3 0 1 iu 4 0 1 mj 5 0 1 q8 6 0 3 ix ml tn 7 0 4 d f5 q9 tx 8 0 2 f5 tn 9 0 6 l 7r f5 q9 tx uj a 0 4 7r ix ml q9 b 0 1 42 c 0 1 iu d 0 1 mj e 0 6 d bl f9 ix ml tn f @1d,6 g @1d,4 h @1d,8 i 0 2 ml q9 j @1i,5 tn k 0 1 d l 0 1 42 m 0 1 7r n 0 1 bg o 0 1 f5 p 0 1 iu q 0 1 mj t 0 1 mj u 0 1 q8 v 5oa 5 f9 ix ml q9 tx w @3b,4 x 0 5 @32,4 tx y @1s,6 z 0 3 bg ml tn 10 0 4 bg ml q9 tx 11 0 4 @39,4 12 0 1 iu 13 0 2 f5 q9 14 0 1 42 15 0 1 iu 16 0 1 mj 17 0 1 q8 18 0 4 d ml q9 tx 19 0 1 tn 1a @w,4 1b 0 1 d 1c 0 1 42 1d 0 1 7r 1e 0 1 bg 1f 0 1 f5 1g 0 1 iu 1h 0 1 mj 1j 0 1 42 1k 0 1 iu 1l 0 1 mj 1m 0 1 q8 1n @1o,6 1o 0 1 tn 1p @2k,4 1q 0 1 42 1r 0 1 7r 1s 0 1 mj 1t 0 1 q8 1u 0 3 d q9 tx 1v @6x,8 1w 0 6 l 49 bg iu tx uj 1x @4h,5 1y @8i,4 1z 0 2 iu tn 20 0 3 d iu tx 21 0 1 d 22 0 1 42 23 0 1 7r 24 0 1 bg 25 0 1 f5 27 0 1 q8 28 0 1 tn 29 0 1 42 2a 0 1 7r 2b 0 1 mj 2c 0 1 q8 2d @2i,5 2e @9f,8 2f @2i,8 2g @6z,5 2h @b0,4 2i @2i,4 2j @2i,5 2k 0 1 mj 2l 0 1 q8 2m 0 4 42 iu tx uj 2n @8s,7 2o @c3,4 2p @cl,5 2q @8y,7 2r 0 5 l 49 iu tx uj 2s @47,4 2t @94,5 2u @94,6 2v @4k,5 2w @8z,4 2x 0 2 7r iu 2y 0 1 d 2z 0 1 42 30 0 1 7r 31 0 1 bg 32 0 1 iu 33 0 1 mj 35 0 3 49 7x f5 36 0 5 l @eg,4 37 0 3 qx rh tn 38 1lt 4 49 7x f5 tn 39 0 5 @e9,5 3a 0 3 nt pz tn 3b 0 3 d f5 tn 3c @74,4 3d 0 3 42 f9 tn 3e 0 1 mj 3f 0 5 42 @g0,4 3g 0 3 42 f5 tn 3h 0 2 iu tx 3i @co,6 3j @h3,6"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block027.certified)
private theorem ok : specs.all (audit Port10.Block027.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block027.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block027

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block028
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨748, "3j 0 0 1 q8 1 0 2 7r tn 2 0 2 bg tn 3 0 4 ix ml q9 tx 4 0 1 iu 5 0 5 l f5 q9 tx uj 6 0 4 42 f9 ix q8 7 0 2 f9 tn 8 0 2 f5 tn 9 0 2 bg q8 a 0 1 mj b 0 5 42 @y,4 c 0 4 bl f9 ix q8 d 0 4 bg ml q9 tx e 0 4 d f5 q9 tx f 0 2 f5 q8 g @2h,4 h @2h,4 i 0 3 7r ix q8 j @2n,6 k 0 1 42 l 0 1 bg m 0 1 iu n 0 1 q8 o @3k,4 p 0 6 l 49 7x f5 mj uj q 0 2 d mj r @2y,4 s 0 2 f5 q9 t 0 4 7r ix ml q9 u 0 3 bl f9 tn v 0 2 7r mj w 0 1 iu x 0 1 q8 y @j,5 z @4o,7 10 5oa 5 f9 @58,4 11 0 5 l 49 7x mj uj 12 @4s,4 13 0 5 @1p,4 tx 14 @1k,4 15 0 3 42 mj uj 16 0 3 42 f9 tn 17 0 2 bg mj 18 @5d,7 19 @56,6 1a @56,6 1b @7i,4 1c @7i,4 1d @3u,4 1e @7c,7 1f 0 4 42 iu tx uj 1g @77,4 1h 0 2 bl q8 1i @7c,4 1j @32,4 iu tx uj 1k 0 5 bl f9 ix ml tn 1l 0 3 7r iu tx 1m 0 2 iu tn 1n @2x,5 1o 0 1 mj 1p @89,7 1q 0 2 42 q8 1r @87,6 1s @87,6 1t @87,4 1u 0 3 d iu tx 1v @au,4 1w @au,4 1x 0 2 7r q8 1y @az,6 1z 0 1 mj 20 @af,4 21 0 3 d bl q8 22 @al,4 23 @7n,5 tn 24 @27,4 25 0 3 bg ml tn 26 @ak,6 27 5oa 7 l 49 7x @b1,4 28 0 3 f5 q9 tx 29 @at,4 2a 0 4 @4a,4 2b 0 1 iu 2c @2h,4 2d @dg,6 2e @cs,4 2f @53,7 2g @4x,4 2h @7u,5 2i 0 1 mj 2j 0 2 iu tx 2k @cw,6 2l @22,5 2m 0 1 q8 2n @fb,4 2o @fb,4 2p @fb,6 2q @b8,5 2r @fd,7 2s @9l,5 2t @6c,4 2u @80,4 2v @79,4 2w @f8,7 2x @gu,4 2y @f6,6 2z @f6,6 30 0 6 d @bh,5 31 5oa 7 l @bq,5 uj 32 @fp,4 33 0 1 mj 34 @h0,4 35 @if,4 36 5oa 7 d @9m,4 q9 tx 37 5oa 7 42 @de,5 uj 38 @hz,4 39 @4k,4 3a @8a,4 3b 0 1 42 3c 0 1 bg 3d 0 1 f5 3e 0 1 iu 3g @jz,4 3h @fk,4 mj 3i @fx,6 3j @fx,5"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block028.certified)
private theorem ok : specs.all (audit Port10.Block028.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block028.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block028

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block029
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨582, "3a 0 0 2 7r mj 1 0 1 42 2 0 1 7r 3 0 1 bg 4 0 1 f5 6 0 1 q8 7 0 3 bl iu tn 8 0 6 d bl f9 ix ml tn 9 0 4 d bl iu tx a 0 1 42 b 0 1 7r c 0 1 bg d 0 1 f5 f 0 2 bl q8 g 0 2 bl iu h 0 2 bl tn i 0 1 42 j 0 1 7r k 0 1 bg l 0 1 f5 m 0 1 mj n 0 1 q8 o @25,5 p @25,8 q @25,6 r 0 1 42 s 0 1 7r t 0 1 bg u 0 1 f5 v 0 1 iu w 0 1 mj y @39,8 z 0 1 42 10 0 1 7r 11 0 1 bg 12 0 1 mj 13 0 1 q8 14 @42,8 15 0 2 f5 tn 16 0 4 d f5 q9 tx 17 0 1 42 18 0 1 7r 19 0 1 bg 1b 0 1 mj 1c 0 1 q8 1d 0 1 tn 1e @v,6 1f 0 1 d 1g 0 1 42 1h 0 1 7r 1i 0 1 bg 1j 0 1 f5 1l 0 1 mj 1o 0 1 42 1p 0 1 7r 1q 0 1 bg 1s 0 1 q8 1t 0 1 mj 1u 0 1 tn 1v @2e,6 1w 0 1 42 1x 0 1 7r 1y 0 1 bg 1z 0 1 mj 20 0 1 q8 21 0 2 d tx 22 @7q,8 23 0 3 d f5 tn 24 @74,4 25 0 4 49 7x f5 tn 26 0 1 42 27 0 1 7r 28 0 1 bg 29 0 1 iu 2a 0 1 mj 2b 0 2 f5 q8 2c 0 1 tn 2d @4u,6 2e 0 4 bl f9 ix q8 2f 0 1 42 2g 0 1 7r 2h 0 1 bg 2i 0 1 iu 2j 0 1 q8 2k @29,5 2l 0 1 mj 2m 0 7 49 7x bh c7 f5 ml tn 2n @6c,6 2o 0 3 bl f9 tn 2p 1lt @2v,5 2q @u,4 bl f5 fh fv tn 2r 0 1 bg 2s @r,5 2t 0 5 l f5 q9 tx uj 2u @7t,4 2v 0 3 42 f9 tn 2w 0 1 mj 2x 0 5 42 @n,4 2y @8b,6 2z 0 1 q8 30 0 2 7r tn 31 0 4 ix ml q9 tx 32 0 1 d 33 0 1 42 34 0 1 7r 35 0 1 bg 36 0 1 iu 37 0 1 q8 38 @5s,6 3a 0 1 7r 3b 0 1 bg 3c 0 1 iu 3e 0 1 tn 3f 0 1 q8 3g 0 2 f5 q9 3h 0 1 42 3i 0 1 7r 3j 0 1 bg"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block029.certified)
private theorem ok : specs.all (audit Port10.Block029.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block029.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block029

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block030
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨679, "3f 0 0 1 iu 1 0 1 mj 2 0 1 q8 3 0 6 d bl f9 ix ml tn 4 0 2 f5 tn 5 0 2 f5 q9 7 0 1 7r 8 0 1 bg 9 0 1 iu a 0 1 mj b 0 1 tn c @p,4 d 0 1 42 e 0 1 7r f 0 1 mj g 0 1 q8 h 0 5 l 49 iu tx uj i 0 5 @1v,5 j 0 2 iu tn k 0 3 bg ml tn l 0 4 bg ml q9 tx m 0 3 d iu tx n 5oa 7 @2s,5 q9 tx p 0 1 7r q 0 1 mj r 0 1 q8 s 0 1 iu t 0 1 tn u @1d,4 q9 v 0 1 d w 0 1 42 x 0 1 7r y 0 1 mj z 0 1 q8 11 0 6 l 49 bg iu tx uj 12 0 2 49 tn 13 0 1 42 14 0 1 7r 15 0 1 mj 16 0 1 q8 17 @56,8 18 @13,8 19 @3f,5 1a @28,5 1b @3w,4 1c @3j,5 1d 0 1 d 1e 0 1 42 1f 0 1 7r 1g 0 1 bg 1h 0 1 f5 1i 0 1 mj 1j 0 1 q8 1l 0 5 49 7x bl iu tn 1m 0 1 q8 1n @76,4 1o @5o,7 1p 0 3 42 f9 tn 1q 0 1 mj 1r @5n,6 1s 0 3 f5 q9 tx 1t 0 1 iu 1u 0 2 7r tn 1v 0 2 bg tn 1w 0 4 @5y,4 1x 0 1 42 1y 0 1 7r 1z @z,5 20 0 3 bl f9 tn 21 @9b,4 22 0 3 d bl q8 23 0 2 bg q8 24 @7w,4 25 0 1 mj 26 0 2 iu tx 27 @7z,6 28 0 2 f5 q8 29 @7y,9 2a @2c,4 2b @9h,4 7x bl q8 2c 0 1 42 2d 0 1 7r 2e 0 1 bg 2f 0 1 q8 2g 0 2 d tx 2h @by,8 2i @7v,4 7x f5 mj uj 2j 0 2 d mj 2k @cc,4 2l 0 4 bl f9 mj tn 2m 0 2 bl iu 2n 0 1 q8 2o 5oa 5 @ac,5 2p @29,5 mj uj 2q @dd,4 2r 0 5 7r @ax,4 2s @19,6 2t @ca,7 2u 0 2 7r mj 2v 0 3 42 mj uj 2w @6x,5 2x 0 2 bg mj 2y @cl,6 2z @6y,5 30 0 1 iu 31 @6y,4 32 @6y,4 33 @3b,4 34 0 3 f6 fv iu 35 0 3 qx rh tn 36 0 4 42 iu tx uj 37 0 4 d bl iu tn 38 @gd,4 3a @72,5 3b @72,4 3c @fe,7 3d @fe,7 3e 0 3 7r iu tx 3f @9w,5 3g 0 1 mj 3h 0 2 42 q8 3i @fo,6 3j 1lt @b7,6"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block030.certified)
private theorem ok : specs.all (audit Port10.Block030.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block030.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block030

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block031
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨752, "3j 0 0 3 f5 q9 tx 1 0 2 f5 q8 2 0 3 d iu tx 3 0 2 7r tn 4 0 2 bg tn 5 0 2 7r q8 6 0 5 l 49 7x bl q8 7 0 4 ix ml q9 tx 8 0 4 42 iu tx uj 9 5oa 5 f9 @f,4 a 0 2 f5 tn b 0 3 d bl q8 c 0 2 bg q8 d 0 5 7r @13,4 e @1i,4 iu tx uj f 0 5 bl f9 ix ml tn g 0 3 7r iu tx h 0 2 iu tn i 0 3 42 f9 tn j 0 1 mj k 0 2 42 q8 l 0 4 bg ml q9 tx m 5oa 7 @2v,4 f9 ix q8 n @41,5 o @41,4 p @41,5 q 0 6 @3m,4 iu q8 r @4a,4 s @4a,4 t @4a,4 u @3v,6 v @3v,7 w @4p,5 mj uj x @43,4 y @3s,7 z 0 4 bl f9 mj tn 10 @3z,7 11 @3z,7 12 @3z,5 13 0 2 7r mj 14 @44,4 15 0 3 42 mj uj 16 @4a,5 17 0 2 bg mj 18 @46,6 19 @7x,5 1a @7s,5 1b 0 1 q8 1c @7w,4 1d @7w,4 1e 0 2 d mj 1f @5n,5 1g @7n,6 1h @7n,7 1i @5y,4 1j @3x,7 1k @7k,7 1l @2z,4 1m @3x,6 1n 0 6 42 @6r,4 uj 1o @6s,4 @a,5 1p @7t,4 1q @8k,7 1r @8k,7 1s @2r,4 1t @9o,5 1u @4g,5 1v @bk,5 1w @bf,4 1x @c0,4 1y @aa,4 1z 0 5 d @8x,4 20 @c7,4 21 @ct,5 22 @a5,5 23 @bf,4 24 @5p,4 25 @co,4 26 @co,7 27 0 1 42 28 0 1 7r 29 0 1 bg 2a 0 1 f5 2b 0 1 iu 2c 0 4 d bl f9 mj 2d 0 6 d @by,5 2e @8m,6 2f 0 1 42 2g 0 1 7r 2h 0 1 bg 2i 0 1 f5 2j 0 1 q8 2k 0 3 bl iu tn 2l @16,8 2m @1m,4 iu tx 2n 0 1 42 2o 0 1 7r 2p 0 1 bg 2q 0 1 f5 2s @c3,8 2t @ez,5 2u @12,6 2v 0 2 bl tn 2w 0 1 42 2x 0 1 7r 2y 0 1 bg 2z 0 1 f5 30 0 3 bl f9 mj 31 0 5 @df,4 tn 32 0 2 d bl 33 0 2 bl q8 34 0 1 42 35 0 1 7r 36 0 1 bg 37 0 1 f5 38 @3d,5 39 @1a,5 3a @12,4 3b 0 1 42 3c 0 1 7r 3d 0 1 bg 3e 0 1 q8 3f @e8,7 3g @ib,4 3h @e0,6 3i @hr,7 3j @gu,5 f5 q9 tx uj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block031.certified)
private theorem ok : specs.all (audit Port10.Block031.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block031.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block031
