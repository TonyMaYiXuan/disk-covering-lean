module

public import DiskCovering.N28.Lower.B17.K10.Evidence
public import DiskCovering.N28.Lower.B17.Port10.Group07
public import DiskCovering.N28.Lower.B17.Port10.Group08
meta import DiskCovering.N28.Lower.B17.K10.Evidence
meta import DiskCovering.N28.Lower.B17.Port10.Group07
meta import DiskCovering.N28.Lower.B17.Port10.Group08

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block040
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨604, "3e 0 0 5 l f5 q9 tx uj 1 0 1 tn 2 0 4 d f5 q9 tx 3 0 4 7r ix ml q9 4 0 5 42 f9 ix ml q9 5 5oa 5 bl @8,4 6 0 3 f5 q9 ua 7 0 3 42 f5 q9 8 0 1 d 9 0 1 42 a 0 1 7r b 0 1 bg c 0 1 f5 d 0 1 iu e 0 1 mj f 0 1 q8 i 0 1 mj j 0 1 q8 k 0 2 f5 tn l @28,5 tn m 0 3 bg ml tn n @2l,6 o 0 4 @2k,4 p @7,5 tn q 0 1 iu r 0 2 f5 q9 s @10,4 q9 t 0 1 f5 u 0 1 iu v 0 1 mj w 0 1 q8 x 0 1 tn y @45,6 z 0 6 @45,5 ua 10 @16,5 11 0 1 42 12 0 1 7r 13 0 1 bg 14 0 1 f5 15 0 1 iu 16 0 1 mj 17 0 1 q8 18 0 1 tn 1a 0 1 f5 1b 0 1 iu 1c 0 1 mj 1d 0 1 q8 1e 0 1 tn 1f @67,6 1g @22,8 1h @38,5 1i 0 1 7r 1j 0 1 bg 1k 0 1 f5 1l 0 1 mj 1m 0 1 q8 1n 0 2 42 iu 1o 0 1 tn 1p 0 4 d bl iu tx 1q 0 4 7x bl iu ua 1r @3o,8 1s 0 1 42 1t 0 1 7r 1u 0 1 bg 1v 0 1 f5 1w 0 1 iu 1x 0 1 mj 1y 0 1 q8 1z 0 1 tn 21 0 1 7r 22 0 1 bg 23 0 1 f5 24 0 1 mj 25 0 1 q8 26 0 1 ua 27 @6u,6 28 0 2 iu tn 29 0 2 iu tx 2a 0 1 bg 2b 0 1 f5 2c 0 1 mj 2d 0 1 q8 2e @3d,4 2f 0 1 tn 2g @3d,6 2h @b6,6 2i @3k,6 2j 0 2 7r iu 2k @7d,8 2l 0 1 d 2m 0 1 42 2n 0 1 7r 2o 0 1 bg 2p 0 1 f5 2q 0 1 iu 2r 0 1 mj 2s 0 1 q8 2v 0 1 iu 2w 0 1 mj 2x 0 1 q8 2y @b3,4 2z @b3,6 30 @b3,5 31 @do,6 32 @b3,6 33 @b3,6 34 @az,4 35 @az,5 36 0 1 bg 37 0 1 iu 38 0 1 mj 39 0 1 tn 3a @bq,4 3b 0 3 ix ml q9 3c 0 1 q8 3d 0 1 7r 3e 0 1 bg 3f 0 1 f5 3g 0 1 iu 3h 0 1 q8 3i 0 1 ua 3j 0 2 f9 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block040.certified)
private theorem ok : specs.all (audit Port10.Block040.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block040.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block040

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block041
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨652, "3g 0 0 2 f9 tn 1 0 1 bg 2 0 1 f5 3 0 1 iu 4 0 1 q8 5 0 1 tn 6 0 4 d bl f9 mj 7 0 5 7x bl f9 mj ua 8 0 3 42 f9 mj 9 0 4 7r ix ml q9 a 0 6 42 f9 ix ml q9 ua b 0 2 7r mj c 0 1 bg d 0 1 f5 e 0 1 mj f 5oa 7 49 7x bl f9 ix ml tn g 0 6 d @9,5 h @1g,5 tn i 0 5 @1g,4 tn j @1v,6 k 0 4 @1u,4 l 0 1 q8 m 0 1 iu n 0 1 bg o 0 1 f5 p 0 1 iu q 0 1 mj r 0 3 ix ml tn s 0 6 @25,4 q8 ua t 0 4 42 f9 ix q8 u 5oa 7 l @2n,5 q8 v @w,4 q9 w 0 3 7r ix q8 x 0 5 @2y,4 q8 y 0 1 bg z 0 1 f5 10 0 1 iu 11 @3s,9 12 @3s,8 13 0 2 ix q8 14 @5j,4 tn 15 0 1 mj 16 @5n,6 17 @47,6 q9 18 5oa 5 @53,4 q9 19 0 2 7r tn 1a @12,5 1b 0 1 q8 1c 0 2 f5 q9 1d 0 5 @6u,4 ua 1e @8,6 tx 1f 0 @18,5 tn 1g 0 2 bg tn 1h @1t,7 1i 0 1 mj 1j @1p,4 1k 0 2 f5 tn 1l @27,7 1m 0 1 iu 1n 0 3 bg ml q9 1o 0 1 7r 1p 0 1 bg 1q 0 1 f5 1r 0 1 iu 1s 0 1 mj 1t 0 1 q8 1u 0 1 ua 1v @7h,5 tn 1w 0 1 42 1x 0 1 7r 1y 0 1 bg 1z 0 1 f5 20 0 1 iu 21 0 1 mj 22 0 1 q8 24 @9b,8 25 0 1 42 26 0 1 7r 27 0 1 bg 28 0 1 f5 29 0 1 iu 2a 0 1 mj 2b 0 1 q8 2c 0 1 tn 2e 0 1 7r 2f 0 1 bg 2g 0 1 iu 2h 0 1 mj 2i 0 1 q8 2j @2o,6 2k @4a,4 2l @5u,4 2m @ch,8 2n 0 1 42 2o 0 1 7r 2p 0 1 bg 2q 0 1 f5 2r 0 1 iu 2s 0 1 mj 2t 0 1 q8 2v 0 a d p 17 @ct,4 nt pz tn 2w 0 1 42 2x 0 1 7r 2y 0 1 f5 2z 0 1 iu 30 0 1 mj 31 0 1 q8 32 0 1 tn 33 0 1 ua 34 0 5 d bg ml q9 tx 35 0 1 42 36 0 1 7r 37 0 1 bg 38 0 1 f5 39 0 1 iu 3a 0 1 mj 3b 0 1 q8 3c 0 1 tn 3e 0 1 7r 3f 0 1 f5 3g 0 1 mj 3h 0 1 q8 3i @6z,6 3j 0 1 iu"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block041.certified)
private theorem ok : specs.all (audit Port10.Block041.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block041.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block041

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block042
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨651, "3e 0 0 3 bg ml tn 1 0 6 42 f9 ix ml q9 ua 2 @f,4 q9 3 0 1 7r 4 0 1 f5 5 0 1 iu 6 0 1 q8 7 0 2 ml q9 8 0 1 7r 9 0 1 f5 a 0 1 iu b 0 1 mj c 0 1 q8 d 0 4 f9 ix ml tn e @1x,5 f @1x,8 g @1x,5 h 0 1 d i 0 1 42 j 0 1 7r k 0 1 bg l 0 1 f5 m 0 1 iu n 0 1 mj o 0 1 q8 r 0 1 7r s 0 1 bg t 0 1 f5 u 0 1 iu v 0 1 q8 w 0 2 f9 mj x 0 6 d bl @2f,4 y 0 3 42 f9 tn z @4c,8 10 0 1 42 11 0 1 7r 12 0 1 bg 13 0 1 f5 14 0 1 iu 15 0 1 mj 16 0 1 q8 18 0 a d p 17 @1i,4 nt pz tn 19 0 1 42 1a 0 1 bg 1b 0 1 f5 1c 0 1 iu 1d 0 1 mj 1e 0 1 q8 1f 0 1 ua 1g 0 3 ix ml tn 1h 0 6 d 7r ix ml q9 tx 1i 0 1 bg 1j 0 1 iu 1k 0 1 mj 1l 0 1 q8 1m @v,5 1n 0 2 f5 tn 1o 0 2 f5 q9 1p @1b,4 q9 1q 0 1 bg 1r 0 1 f5 1s 0 1 iu 1t 0 1 mj 1u 0 1 q8 1v @4m,8 1w 0 5 @8s,4 tn 1x @17,5 1y 0 4 7r ix ml tn 1z 0 1 bg 20 0 1 f5 21 0 1 iu 22 0 6 d w @l,4 23 @61,8 24 @3j,8 25 0 7 l 7r @50,5 26 0 5 @41,4 ua 27 @26,7 28 0 7 @4h,4 qx rh tn 29 1lt @2a,5 2a @bn,8 2b 0 1 42 2c 0 1 bg 2d 0 1 f5 2e 0 1 iu 2f 0 1 mj 2g 0 1 q8 2i 0 2 ix ml 2j 0 1 bg 2k 0 1 f5 2l @bd,6 2m 0 1 iu 2n @42,5 q9 2o @df,8 2p @4i,6 2q 0 1 d 2r 0 1 42 2s 0 1 7r 2t 0 1 bg 2u 0 1 f5 2v 0 1 iu 2w 0 1 mj 2x 0 1 q8 30 0 1 iu 31 0 1 mj 32 0 1 q8 33 @7k,4 34 0 5 @ba,5 35 @6a,6 36 @6v,7 37 @g1,5 38 @2t,6 39 @7g,6 q9 3a 5oa @18,5 q9 3b @90,4 3c @gk,5 3d 0 1 iu 3e 0 1 mj 3f 0 1 q8 3g 0 1 tn 3h @9r,4 3i @9r,5 3j @hh,5"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block042.certified)
private theorem ok : specs.all (audit Port10.Block042.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block042.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block042

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block043
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨638, "3g 0 0 1 d 1 0 1 42 2 0 1 7r 3 0 1 bg 4 0 1 f5 5 0 1 iu 6 0 1 mj 7 0 1 q8 9 0 1 f5 a 0 1 iu b 0 1 mj c 0 4 7r ix ml q9 d 0 6 42 f9 ix ml q9 ua e 0 3 bg ml q9 f 0 1 d g 0 1 bg h 0 1 f5 i 0 1 iu j 0 1 mj k 0 1 q8 l 0 1 ua m 0 3 ix ml tn n 0 1 d o 0 1 42 p 0 1 bg q 0 1 f5 r 0 1 iu t 0 1 d u 0 1 42 v 0 1 7r w 0 1 bg x 0 1 f5 y 0 1 iu z 0 1 mj 10 0 1 q8 12 0 1 iu 13 0 1 mj 14 0 1 q8 15 0 4 d f5 q9 tx 16 0 6 l 7r f5 q9 tx uj 17 0 1 tn 18 @2i,4 q9 19 0 3 42 f5 q9 1a 0 3 f5 q9 ua 1b @3y,5 1c 0 1 iu 1d 0 1 mj 1e 0 4 f9 ix ml tn 1f @1n,6 1g @4q,4 tn 1h 0 2 f5 tn 1i @1y,8 1j @1u,5 1k @1u,5 1l @1u,5 1m @5s,5 1n @6e,5 tn 1o 0 1 d 1q 0 1 f5 1r 0 1 iu 1s 0 1 mj 1t 0 1 q8 1u 0 1 tn 1v 0 1 ua 1w 0 6 42 bg ml q9 tx uj 1x 0 1 mj 1y 0 1 q8 1z @2i,4 20 @1l,6 21 @30,5 22 @8c,6 23 0 5 @15,5 24 0 5 d @1e,4 25 @47,5 q9 26 @4e,6 27 0 1 iu 28 0 2 f5 q9 29 0 4 bg ml q9 ua 2a 0 1 iu 2b 0 1 mj 2c 0 1 tn 2d @o,4 2e 0 1 q8 2f @ae,6 2g @ae,8 2h @ae,5 2i 0 1 7r 2j 0 1 f5 2k 0 1 iu 2l 0 1 mj 2m 0 1 q8 2n @6s,6 2o @6l,5 2p @bq,8 2q @bq,5 2r 0 1 f5 2s 0 1 iu 2t 0 1 mj 2u 0 1 q8 2v 0 1 tn 2w @cw,6 2x @cw,8 2y @cw,5 2z 0 1 7r 30 0 1 f5 31 0 1 mj 32 0 1 q8 33 @96,6 34 0 2 42 iu 35 0 6 l 49 bg iu tx uj 36 @9d,5 37 0 2 iu tn 38 0 3 d iu tx 39 0 2 iu ua 3a @ey,8 3b @96,5 3c 0 1 7r 3d 0 1 f5 3e 0 1 mj 3f 0 1 q8 3g 0 1 tn 3h 0 1 iu 3i 0 2 ml q9 3j 0 1 7r"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block043.certified)
private theorem ok : specs.all (audit Port10.Block043.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block043.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block043

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block044
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨697, "3h 0 0 1 f5 1 0 1 mj 2 0 1 q8 3 0 4 f9 ix ml tn 4 0 2 42 iu 5 0 6 l 49 bg iu tx uj 6 0 3 bg ml tn 7 0 2 iu tn 8 0 3 d iu tx 9 0 2 iu ua a 0 6 42 f9 ix ml q9 ua b @v,4 q9 c 0 1 f5 d 0 1 mj e 0 1 q8 f 0 5 l 49 iu tx uj g 0 1 tn h @18,4 i 0 4 7r ix ml q9 j 0 5 @1f,5 k @1y,5 l 5oa 5 bl @1t,4 m @31,4 n @1x,5 o 0 2 7r iu p 0 1 d q 0 1 42 r 0 1 7r s 0 1 bg t 0 1 f5 u 0 1 iu v 0 1 mj w 0 1 q8 z 0 1 d 11 0 1 bg 12 0 1 f5 13 0 1 iu 14 0 1 mj 15 0 1 q8 16 0 1 tn 17 0 1 ua 18 0 1 q8 19 0 5 l f5 q9 tx uj 1a 0 2 f5 tn 1b 0 @2x,5 tn 1c 0 3 42 f9 tn 1d 0 1 mj 1e 0 4 d f5 q9 tx 1f @47,6 1g 0 5 bg ml q9 tx uj 1h 0 5 d @9,4 1i @79,5 q9 1j 0 1 iu 1k 0 3 f5 q9 ua 1l 0 4 bg ml q9 ua 1m 0 2 7r tn 1n 0 2 bg tn 1o 0 3 42 f5 q9 1p 0 1 iu 1q 0 2 bg q8 1r 0 4 42 f9 ix q8 1s 0 1 tn 1t 0 1 mj 1u 0 4 bl f9 ix q8 1v 0 2 f5 q8 1w 0 3 ix ml q9 1x 0 2 f5 q9 1y @88,5 1z 0 3 7r ix q8 20 0 1 7r 21 0 1 f5 22 0 1 iu 23 0 1 q8 24 0 4 d bl f9 mj 25 @2l,4 26 0 5 7x bl f9 mj ua 27 0 6 d @54,5 28 @54,5 29 @2e,4 mj tn 2a @5h,4 mj 2b @al,8 2c @al,5 2d 0 2 bg mj 2e 0 1 iu 2f 0 1 q8 2g @am,4 7x mj uj 2h 0 2 42 mj 2i 0 2 7r mj 2j @v,4 2k 0 1 tn 2l @aw,6 2m 0 3 7x mj ua 2n @6f,6 2o @4c,4 2p @ck,5 2q 0 2 d mj 2r @8j,4 2s 5oa 7 49 7x @8l,5 2t 0 2 bl q8 2u @3v,8 2v @6n,4 2w @db,7 2x @eq,4 2y 0 1 mj 2z 0 2 42 q8 30 @d9,6 tn 31 @f1,4 32 @dt,6 33 @96,6 34 @7e,4 35 @fv,5 36 @7e,4 37 @95,4 38 @95,4 39 0 2 7r q8 3a @ha,4 3b @g6,5 3c @e9,4 3d 0 1 mj 3e @c9,4 3f @8t,4 tn 3g @7k,5 ix q8 3h 0 3 d bl q8 3i @a9,4 3j @35,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block044.certified)
private theorem ok : specs.all (audit Port10.Block044.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block044.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block044

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block045
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨762, "3k 0 0 3 bg ml tn 1 0 2 f5 q8 2 0 3 ix ml q9 3 0 1 iu 4 0 2 f5 q9 5 0 2 7r q8 6 @v,4 q9 7 5oa 7 7x bl f9 ix ml q9 ua 8 0 2 f5 tn 9 5oa 7 49 @g,5 tn a 0 6 42 @o,5 b 0 6 d @i,5 c 0 1 mj d 0 5 @m,4 tn e 0 4 7r ix ml q9 f 0 5 bg ml q9 tx uj g 0 5 d @9,4 h 0 1 q8 i 5oa 7 @1c,5 q9 tx j 5oa 7 @1v,5 tx uj k 0 1 iu l @3e,4 m 0 4 bg ml q9 ua n 0 2 7r tn o 0 2 bg tn p @3k,9 q 0 3 42 f9 tn r 0 2 42 q8 s @3q,9 t @3h,8 u @54,4 v 0 3 d bl q8 w @1k,4 x @5z,4 y @3q,6 z @45,6 q9 10 0 1 mj 11 0 3 7x bl q8 12 0 2 bg q8 13 @4d,7 14 @4d,7 15 @39,4 16 @4e,9 17 @6o,4 18 0 1 iu 19 @44,6 1a @7p,4 1b 0 1 f5 1c 0 1 iu 1d 0 3 bl f9 tn 1e 0 2 7r mj 1f @48,5 1g 0 2 bg mj 1h 0 4 7x bl f9 mj 1i @71,6 1j @3b,7 1k 0 1 q8 1l 5oa 5 @92,5 1m @61,4 1n @61,4 1o @5r,4 mj 1p @9x,5 1q 0 4 d bl f9 mj 1r 0 1 7r 1s 0 1 bg 1t 0 1 f5 1u 0 1 mj 1v 0 1 q8 1w 0 2 42 iu 1x @9v,8 1y @9r,7 1z @1d,4 iu tx 20 0 2 iu tn 21 @39,4 iu ua 22 @b4,8 23 0 1 bg 24 0 1 f5 25 0 1 mj 26 0 1 tn 27 @18,6 28 @6x,4 iu 29 @bc,6 2a @7m,7 2b 0 1 q8 2c @4b,7 2d @2y,4 2e 0 2 7r iu 2f 0 1 7r 2g 0 1 bg 2h 0 1 f5 2i 0 1 iu 2j 0 1 mj 2k 0 1 q8 2l 0 4 @e2,4 2m @e2,8 2n 0 1 7r 2o 0 1 bg 2p 0 1 iu 2q 0 1 mj 2r 0 1 q8 2s @10,6 2t @fh,4 2u 0 3 42 f5 q9 2v 0 4 7x f5 q9 ua 2w 0 4 d f5 q9 tx 2x @fr,8 2y 0 1 7r 2z 0 1 bg 30 0 1 iu 31 0 1 mj 32 0 1 tn 33 0 4 42 f9 ix q8 34 @ib,4 35 @1p,5 36 @1p,6 37 @1p,6 38 @hg,8 39 0 4 bl f9 ix q8 3a 0 1 7r 3b 0 1 iu 3c 0 1 q8 3d @fi,4 3e 0 4 49 7x f5 tn 3f @ib,8 3g 0 3 d f5 tn 3h @fu,5 3i @3y,4 tn 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block045.certified)
private theorem ok : specs.all (audit Port10.Block045.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block045.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block045

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block046
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨714, "3j 0 0 3 42 f5 q9 1 0 4 7x f5 q9 ua 2 0 4 d f5 q9 tx 3 0 6 42 f9 ix ml q9 ua 4 0 3 bg ml q9 5 0 1 iu 6 0 3 bl f9 tn 7 0 5 l f5 q9 tx uj 8 0 2 f5 tn 9 0 3 42 f9 tn a 0 1 mj b @1j,6 c 0 3 ix ml q9 d 0 1 q8 e 0 3 f5 q9 ua f 0 2 7r tn g 0 2 bg tn h @2t,5 i @26,5 j 0 1 7r k 0 1 bg l 0 1 f5 m 0 1 iu n 0 1 q8 o 0 2 f9 mj p 0 2 f9 tn q @3f,8 r 0 1 7r s 0 1 bg t 0 1 f5 u 0 1 iu v 0 1 mj w 0 1 q8 x 0 6 d bl f9 ix ml tn y 0 5 @4l,4 tn z @4t,8 10 0 1 7r 11 0 1 iu 12 0 1 mj 13 0 1 tn 14 0 4 @5h,4 15 0 1 q8 16 0 2 f5 q9 17 @5p,5 18 0 1 7r 19 0 1 mj 1a 0 1 q8 1b 0 6 42 bg ml q9 tx uj 1c @17,5 tn 1d 0 5 d @g,4 1e 0 4 bg ml q9 ua 1f 0 1 iu 1g @76,4 tn 1h @6o,4 1i @1x,4 1j @7v,8 1k 0 1 7r 1l 0 1 f5 1m 0 1 iu 1n 0 1 mj 1o 0 1 q8 1p 0 1 tn 1q @2c,8 1r @25,7 1s @25,6 1t @9g,8 1u 0 1 d 1v 0 1 42 1w 0 1 7r 1y 0 1 iu 1z 0 1 mj 20 0 1 q8 21 0 1 tn 22 0 1 ua 23 0 1 7r 24 0 1 f5 25 0 1 iu 26 0 1 q8 27 0 1 tn 28 @4p,8 29 @4i,7 2a @4i,6 2b 0 1 mj 2c @bx,8 2d 0 1 7r 2e 0 1 f5 2f 0 1 mj 2g @62,8 2h @62,6 2i @62,7 2j @62,6 2k 0 4 42 bg ml tn 2l 0 2 42 iu 2m 0 4 d bg ml tn 2n 0 6 l 49 bg iu tx uj 2o 0 4 49 bg ml tn 2p 0 2 iu tn 2q 0 1 q8 2r 0 3 d iu tx 2s 0 2 iu ua 2t @ew,8 2u 0 1 7r 2v 0 1 f5 2w 0 1 mj 2x 0 2 42 q8 2y 0 1 iu 2z 0 2 bg q8 30 0 3 d bl q8 31 0 1 tn 32 0 3 7x bl q8 33 @gb,8 34 @gb,5 35 0 1 7r 36 0 1 f5 37 0 1 iu 38 0 1 mj 39 0 1 q8 3a @au,8 3b @au,6 3c @au,7 3d @au,6 3e @4s,6 3f @4n,6 3g @4e,6 3h @iq,8 3i @fp,4 3j @i7,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block046.certified)
private theorem ok : specs.all (audit Port10.Block046.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block046.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block046

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block047
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨688, "3g 0 0 6 42 bg ml q9 tx uj 1 5oa 7 l 49 @a,5 2 0 1 mj 3 0 4 7r ix ml q9 4 0 5 d @u,4 5 0 4 f9 ix ml q9 6 0 1 q8 7 0 1 iu 8 0 2 f5 q9 9 0 4 bg ml q9 ua a 0 2 7r tn b 0 2 bg tn c 0 1 7r d 0 1 f5 e 0 1 iu f 0 1 q8 g @2j,8 h @1y,7 i @1e,6 j 0 3 bl f9 mj k 0 1 tn l 0 3 42 f9 mj m 0 6 42 @2m,4 ua n 0 2 bg mj o 0 1 d p 0 1 42 q 0 1 7r r 0 1 bg s 0 1 f5 t 0 1 iu u 0 1 mj v 0 1 q8 y 0 1 7r z 0 1 f5 10 0 1 mj 11 0 1 q8 12 0 1 tn 13 0 2 42 iu 14 0 6 l 49 bg iu tx uj 15 0 3 d iu tx 16 0 2 iu ua 17 @2j,8 18 0 3 bg ml q9 19 0 1 7r 1a 0 1 f5 1b 0 1 q8 1c @4z,4 1d 0 6 d bl f9 ix ml tn 1e 0 1 iu 1f @3y,4 tn 1g 0 1 mj 1h @42,8 1i @1j,5 1j 0 1 7r 1k 0 1 f5 1l 0 1 iu 1m 0 1 mj 1n 0 1 tn 1o 0 4 42 f9 ix q8 1p 0 2 bg q8 1q @5d,8 1r @2u,5 1s 0 4 bl f9 ix q8 1t 0 1 7r 1u 0 1 f5 1v 0 1 iu 1w 0 1 q8 1x @a2,8 1y @9h,7 1z @8x,6 20 0 4 42 bg ml tn 21 @3v,8 22 @3r,5 23 0 4 d bg ml tn 24 0 1 mj 25 0 4 49 bg ml tn 26 @87,8 27 0 1 iu 28 @90,4 tn 29 0 2 f5 tn 2a @ci,8 2b @ci,9 2c @5m,5 2d 0 1 mj 2e @co,6 2f @co,7 2g @co,6 2h 0 1 q8 2i @ck,4 2j @ck,6 2k @ck,4 2l @ck,4 2m 0 1 7r 2n 0 1 f5 2o 0 1 iu 2p @d1,4 2q @82,8 2r @7y,5 2s 0 1 mj 2t 0 1 q8 2u @c4,8 2v @9l,5 2w 0 1 f5 2x @43,5 2y 0 3 d bl q8 2z @7r,4 30 @9c,5 31 0 1 mj 32 0 2 42 q8 33 0 3 7x bl q8 34 0 3 ix ml q9 35 0 1 iu 36 @ft,4 37 @ft,4 38 0 2 7r q8 39 @bm,5 3a 0 1 d 3b 0 1 42 3c 0 1 7r 3d 0 1 bg 3e 0 1 f5 3f 0 1 iu 3g 0 1 mj 3h 0 1 q8"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block047.certified)
private theorem ok : specs.all (audit Port10.Block047.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block047.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block047
