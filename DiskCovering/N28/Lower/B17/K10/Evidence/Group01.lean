module

public import DiskCovering.N28.Lower.B17.K10.Evidence
public import DiskCovering.N28.Lower.B17.Port10.Group01
public import DiskCovering.N28.Lower.B17.Port10.Group02
meta import DiskCovering.N28.Lower.B17.K10.Evidence
meta import DiskCovering.N28.Lower.B17.Port10.Group01
meta import DiskCovering.N28.Lower.B17.Port10.Group02

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block008
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨516, "37 0 0 1 42 1 0 1 7r 2 0 1 bg 3 0 1 f5 4 0 1 iu 5 0 1 mj 7 0 1 d 8 0 1 7r 9 0 1 bg a 0 1 f5 b 0 1 iu c 0 1 q8 d 0 2 f9 mj e 0 3 42 f9 tn f 0 1 7r g 0 1 bg h 0 1 f5 i 0 1 iu j 0 1 q8 k @v,4 l @v,5 m 0 3 bl f9 tn n 0 1 d o 0 1 42 p 0 1 7r q 0 1 bg r 0 1 f5 s 0 1 iu u 0 4 7x bl f9 mj v 0 1 d w 0 1 42 x 0 1 7r y 0 1 bg z 0 1 f5 10 0 1 iu 11 0 1 mj 14 0 1 7r 15 0 1 bg 16 0 1 f5 17 0 1 iu 18 0 1 mj 19 0 4 f9 ix ml tn 1a 0 3 f9 ix q8 1b 0 1 d 1c 0 1 42 1d 0 1 7r 1e 0 1 bg 1f 0 1 f5 1g 0 1 iu 1h 0 1 mj 1k 0 1 7r 1l 0 1 bg 1m 0 1 f5 1n 0 1 iu 1o 0 1 q8 1p @58,4 1q 0 6 d bl @1w,4 1r @5h,5 1s 0 1 bg 1t 0 1 f5 1u 0 1 iu 1v 0 1 mj 1w 0 1 q8 1x @z,8 1y 0 4 7r ix ml q9 1z @7,5 tn 20 0 1 bg 21 0 1 f5 22 0 1 iu 23 0 1 mj 24 0 1 q8 25 0 3 ix ml tn 26 @6,4 q9 27 0 1 7r 28 0 1 bg 29 0 1 f5 2a 0 1 iu 2b 0 1 mj 2c 0 1 q8 2d 0 1 tn 2f 0 1 7r 2g 0 1 bg 2h 0 1 f5 2i 0 1 iu 2j 0 1 bg 2k 0 1 f5 2l 0 1 iu 2m 0 1 mj 2n 0 1 q8 2o @1y,5 2p @2a,5 2r 0 1 bg 2s 0 1 f5 2t 0 1 iu 2u 0 1 mj 2v 0 1 q8 2x 0 a d 7r 83 8j ix ml q9 tx ub v5 2y @3d,5 30 0 1 bg 31 0 1 f5 32 0 1 iu 33 0 2 ix ml 34 0 1 d 35 0 1 42 36 0 1 7r 37 0 1 bg 38 0 1 f5 39 0 1 iu 3a 0 1 mj 3e 0 1 d 3f 0 1 42 3g 0 1 7r 3h 0 1 bg 3i 0 1 f5 3j 0 1 iu"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block008.certified)
private theorem ok : specs.all (audit Port10.Block008.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block008.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block008

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block009
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨503, "33 0 0 1 mj 4 0 1 f5 5 0 1 iu 6 0 1 mj 7 0 1 q8 8 5oa 7 49 7x bl f9 ix ml tn 9 0 6 d @9,5 a 0 4 7r ix ml tn b 0 5 42 @o,4 c 0 3 bg ml tn d @6,4 q9 e 0 4 ix ml q9 tx f 0 1 bg g 0 1 f5 h 0 1 iu i 0 1 mj j 0 1 q8 k 0 3 ix ml tn l @6,4 q9 m 0 1 d n 0 1 42 o 0 1 7r p 0 1 bg q 0 1 f5 r 0 1 iu s 0 1 mj v 0 1 bg w 0 1 f5 x 0 1 iu y 0 1 mj z 0 1 q8 10 0 1 tn 11 @3a,5 q9 12 0 1 d 13 0 1 42 14 0 1 7r 15 0 1 bg 16 0 1 f5 17 0 1 iu 18 0 1 mj 1b 0 1 7r 1c 0 1 bg 1d 0 1 f5 1e 0 1 iu 1f 0 1 mj 1g 0 1 q8 1h 0 4 @5d,4 1i 0 1 42 1j 0 1 7r 1k 0 1 bg 1l 0 1 f5 1m 0 1 iu 1n 0 1 mj 1o 0 1 q8 1q 0 a d p 17 @6g,4 nt pz tn 1r 0 1 d 1s 0 1 42 1t 0 1 7r 1u 0 1 bg 1v 0 1 f5 1w 0 1 iu 1x 0 1 mj 20 0 1 d 21 0 1 42 22 0 1 7r 23 0 1 bg 24 0 1 f5 25 0 1 iu 26 0 1 mj 29 0 1 bg 2a 0 1 f5 2b 0 1 iu 2c 0 1 mj 2d 0 1 q8 2e @6v,5 2f @6v,5 2g 0 1 f5 2h 0 1 iu 2i 0 1 mj 2j 0 1 q8 2k 0 2 ml tn 2l 0 3 ml q9 tx 2m 0 1 42 2n 0 1 7r 2o 0 1 f5 2p 0 1 iu 2q 0 1 mj 2r 0 1 q8 2s 0 1 tn 2u 0 5 d bg ml q9 tx 2v 0 1 d 2w 0 1 42 2x 0 1 7r 2y 0 1 bg 2z 0 1 f5 30 0 1 iu 31 0 1 mj 35 0 1 7r 36 0 1 f5 37 0 1 iu 38 0 1 mj 39 0 1 q8 3a @2n,4 3b @bc,5 3d 0 1 7r 3e 0 1 bg 3f 0 1 f5 3g 0 1 iu 3h 0 1 mj 3i 0 1 q8 3j 0 1 tn"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block009.certified)
private theorem ok : specs.all (audit Port10.Block009.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block009.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block009

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block010
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨557, "39 2 0 1 7r 3 0 1 bg 4 0 1 f5 5 0 1 iu 6 0 1 mj 7 0 1 q8 8 0 1 tn a 0 1 42 b 0 1 7r c 0 1 f5 d 0 1 iu e 0 1 mj f 0 1 q8 g 0 3 bg ml q9 h 0 2 ml tn j 0 1 7r k 0 1 bg l 0 1 f5 m 0 1 iu n 0 1 mj o 0 1 q8 p 0 1 tn q 0 1 7r r 0 1 bg s 0 1 f5 t 0 1 iu u 0 1 mj v 0 1 q8 w 0 3 f9 ix ml x 0 1 f5 y 0 1 iu z 0 1 mj 10 0 1 q8 11 0 4 7r ix ml tn 12 @2k,4 tn 13 0 5 bg ml q9 tx uj 14 0 5 d @9,4 15 0 4 f9 ix ml tn 16 0 4 ix ml q9 tx 17 0 1 d 18 0 1 42 1a 0 1 iu 1b 0 1 mj 1c 0 4 49 7x f5 tn 1d 0 1 d 1e 0 1 42 1f 0 1 7r 1g 0 1 bg 1h 0 1 f5 1i 0 1 iu 1j 0 1 mj 1m 0 1 d 1n 0 1 42 1o 0 1 7r 1p 0 1 bg 1q 0 1 f5 1r 0 1 iu 1s 0 1 mj 1w 0 1 42 1x 0 1 bg 1y 0 1 f5 1z 0 1 iu 20 0 1 mj 21 0 1 q8 23 0 3 ix ml tn 24 0 6 d 7r @3a,4 25 0 1 iu 26 0 1 mj 27 0 1 q8 28 0 2 f5 tn 29 0 5 bl @46,4 2a @56,6 2b 0 5 42 @4l,4 2c @5e,5 2d 0 2 f5 q9 2e @89,5 2f @52,6 2g 0 1 iu 2h 0 1 mj 2i 0 1 q8 2j @2d,8 2k 0 1 tn 2l @17,4 2m @9g,5 2n 0 1 42 2o 0 1 bg 2p 0 1 f5 2q 0 1 iu 2r 0 1 mj 2s 0 1 q8 2t @3v,5 2u @83,5 q9 2v 0 1 bg 2w 0 1 f5 2x 0 1 iu 2y 0 1 mj 2z 0 1 q8 30 @4s,5 31 @x,6 32 0 1 42 33 0 1 bg 34 0 1 f5 35 0 1 mj 36 0 1 q8 37 0 6 d @4u,5 38 0 1 iu 39 @21,6 3a @ab,6 3b 0 1 42 3c 0 1 7r 3d 0 1 bg 3e 0 1 f5 3f 0 1 iu 3g 0 1 mj 3h 0 1 q8 3i @1j,8 3j 0 1 42"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block010.certified)
private theorem ok : specs.all (audit Port10.Block010.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block010.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block010

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block011
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨622, "3f 0 0 1 bg 1 0 1 f5 2 0 1 iu 3 0 1 mj 4 0 1 q8 5 0 6 d bl f9 ix ml tn 6 0 4 7r ix ml q9 7 @7,5 tn 8 0 1 bg 9 0 1 f5 a 0 1 iu b 0 1 mj c 0 1 q8 d 0 3 ix ml tn e @14,6 f 0 1 42 g 0 1 bg h 0 1 iu i 0 1 mj j 0 1 q8 k @x,5 l 0 4 d f5 q9 tx m 0 2 f5 tn n 0 6 l 7r f5 q9 tx uj o @2m,6 q 0 1 bg r 0 1 iu s 0 1 mj t 0 1 q8 u 0 1 tn v 0 3 f5 q9 tx w @3j,6 x 0 1 42 y 0 1 7r z 0 1 bg 10 0 1 f5 11 0 1 iu 12 0 1 mj 13 0 1 q8 14 @4r,8 15 0 1 42 16 0 1 bg 17 0 1 iu 18 0 1 mj 19 0 1 q8 1a @5k,8 1b @3c,4 1c 0 2 f5 q9 1d @5u,6 1e @5u,6 1g 0 1 bg 1h 0 1 iu 1i 0 1 mj 1j 0 1 q8 1k 0 1 tn 1l @13,4 1m @6x,6 1n 0 1 42 1o 0 1 bg 1p 0 1 iu 1q 0 1 mj 1r 0 1 q8 1s @7x,8 1t @5p,4 1u @2d,4 1v @87,6 1w @87,6 1x 0 1 bg 1y 0 1 iu 1z 0 1 mj 20 0 1 q8 21 0 5 l @6n,4 22 @71,4 23 @8g,5 24 @7j,6 25 0 3 42 f5 q9 26 0 4 ix ml q9 tx 27 0 1 42 28 0 1 7r 29 0 1 bg 2b 0 1 mj 2c 0 1 q8 2e 0 2 bl tn 2f 0 4 d bl iu tx 2g 0 1 42 2h 0 1 7r 2i 0 1 bg 2j 0 1 f5 2k 0 1 iu 2l 0 1 mj 2m 0 1 q8 2o @c1,8 2p 0 1 mj 2q 0 1 q8 2r 5oa 5 f9 @2d,4 2s @a9,4 2t 0 5 @cm,4 tx 2u @6t,6 2v 0 3 bg ml tn 2w 0 4 bg ml q9 tx 2x 0 4 @dl,4 2y 0 1 iu 2z @80,4 30 0 1 f5 31 0 1 iu 32 0 1 mj 33 0 6 d @1l,5 34 0 2 ml tn 35 0 1 q8 36 @1n,4 q9 37 0 1 42 38 0 1 7r 39 0 1 bg 3a 0 1 f5 3b 0 1 iu 3c 0 1 mj 3d 0 1 q8 3e @fv,8 3f 0 1 f5 3g 0 1 iu 3h 0 1 mj 3i 0 1 q8 3j @1w,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block011.certified)
private theorem ok : specs.all (audit Port10.Block011.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block011.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block011

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block012
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨695, "3h 0 0 4 7r ix ml q9 1 0 3 bg ml q9 2 0 1 42 3 0 1 7r 4 0 1 bg 5 0 1 f5 6 0 1 mj 7 0 1 q8 8 0 3 bl iu tn 9 0 6 d bl f9 ix ml tn a 0 4 d bl iu tx b 0 1 42 c 0 1 7r d 0 1 bg e 0 1 f5 f 0 1 mj g 0 1 q8 h 0 2 bl iu i 0 2 bl tn j 0 1 42 k 0 1 7r l 0 1 bg m 0 1 f5 n 0 1 mj o 0 1 q8 p @22,8 q @17,4 r 0 1 f5 s 0 1 mj t 0 1 q8 u 0 6 d @40,4 tx v 0 6 l 49 bg iu tx uj w 0 4 42 iu tx uj x 0 2 iu tn y 0 2 ml tn z 0 3 d iu tx 10 0 2 7r iu 11 @52,5 12 0 1 42 13 0 1 7r 14 0 1 bg 15 0 1 f5 16 0 1 iu 17 0 1 mj 18 0 1 q8 1a @50,8 1b 0 1 q8 1c 0 5 l f5 q9 tx uj 1d 0 2 f5 tn 1e 0 5 @5p,5 1f 0 3 42 f9 tn 1g 0 1 mj 1h 0 5 42 @v,4 1i 0 4 bg ml q9 tx 1j 0 4 d f5 q9 tx 1k 0 1 iu 1l 0 2 7r tn 1m 0 2 bg tn 1n 0 4 @4e,4 1o 0 1 iu 1p 0 4 42 f9 ix q8 1q @25,4 1r 0 2 bg q8 1s @2a,7 1t @2a,5 1u 0 1 mj 1v @22,6 1w 5oa 7 l 49 7x bl f9 ix q8 1x 0 3 f5 q9 tx 1y 0 2 f5 q8 1z @2c,4 20 @2c,4 21 0 3 7r ix q8 22 @2i,6 23 0 5 @9x,4 q8 24 0 1 42 25 0 1 bg 26 0 1 f5 27 0 1 iu 28 0 1 q8 29 @ag,4 f9 mj 2a @3y,4 2b @b1,8 2c 0 4 bl f9 mj tn 2d @co,6 2e 0 2 7r mj 2f 0 1 bg 2g 0 1 f5 2h 0 1 iu 2i 0 1 q8 2j 0 3 bl f9 tn 2k @r,4 2l @6m,5 2m @57,4 mj uj 2n @e4,6 2o 0 4 f9 ix ml q9 2p @6d,4 2q @4r,7 mj uj 2r @31,6 2s 0 1 42 2t 0 1 7r 2u 0 1 bg 2v 0 1 f5 2w 0 1 iu 2z @3s,5 ix 30 0 1 mj 31 @97,4 32 5oa 7 @67,5 ml tn 33 @f7,8 34 @gn,5 tn 35 0 5 42 @fm,4 36 @gv,4 tn 37 @9l,6 38 @79,5 39 0 1 q8 3a 0 1 iu 3b @9e,6 3c 0 1 bg 3d 0 1 f5 3e 0 1 mj 3f 0 3 d bl q8 3g @bl,7 3h @23,6 3i 0 2 42 q8 3j @28,7"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block012.certified)
private theorem ok : specs.all (audit Port10.Block012.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block012.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block012

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block013
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨633, "3c 0 0 3 ix ml q9 1 0 1 iu 2 0 2 7r q8 3 0 5 l 49 7x bl q8 4 0 1 f5 5 0 1 iu 6 5oa 7 49 7x bl f9 ix ml tn 7 0 6 d @9,5 8 0 3 42 f9 tn 9 0 1 mj a 0 4 bg ml q9 tx b 0 1 q8 c 0 2 7r tn d 0 2 bg tn e 0 4 ix ml q9 tx f @12,5 g 5oa 5 f9 @e,4 h 0 2 42 q8 i 0 5 7r @r,4 j 0 2 iu tn k 0 5 @2f,5 l 0 3 d bl q8 m @1m,4 n @27,6 o 0 2 f5 q8 p 0 1 mj q 0 2 bg q8 r @2h,4 s 0 3 f5 q9 tx t 0 2 f5 tn u 0 2 iu tx v @4r,4 w @4r,7 x 0 1 42 y 0 1 7r z 0 1 bg 10 0 1 f5 11 0 1 iu 13 @4t,8 14 0 3 bl f9 mj 15 0 1 bg 16 0 1 f5 17 0 1 iu 18 0 1 q8 19 @47,7 1a 0 4 bl f9 mj tn 1b @3w,7 1c 0 2 7r mj 1d @67,5 1e 0 4 42 f9 mj uj 1f 0 4 @4z,4 1g @66,4 1h 5oa 7 @7v,4 f9 mj uj 1i 0 4 d bl f9 mj 1j 0 1 42 1k 0 1 7r 1l 0 1 bg 1m 0 1 f5 1o 0 1 q8 1p @86,8 1q 0 2 bl iu 1r 0 1 42 1s 0 1 7r 1t 0 1 bg 1u 0 1 f5 1v 0 1 iu 1x 0 1 q8 1y @98,8 1z 0 1 42 20 0 1 7r 21 0 1 bg 22 0 1 f5 23 0 1 mj 24 0 1 q8 25 @a5,8 26 @1z,4 27 0 1 bg 28 0 1 f5 29 0 1 mj 2a @c0,4 tn 2b 0 4 42 iu tx uj 2c 0 6 d @9f,5 2d @42,4 iu tx 2e @9m,4 2f 0 1 q8 2g 0 3 7r iu tx 2h 0 1 42 2i 0 1 7r 2j 0 1 bg 2k 0 1 f5 2l 0 1 iu 2m 0 1 mj 2o @cr,8 2p 0 1 42 2q 0 1 7r 2r 0 1 bg 2s 0 1 f5 2t 0 1 iu 2u 0 1 mj 2v 0 1 q8 2w @ds,8 2x 0 1 42 2y 0 1 7r 2z 0 1 bg 31 0 1 mj 32 0 1 q8 33 @el,8 34 @b8,4 35 0 4 d f5 q9 tx 37 0 1 7r 38 0 1 bg 3a 0 1 mj 3b 0 1 q8 3c 0 1 tn 3d 0 2 f5 q9 3e 0 1 42 3f 0 1 7r 3g 0 1 bg 3h 0 1 f5 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block013.certified)
private theorem ok : specs.all (audit Port10.Block013.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block013.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block013

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block014
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨575, "39 0 0 1 q8 1 0 6 d bl f9 ix ml tn 2 0 1 42 3 0 1 7r 4 0 1 bg 5 0 1 iu 6 0 1 mj 7 0 1 q8 8 @x,8 9 0 2 f5 tn a 0 2 f5 q9 b 0 1 42 c 0 1 7r d 0 1 bg e 0 1 f5 f 0 1 iu g 0 1 mj h 0 4 @24,4 i 0 1 42 j 0 1 7r k 0 1 bg l 0 1 iu m 0 1 q8 n @2v,8 o 0 1 mj p @22,4 q @22,4 r 0 1 7r s 0 1 bg t 0 1 iu u 0 1 mj v @2s,4 w 0 5 42 f5 q9 tx uj x 5oa 7 l 49 7x @a,4 y 0 4 d f5 q9 tx z 0 4 f9 ix ml q9 10 0 1 q8 11 @b,5 tn 12 0 1 42 13 0 1 7r 14 0 1 bg 15 0 1 f5 16 0 1 iu 17 0 1 mj 18 0 1 q8 19 @62,8 1a 0 1 42 1b 0 1 7r 1c 0 1 bg 1d 0 1 f5 1e 0 1 iu 1g 0 1 q8 1i 0 a d p 17 @71,4 nt pz tn 1j 0 1 42 1k 0 1 7r 1l 0 1 bg 1m 0 1 f5 1n 0 1 iu 1p 0 1 tn 1r 0 5 @80,4 q8 1s 0 1 42 1t 0 1 7r 1u 0 1 bg 1v 0 1 f5 1w 0 1 iu 1x 0 1 mj 1y 0 1 q8 1z @90,8 20 0 1 42 21 0 1 7r 22 0 1 bg 23 0 1 f5 24 0 1 iu 25 0 1 mj 26 @7t,6 27 0 1 42 28 0 1 7r 29 0 1 bg 2a 0 1 f5 2b 0 1 iu 2c 0 1 mj 2f @3t,c 2g 0 1 42 2h 0 1 7r 2i 0 1 bg 2j 0 1 f5 2k @bl,8 2l 0 1 42 2m 0 1 7r 2n 0 1 iu 2o 0 1 mj 2p 0 1 q8 2q 0 5 d bg ml q9 tx 2r @cm,8 2s 0 3 bg ml tn 2t 0 1 42 2u 0 1 7r 2w 0 1 iu 2x 0 1 mj 2y 0 1 q8 2z 0 1 tn 31 @1b,7 32 0 1 42 33 0 1 7r 35 0 1 iu 36 0 1 mj 37 0 1 q8 38 0 1 tn 3a @27,7 3b 0 1 42 3c 0 1 7r 3d 0 1 bg 3f 0 1 iu 3g 0 1 mj 3h 0 1 q8 3i @fh,8 3j 0 1 42"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block014.certified)
private theorem ok : specs.all (audit Port10.Block014.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block014.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block014

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block015
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨600, "3f 0 0 1 7r 1 0 1 f5 2 0 1 iu 3 0 1 mj 4 0 1 q8 5 0 6 d bl f9 ix ml tn 6 0 3 bg ml tn 7 @6,4 q9 8 0 1 42 9 0 1 7r a 0 1 f5 b 0 1 iu c 0 1 mj d 0 1 q8 e @u,5 f 0 2 ml tn g 0 1 42 h 0 1 7r i 0 1 f5 j 0 1 iu k 0 1 mj l 0 1 q8 m @1t,5 n @z,4 o 0 1 42 p 0 1 7r q 0 1 f5 r 0 1 mj s 0 1 q8 t @33,8 u 0 1 iu v @37,5 w @37,5 x 0 1 42 y 0 1 7r z 0 1 f5 10 0 1 iu 11 0 1 mj 12 0 2 bg q8 13 @42,5 14 @38,4 15 0 4 bl f9 ix q8 16 0 1 42 17 0 1 7r 18 0 1 f5 19 0 1 iu 1a 0 1 mj 1b 0 1 q8 1c 0 5 d bg ml q9 tx 1d @5v,8 1e @5v,5 1f 0 1 f5 1g 0 1 iu 1h 0 1 mj 1i 5oa 5 f9 ix ml q9 tx 1j 0 5 7r @8,4 1k 0 6 42 @1f,4 uj 1l 5oa 7 l 49 @a,5 1m 0 4 7r ix ml tn 1n @7j,5 1o @2b,7 1p 0 1 q8 1q 0 4 @88,4 1r 0 1 42 1s 0 1 7r 1t 0 1 bg 1u 0 1 f5 1v 0 1 iu 1w 0 1 q8 1x 0 3 bl f9 mj 1y @6,4 tn 1z 0 1 42 20 0 1 7r 21 0 1 bg 22 0 1 f5 23 0 1 mj 24 0 1 q8 25 0 2 bl tn 26 0 2 bl iu 27 0 1 42 28 0 1 7r 29 0 1 bg 2a 0 1 f5 2b 0 a d p 17 @ax,4 nt pz tn 2c 0 1 42 2d 0 1 7r 2e 0 1 bg 2f 0 1 f5 2h 0 1 mj 2i 0 1 q8 2k @11,c 2l 0 1 42 2m 0 1 7r 2n 0 1 bg 2o 0 1 f5 2q 0 1 mj 2r 0 1 q8 2s 0 1 tn 2u 0 1 42 2v 0 1 7r 2w 0 1 bg 2x 0 1 f5 2z 0 1 q8 30 0 1 tn 31 @4k,5 32 0 1 42 33 0 1 7r 34 0 1 bg 35 0 1 f5 36 0 1 iu 37 0 1 mj 38 0 1 q8 39 @en,8 3a 0 1 42 3b 0 1 7r 3c 0 1 bg 3d 0 1 f5 3e 0 1 iu 3f 0 1 mj 3g 0 4 @fk,4 3h 0 1 42 3i 0 1 7r 3j 0 1 bg"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block015.certified)
private theorem ok : specs.all (audit Port10.Block015.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block015.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block015
