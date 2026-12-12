module

public import DiskCovering.N28.Lower.B17.K10.Evidence
public import DiskCovering.N28.Lower.B17.Port10.Group05
public import DiskCovering.N28.Lower.B17.Port10.Group06
public import DiskCovering.N28.Lower.B17.Port10.Group07
meta import DiskCovering.N28.Lower.B17.K10.Evidence
meta import DiskCovering.N28.Lower.B17.Port10.Group05
meta import DiskCovering.N28.Lower.B17.Port10.Group06
meta import DiskCovering.N28.Lower.B17.Port10.Group07

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block032
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨733, "3i 0 0 4 d f5 q9 tx 1 5oa 7 d bl f9 ix ml q9 tx 2 0 2 d mj 3 0 1 42 4 0 1 7r 5 0 3 f5 q9 tx 6 0 3 bl f9 tn 7 0 5 l 49 7x mj uj 8 0 2 f5 tn 9 5oa 7 l 49 7x bl f9 ix q8 a 0 2 f5 q8 b @1r,9 c 0 5 @21,4 q8 d @1z,4 e 0 1 42 f 0 1 7r g 0 1 q8 h 0 6 @2q,5 tn i 0 6 l 49 7x f5 mj uj j @2y,4 k @26,4 l 0 4 bl f9 mj tn m 0 2 f5 q9 n 0 1 42 o 0 1 7r p 0 1 bg q @3j,5 r @35,4 s 0 3 d bl q8 t 0 3 bl iu tn u 0 5 @22,5 v 0 1 mj w @i,4 tx x @3p,4 y @5g,9 z @4r,5 bl q8 10 0 1 42 11 0 1 7r 12 0 1 bg 13 @5n,5 14 @59,4 15 @24,5 16 @24,5 17 @24,7 18 0 1 mj 19 @24,5 1a @63,9 1b @63,4 1c @7u,9 1d @55,5 bl iu q8 1e @7e,7 1f @7e,4 1g @3x,7 1h 0 2 7r mj 1i 0 2 iu tn 1j 0 3 42 mj uj 1k 0 3 42 f9 tn 1l 0 2 bg mj 1m 0 2 iu tx 1n 0 4 bg ml q9 tx 1o @9e,5 1p 0 1 q8 1q 0 2 7r tn 1r 0 2 bg tn 1s 0 6 @98,4 mj tn 1t 0 4 @ar,4 1u @ar,4 1v 0 1 42 1w 0 1 7r 1x 0 1 bg 1y 0 1 f5 1z 0 1 iu 20 0 4 d bl f9 mj 21 @97,8 22 @8o,6 23 0 1 42 24 0 1 7r 25 0 1 bg 26 0 1 f5 27 5oa 7 @bg,5 ml tn 28 @ad,8 29 @8v,5 2a @8v,5 2b 0 2 bl tx 2c @83,7 2d 0 1 7r 2e 0 1 bg 2f @dm,5 2g 5oa 5 @ed,5 2h @dg,4 2i @1z,9 2j @cc,8 2k @5m,4 2l @6d,4 2m @67,5 2n 0 1 mj 2o 0 1 q8 2p 0 1 7r 2q 0 1 bg 2r @1s,7 2s @6q,4 2t @d2,6 2u @by,7 2v @7w,4 2w @7q,5 2x 0 4 42 f9 mj uj 2y @g5,7 mj uj 2z @61,6 30 0 1 d 31 0 1 42 32 0 1 7r 33 0 1 bg 34 0 1 f5 35 0 1 iu 37 0 4 @80,4 38 0 1 d 39 0 1 42 3a 0 1 7r 3b 0 1 bg 3c 0 1 f5 3d 0 1 mj 3e 0 1 q8 3g 0 5 @bg,4 tn 3h 0 1 d 3i 0 1 42 3j 0 1 7r"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block032.certified)
private theorem ok : specs.all (audit Port10.Block032.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block032.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block032

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block033
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨544, "38 0 0 1 bg 1 0 1 f5 2 0 1 iu 3 0 1 mj 7 0 1 42 8 0 1 7r 9 0 1 q8 a 0 3 d q9 tx b 0 2 bg tn c 0 1 iu d 0 1 mj e 0 2 f5 tn f 0 3 bl f9 tn g 0 1 42 h 0 1 7r i 0 1 f5 j 0 5 d bg ml q9 tx k @18,4 l 0 1 mj m 0 2 iu tx n 0 2 iu tn o 0 1 q8 p @1d,5 q 0 1 d r 0 1 42 s 0 1 7r t 0 1 bg u 0 1 f5 v 0 1 iu w 0 1 mj z 0 1 d 10 0 1 42 11 0 1 7r 12 0 1 bg 13 0 1 iu 14 0 1 mj 15 0 1 q8 17 0 4 49 7x f5 tn 18 0 1 d 19 0 1 42 1a 0 1 7r 1b 0 1 bg 1e 0 1 d 1f 0 1 42 1g 0 1 mj 1h 0 1 q8 1i 0 1 iu 1j @4f,4 1k 0 4 49 bg ml tn 1l 0 4 7r ix ml tn 1m 0 3 l tx uj 1o 0 1 bg 1p 0 1 f5 1q 0 1 mj 1r 0 1 iu 1s 0 1 tn 1t 0 1 q8 1u @11,5 q9 1v 0 1 d 1w 0 1 42 1x 0 1 iu 1y 0 1 mj 1z 0 1 q8 20 @6j,4 21 @24,6 22 0 2 f5 q9 23 @29,6 24 0 1 d 25 0 1 42 26 0 1 bg 27 0 1 q8 29 0 2 7r tn 2a 0 6 49 7x bl f9 mj tn 2b @81,4 2c 0 2 l uj 2d @72,4 2e 0 1 42 2f 0 1 bg 2g 0 1 f5 2h 0 1 iu 2i 0 1 mj 2j 0 3 ix ml tn 2k 0 2 ix q8 2l @3j,6 2m 0 1 42 2n 0 1 bg 2o 0 1 iu 2p 0 1 q8 2q @2b,4 2r 0 6 l 49 7x f5 mj uj 2s 0 2 d mj 2t @ah,4 2u @3r,4 2v @4z,6 2w @at,5 2x 0 2 7r mj 2y 0 1 d 2z 0 1 42 30 0 1 7r 31 0 1 bg 32 0 1 f5 33 0 1 iu 36 0 a @45,4 iv jj mj qx rh tn 37 0 1 d 38 0 1 42 39 0 1 bg 3a 0 1 f5 3b 0 1 iu 3c @57,4 3d 0 2 l 7r 3e 0 1 mj 3f 0 1 d 3g 0 1 42 3h 0 1 7r 3i 0 1 bg 3j 0 1 f5"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block033.certified)
private theorem ok : specs.all (audit Port10.Block033.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block033.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block033

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block034
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨562, "37 0 0 1 iu 3 0 6 49 7x bl f9 mj tn 4 0 1 d 5 0 1 42 6 0 1 7r 7 0 1 bg 8 0 1 f5 9 0 1 mj a 0 1 q8 c 0 5 49 7x bl iu tn d 0 1 d e 0 1 7r f 0 1 f5 g 0 1 iu h 0 1 mj i 0 1 q8 k 0 6 42 bg ml q9 tx uj l 0 2 ml tn m 0 1 d n 0 1 iu o 0 1 mj p 0 1 q8 r @u,8 s 0 4 f5 q9 tx uj t 0 3 bg ml tn u 0 2 f5 tn v 0 3 ix ml tn w 0 1 d x 0 1 7r y 0 1 bg z 0 1 iu 10 0 1 mj 11 0 1 q8 12 0 1 tn 14 0 5 42 @1h,4 15 0 1 d 16 0 1 f5 17 0 1 iu 18 0 1 mj 19 0 1 q8 1b @3b,8 1c @2a,5 1d 0 5 42 f9 ix ml tn 1e 0 4 7r ix ml tn 1f 0 1 d 1g 0 1 7r 1h 0 1 bg 1i 0 1 f5 1j 0 1 iu 1k 0 1 mj 1l 0 1 tn 1m 0 3 f9 ix q8 1n 0 1 d 1o 0 1 f5 1p 0 1 iu 1q 0 1 mj 1r 0 1 q8 1t @5n,8 1u @4m,5 1v @2c,7 1w @2c,6 1x 0 1 d 1y 0 1 42 1z 0 1 7r 20 0 1 bg 21 0 1 f5 22 0 1 iu 23 0 1 mj 26 0 1 d 27 0 1 7r 28 0 1 mj 29 0 1 q8 2b 0 3 iu tx uj 2c @6f,4 2d 0 2 iu tn 2e @7w,4 2f 0 4 42 q9 tx uj 2g 0 1 d 2i 0 1 f5 2j 0 1 iu 2k 0 1 mj 2l 0 1 q8 2m 0 1 tn 2o @95,8 2p 0 1 7r 2q 0 1 f5 2r 0 1 mj 2s 0 4 @9p,4 2t 0 4 @66,4 2u 0 1 iu 2v @8y,5 2w 0 1 q8 2x 0 1 7r 2y 0 1 f5 2z @10,6 30 0 2 42 q8 31 0 1 iu 32 0 2 bg q8 33 0 3 d bl q8 34 0 1 tn 35 0 1 7r 36 0 1 f5 37 0 1 q8 38 @27,6 39 0 2 bg tn 3a 0 6 d bl @8k,4 3b 0 1 iu 3c 0 3 42 f9 tn 3d 0 1 mj 3e 0 1 d 3f 0 1 42 3g 0 1 7r 3h 0 1 bg 3i 0 1 f5 3j 0 1 iu"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block034.certified)
private theorem ok : specs.all (audit Port10.Block034.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block034.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block034

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block035
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨547, "33 0 0 1 mj 3 0 1 d 4 0 1 7r 5 0 1 bg 6 0 1 f5 7 0 1 q8 9 0 6 49 7x bl f9 mj tn a 0 3 42 f9 tn b 0 2 42 uj c 0 2 iu tn d 0 1 7r e 0 1 bg f 0 1 iu g 0 1 q8 h 0 2 42 mj i 0 6 d bl f9 ix ml tn j 0 6 l 49 7x f5 mj uj k 0 2 d mj l 0 5 42 @m,4 m 0 2 f5 tn n 0 2 f5 q9 o 0 4 @2d,4 p 0 1 d q 0 1 42 r 0 1 7r s 0 1 bg t 0 1 f5 u 0 1 iu x 0 a @3a,4 iv jj mj qx rh tn y 0 1 d z 0 1 7r 10 0 1 bg 11 0 1 f5 12 0 1 iu 14 @47,8 15 @47,5 16 0 4 42 f9 ix q8 17 @7,4 mj uj 18 0 1 d 19 0 1 42 1a 0 1 7r 1b 0 1 bg 1c 0 1 f5 1d 0 1 iu 1e 0 1 mj 1i 0 1 d 1j 0 1 42 1k 0 1 7r 1l 0 1 bg 1m 0 1 mj 1n 0 1 q8 1p 0 3 49 7x tn 1q 0 1 d 1r 0 1 42 1s 0 1 7r 1t 0 1 iu 1u 0 1 mj 1v 0 1 q8 1x 0 4 49 bg ml tn 1y 0 4 49 7x f5 tn 1z 0 1 d 20 0 1 42 21 0 1 7r 22 0 1 bg 23 0 1 q8 25 @1s,5 26 @6v,8 27 0 1 7r 28 0 1 bg 29 0 1 iu 2a 0 1 q8 2b @8u,5 2c 0 1 mj 2d @78,4 2e @78,4 2f 0 3 bl f9 tn 2g 0 1 d 2h 0 1 42 2i 0 1 7r 2j 0 1 bg 2k 0 1 f5 2l 0 1 iu 2o @77,c 2p 0 1 d 2q 0 1 42 2r 0 1 7r 2s 0 1 bg 2t 0 1 f5 2u 0 1 iu 2w @bi,8 2x 0 1 d 2y 0 1 42 2z 0 1 7r 30 0 1 bg 31 0 1 q8 33 @5v,5 34 @ay,8 35 0 1 d 36 0 1 42 37 0 1 7r 38 0 1 bg 39 0 1 f5 3b @5t,4 bl tn 3c @by,5 bl iu q8 3d 0 1 d 3e 0 1 42 3f 0 1 7r 3g 0 1 bg 3h 0 1 f5 3i 0 1 iu 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block035.certified)
private theorem ok : specs.all (audit Port10.Block035.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block035.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block035

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block036
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨546, "32 3 0 1 bg 4 0 1 iu 5 0 1 mj 6 0 1 q8 8 0 a d 7r 83 8j ix ml q9 tx ub v5 9 0 3 f5 q9 tx a 0 1 tn c 0 1 bg d 0 1 f5 e 0 1 iu f 0 1 mj g 0 1 q8 h 0 1 tn j @1b,c l 0 1 bg m 0 1 f5 n 0 1 iu o @20,c p 0 3 ix ml tn r 0 1 bg s 0 1 f5 t 0 1 iu u 0 2 ix ml v 0 1 42 w 0 1 f5 x 0 1 iu y 0 1 mj z 0 1 q8 10 0 1 tn 12 0 4 d ml q9 tx 13 0 1 f5 14 0 1 iu 15 0 1 mj 16 0 1 q8 18 0 4 bg ml q9 tx 19 0 6 d 7r @4g,4 1a 0 2 ml tn 1c 0 1 7r 1d 0 1 bg 1e 0 1 f5 1f 0 1 iu 1g 0 1 mj 1h 0 1 q8 1i 0 1 tn 1k 0 1 bg 1l 0 1 iu 1m 0 1 mj 1n 0 1 q8 1p @1m,8 1q 0 1 tn 1r @64,5 1s 0 1 f5 1t 0 1 iu 1u 0 1 mj 1v 0 1 q8 1w @4q,5 1x 0 3 bg ml tn 1y 0 3 ml q9 tx 1z 0 1 f5 20 0 1 iu 21 0 1 mj 22 0 1 q8 23 0 6 d bl f9 ix ml tn 24 @11,5 25 0 5 42 @e,4 26 @19,5 27 0 4 7r ix ml tn 28 0 1 42 29 0 1 7r 2a 0 1 bg 2b 0 1 f5 2c 0 1 iu 2d 0 1 mj 2e 0 1 q8 2g 0 a d p 17 @1u,4 nt pz tn 2h 0 1 42 2i 0 1 7r 2j 0 1 f5 2k 0 1 iu 2l 0 1 mj 2m 0 1 q8 2n 0 1 tn 2p 0 5 d @6o,4 2q 0 1 42 2r 0 1 7r 2s 0 1 f5 2t 0 1 iu 2u 0 1 mj 2v 0 1 q8 2x @w,7 2y @7b,4 2z 0 1 42 30 0 1 7r 31 0 1 bg 32 0 1 f5 33 0 1 iu 34 0 1 mj 35 0 1 q8 37 @36,c 38 0 1 42 39 0 1 iu 3a 0 1 mj 3b 0 1 q8 3d @a4,6 3e 0 1 tn 3f @dq,5 3g 0 1 42 3h 0 1 7r 3i 0 1 bg 3j 0 1 f5"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block036.certified)
private theorem ok : specs.all (audit Port10.Block036.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block036.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block036

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block037
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨554, "35 0 0 1 iu 1 0 1 mj 2 0 1 q8 4 0 a d p 17 bl f9 ix ml nt pz tn 5 0 1 42 6 0 1 bg 7 0 1 iu 8 0 1 mj 9 0 1 q8 b 0 3 ix ml tn c 0 6 d 7r ix ml q9 tx d 0 2 f5 tn e 0 3 f5 q9 tx g 0 1 bg h 0 1 f5 i 0 1 iu j 0 1 q8 l 0 1 tn m @14,8 n 0 1 mj o 0 1 42 p 0 1 bg q 0 1 mj r 0 6 d @2u,4 tn s 0 1 iu t @1x,4 u 0 1 q8 v 0 3 7r q9 tx w @27,5 x 0 4 7r ix ml tn y 0 1 42 z 0 1 iu 10 0 1 q8 11 0 2 bg tn 12 0 4 d ml q9 tx 13 0 2 7r tn 14 0 1 mj 15 @3m,4 16 0 2 f5 q9 17 0 3 bl f9 tn 18 0 1 42 19 0 1 7r 1a 0 1 bg 1b 0 1 iu 1c 0 1 mj 1d 0 1 q8 1e 0 1 tn 1g 0 4 d f5 q9 tx 1h 0 1 42 1i 0 1 7r 1j 0 1 bg 1l @3t,8 1m @5m,4 1n @x,6 1o 0 1 42 1p 0 1 7r 1q 0 1 bg 1r 0 1 mj 1s 0 1 q8 1u 0 1 tn 1v 0 4 d bl iu tx 1w @1z,6 1y 0 1 7r 1z 0 1 bg 20 0 1 f5 21 0 1 iu 22 0 1 mj 23 0 1 q8 24 0 1 tn 26 0 1 42 27 0 1 f5 28 0 1 mj 29 @8j,5 2a @54,6 2b 0 6 l 49 bg iu tx uj 2c 0 3 bg ml tn 2d 0 2 7r tx 2e 0 2 iu tn 2f 0 1 q8 2g 0 3 d iu tx 2h 0 1 42 2i 0 1 f5 2j @6n,4 2k @6n,6 2l @6n,4 2m @8l,8 2n 0 1 iu 2o 0 1 mj 2p 0 1 42 2q 0 1 7r 2r 0 1 bg 2s 0 1 f5 2u @4g,4 f9 mj 2v 0 3 bl iu tn 2w @4t,6 2x @7q,5 2y 0 2 bl q8 2z 0 1 d 30 0 1 42 31 0 1 7r 32 0 1 bg 33 0 1 f5 34 0 1 iu 35 0 1 mj 39 0 1 d 3a 0 1 42 3b 0 1 7r 3d 0 1 iu 3e 0 1 mj 3f 0 1 q8 3g 0 1 tn 3i 0 1 42 3j 0 1 iu"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block037.certified)
private theorem ok : specs.all (audit Port10.Block037.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block037.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block037

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block038
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨496, "35 0 0 1 mj 1 0 1 q8 3 0 4 d ml q9 tx 4 0 1 tn 5 0 3 f5 q9 tx 6 0 1 42 7 0 1 f5 8 0 1 iu 9 0 1 mj a 0 1 q8 c @11,6 d 0 2 ml tn e 0 1 42 f 0 1 7r g 0 1 mj h 0 1 q8 j 0 3 d q9 tx k 0 1 tn l 0 2 iu tx m 0 1 7r n 0 1 f5 p 0 4 bg ml q9 tx q 0 4 f9 ix ml tn r 0 3 bg ml tn s @x,4 t 0 2 iu tn u 0 1 q8 v 0 1 d w 0 1 42 x 0 1 7r y 0 1 bg 10 0 1 f5 11 0 1 iu 12 0 1 mj 13 0 1 q8 14 0 4 7r ix ml tn 15 @1n,5 16 @d,5 q9 17 @27,5 q9 18 @2e,6 19 @2e,4 q9 1a 0 1 bg 1b 0 1 f5 1c 0 1 iu 1d 0 1 mj 1e 0 1 q8 1f 0 1 tn 1g 0 3 ix ml q9 1h 0 1 d 1i 0 1 42 1j 0 1 7r 1k 0 1 bg 1l 0 1 f5 1m 0 1 iu 1n 0 1 mj 1o 0 1 q8 1r 0 1 7r 1s 0 1 bg 1t 0 1 f5 1u 0 1 iu 1v 0 1 mj 1w 0 1 q8 1x 0 1 tn 1y 0 1 ua 1z 0 1 d 20 0 1 42 21 0 1 7r 22 0 1 bg 23 0 1 f5 24 0 1 iu 25 0 1 mj 26 0 1 q8 29 0 1 d 2a 0 1 42 2b 0 1 7r 2c 0 1 bg 2d 0 1 f5 2e 0 1 iu 2f 0 1 mj 2g 0 1 q8 2j 0 1 d 2k 0 1 42 2l 0 1 7r 2m 0 1 bg 2n 0 1 f5 2o 0 1 iu 2p 0 1 mj 2q 0 1 q8 2t 0 1 7r 2u 0 1 f5 2v 0 1 iu 2w 0 1 mj 2x 0 1 q8 2y 0 1 tn 2z 0 1 ua 30 @90,6 31 0 1 7r 32 0 1 bg 33 0 1 f5 34 0 1 iu 35 0 1 mj 36 0 1 q8 37 0 1 tn 38 0 1 ua 39 0 1 d 3a 0 1 42 3b 0 1 7r 3c 0 1 bg 3d 0 1 f5 3e 0 1 iu 3f 0 1 mj 3g 0 1 q8 3j 0 1 iu"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block038.certified)
private theorem ok : specs.all (audit Port10.Block038.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block038.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block038

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block039
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨591, "3f 0 0 1 mj 1 0 1 q8 2 0 2 f5 tn 3 0 5 bl f9 ix ml tn 4 0 4 7r ix ml tn 5 0 5 42 @f,4 6 0 3 bg ml tn 7 @l,5 q9 8 @l,6 q9 9 5oa @18,5 q9 a 0 2 f5 q9 b @y,4 q9 c 0 1 bg d 0 1 f5 e 0 1 iu f 0 1 mj g 0 1 q8 h 0 1 tn i 0 3 ix ml q9 j 0 1 42 k 0 1 7r l 0 1 bg m 0 1 f5 n 0 1 iu o 0 1 mj p 0 1 q8 q 0 1 tn s 0 1 bg t 0 1 f5 u 0 1 iu v 0 1 mj w 0 1 q8 x 0 1 tn y @3c,6 z 0 6 @3c,5 ua 10 0 1 bg 11 0 1 f5 12 0 1 iu 13 0 1 mj 14 0 1 q8 15 0 1 ua 16 @2u,4 tn 17 0 6 d @4n,4 tx 18 0 1 42 19 0 1 7r 1a 0 1 bg 1b 0 1 f5 1c 0 1 iu 1d 0 1 mj 1e 0 1 q8 1f 0 1 tn 1h 0 1 42 1i 0 1 7r 1j 0 1 bg 1k 0 1 f5 1l 0 1 iu 1m 0 1 mj 1n 0 1 q8 1p 0 6 d @7d,5 1q 0 1 bg 1r 0 1 f5 1s 0 1 iu 1t 0 1 mj 1u 0 1 q8 1v 0 1 tn 1w @7g,6 1x @44,8 1y 0 1 bg 1z 0 1 iu 20 0 1 mj 21 0 1 q8 22 0 4 d f5 q9 tx 23 0 6 l 7r f5 q9 tx uj 24 0 1 tn 25 @7a,5 26 0 3 42 f5 q9 27 0 3 f5 q9 ua 28 0 1 42 29 0 1 7r 2a 0 1 bg 2b 0 1 iu 2c 0 1 mj 2d 0 1 q8 2e 0 1 tn 2f 0 1 ua 2g @1y,6 2h 0 1 42 2i 0 1 7r 2j 0 1 bg 2k 0 1 f5 2l 0 1 iu 2m 0 1 mj 2n 0 1 q8 2o 0 1 tn 2q 0 1 bg 2r 0 1 iu 2s 0 1 mj 2t 0 1 q8 2u 0 1 tn 2v @ba,4 2w @ag,5 2x 0 1 42 2y 0 1 7r 2z 0 1 bg 30 0 1 f5 31 0 1 iu 32 0 1 mj 33 0 1 q8 34 0 1 tn 36 0 1 bg 37 0 1 f5 38 0 1 iu 39 0 1 mj 3a 0 1 q8 3b @75,8 3c @eb,7 3d @e5,6 3e @at,8 3f @f6,6 3g 0 1 bg 3h 0 1 iu 3i 0 1 mj 3j 0 1 q8"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block039.certified)
private theorem ok : specs.all (audit Port10.Block039.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block039.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block039
