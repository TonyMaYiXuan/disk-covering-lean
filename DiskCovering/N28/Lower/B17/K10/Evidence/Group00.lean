module

public import DiskCovering.N28.Lower.B17.K10.Evidence
public import DiskCovering.N28.Lower.B17.Port10.Group00
public import DiskCovering.N28.Lower.B17.Port10.Group01
meta import DiskCovering.N28.Lower.B17.K10.Evidence
meta import DiskCovering.N28.Lower.B17.Port10.Group00
meta import DiskCovering.N28.Lower.B17.Port10.Group01

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block000
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨475, "33 0 0 1 7r 1 0 1 bg 2 0 1 f5 3 0 1 iu 4 0 1 mj 5 0 1 q8 6 0 4 f9 ix ml tn 7 0 1 7r 8 0 1 bg 9 0 1 f5 a 0 1 iu b 0 1 mj c 0 1 q8 d 0 3 f9 ix ml e 0 1 7r f 0 1 bg g 0 1 f5 h 0 1 iu i 0 1 mj j 0 1 q8 k @u,5 m 0 1 7r n 0 1 bg o 0 1 f5 p 0 1 iu q 0 1 mj r 0 1 q8 t 0 5 42 @2k,4 v 0 1 7r w 0 1 bg x 0 1 f5 y 0 1 iu z 0 1 mj 10 0 1 q8 12 @w,7 13 0 1 7r 14 0 1 bg 15 0 1 f5 16 0 1 iu 17 0 1 mj 18 0 1 q8 19 @4b,6 1a 0 1 7r 1b 0 1 bg 1c 0 1 f5 1d 0 1 iu 1e 0 1 mj 1f 0 1 q8 1g @4b,5 1h 0 1 d 1i 0 1 42 1j 0 1 7r 1k 0 1 bg 1l 0 1 f5 1m 0 1 iu 1n 0 1 mj 1r 0 1 d 1s 0 1 42 1t 0 1 7r 1u 0 1 bg 1v 0 1 f5 1w 0 1 iu 1x 0 1 mj 21 0 1 42 22 0 1 7r 23 0 1 bg 24 0 1 f5 25 0 1 iu 26 0 1 mj 27 0 1 q8 28 0 6 d bl @7q,4 29 0 1 d 2a 0 1 42 2b 0 1 7r 2c 0 1 bg 2d 0 1 f5 2e 0 1 iu 2f 0 1 mj 2h 0 1 d 2i 0 1 42 2j 0 1 7r 2k 0 1 bg 2l 0 1 f5 2m 0 1 iu 2n 0 1 mj 2r 0 1 d 2s 0 1 42 2t 0 1 7r 2u 0 1 bg 2v 0 1 f5 2w 0 1 iu 2x 0 1 mj 2z 0 1 bg 30 0 1 f5 31 0 1 iu 32 0 1 mj 33 0 1 q8 34 0 3 ix ml tn 35 0 4 7r ix ml q9 36 0 1 d 37 0 1 42 38 0 1 7r 39 0 1 bg 3a 0 1 f5 3b 0 1 iu 3c 0 1 mj 3f 0 1 7r 3g 0 1 f5 3h 0 1 iu 3i 0 1 mj 3j 0 1 q8"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block000.certified)
private theorem ok : specs.all (audit Port10.Block000.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block000.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block000

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block001
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨549, "3d 0 5oa 7 49 7x bl f9 ix ml tn 1 0 6 d @9,5 2 0 5 42 @h,4 3 0 3 bg ml tn 4 0 4 f9 ix ml q9 5 @d,4 q9 6 0 1 7r 7 0 1 bg 8 0 1 f5 9 0 1 iu a 0 1 mj b 0 1 q8 c @11,5 tn d 0 1 7r e 0 1 bg f 0 1 f5 g 0 1 iu h 0 1 mj i 0 1 q8 j 0 3 f9 ix ml k 0 1 d l 0 1 42 m 0 1 7r n 0 1 bg o 0 1 f5 p 0 1 iu q 0 1 mj s 0 1 7r t 0 1 bg u 0 1 f5 v 0 1 iu w 0 1 mj x 0 1 q8 y @1m,5 z 0 1 d 10 0 1 7r 11 0 1 bg 12 0 1 f5 13 0 1 iu 14 0 1 mj 15 0 1 q8 16 0 4 @4u,4 17 0 1 d 18 0 1 42 19 0 1 7r 1a 0 1 bg 1b 0 1 f5 1c 0 1 iu 1d 0 1 mj 1g 0 1 7r 1h 0 1 bg 1i 0 1 f5 1j 0 1 iu 1k 0 1 mj 1l 0 1 q8 1m @52,6 1n 0 1 7r 1o 0 1 f5 1p 0 1 iu 1q 0 1 mj 1r 0 1 q8 1s @6n,5 1t 0 2 ml tn 1u 0 1 d 1v 0 1 7r 1w 0 1 bg 1x 0 1 f5 1y 0 1 iu 1z 0 1 mj 20 0 1 q8 21 @3h,6 22 0 1 d 23 0 1 42 24 0 1 7r 25 0 1 bg 26 0 1 f5 27 0 1 iu 28 0 1 mj 2a 0 1 d 2b 0 1 42 2c 0 1 7r 2d 0 1 bg 2e 0 1 f5 2f 0 1 iu 2g 0 1 mj 2i 0 1 7r 2j 0 1 f5 2k 0 1 iu 2l 0 1 mj 2m 0 1 q8 2n @38,4 2o @a6,5 2p 0 1 d 2q 0 1 42 2r 0 1 7r 2s 0 1 bg 2t 0 1 f5 2u 0 1 iu 2v 0 1 mj 2y 0 1 bg 2z 0 1 iu 30 0 1 mj 31 0 1 q8 32 0 2 f5 tn 33 0 5 @cr,5 34 0 4 7r ix ml tn 35 @cp,7 36 0 2 f5 q9 37 0 4 ix ml q9 tx 38 0 1 bg 39 0 1 f5 3a 0 1 iu 3b 0 1 mj 3c 0 1 q8 3d 0 3 ix ml tn 3e @6,4 q9 3f 0 1 42 3g 0 1 7r 3h 0 1 bg 3i 0 1 f5 3j 0 1 iu"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block001.certified)
private theorem ok : specs.all (audit Port10.Block001.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block001.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block001

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block002
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨507, "39 0 0 1 mj 1 0 1 q8 2 0 6 d bl f9 ix ml tn 3 0 1 d 4 0 1 42 5 0 1 7r 6 0 1 bg 7 0 1 f5 8 0 1 iu 9 0 1 mj c 0 1 42 d 0 1 7r e 0 1 bg f 0 1 f5 g 0 1 iu h 0 1 mj i 0 1 q8 j @1t,8 k 0 1 d l 0 1 42 m 0 1 7r n 0 1 bg o 0 1 iu p 0 1 mj r 0 2 7x f5 s 0 1 d t 0 1 42 u 0 1 7r v 0 1 bg w 0 1 f5 x 0 1 iu y 0 1 mj 10 0 1 d 11 0 1 42 12 0 1 7r 13 0 1 bg 14 0 1 f5 15 0 1 iu 16 0 1 mj 18 0 1 7r 19 0 1 bg 1a 0 1 f5 1b 0 1 iu 1c 0 1 mj 1d 0 1 q8 1e 0 4 @51,4 1f 0 1 d 1g 0 1 42 1h 0 1 7r 1i 0 1 bg 1j 0 1 f5 1k 0 1 iu 1l 0 1 mj 1o 0 1 7r 1p 0 1 f5 1q 0 1 iu 1r 0 1 mj 1s 0 1 q8 1t 0 3 bg ml tn 1u @1p,5 q9 1v @1w,6 1w @k,4 q9 1x 0 1 7r 1y 0 1 bg 1z 0 1 f5 20 0 1 iu 21 0 1 mj 22 0 1 q8 23 0 3 f9 ix ml 24 0 1 d 25 0 1 42 26 0 1 7r 27 0 1 bg 28 0 1 f5 29 0 1 iu 2a 0 1 mj 2d 0 1 7r 2e 0 1 bg 2f 0 1 f5 2g 0 1 iu 2h 0 1 mj 2i 0 1 q8 2j @1m,5 2k 0 1 d 2l 0 1 42 2m 0 1 7r 2n 0 1 bg 2o 0 1 f5 2p 0 1 iu 2q 0 1 mj 2s 0 1 d 2t 0 1 42 2u 0 1 7r 2v 0 1 bg 2w 0 1 f5 2x 0 1 iu 2y 0 1 mj 30 0 1 7r 31 0 1 bg 32 0 1 f5 33 0 1 iu 34 0 1 mj 35 0 1 q8 36 @40,5 37 0 1 7r 38 0 1 bg 39 0 1 iu 3a 0 1 mj 3b 0 1 q8 3c 0 2 f5 tn 3d @63,6 3e @7z,6 3f 0 2 f5 q9 3g 0 1 7r 3h 0 1 bg 3i 0 1 f5 3j 0 1 iu"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block002.certified)
private theorem ok : specs.all (audit Port10.Block002.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block002.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block002

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block003
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨608, "3h 0 0 1 mj 1 0 4 f9 ix ml tn 2 0 3 f9 ix q8 3 0 1 42 4 0 1 7r 5 0 1 bg 6 0 1 f5 7 0 1 iu 8 0 1 mj 9 0 1 q8 a 0 6 d bl @17,4 b 0 1 7r c 0 1 bg d 0 1 f5 e 0 1 iu f 0 1 q8 g 0 2 f9 mj h 0 2 f9 tn i 0 1 7r j 0 1 bg k 0 1 f5 l 0 1 mj m 5oa 7 49 7x @1k,5 n @1t,8 o 0 5 42 @38,4 p @3f,5 q9 q 0 1 q8 r 0 1 iu s 0 1 7r t 0 1 bg u 0 1 f5 v 0 1 iu w 0 1 mj x 0 4 42 f9 ix q8 y 5oa 7 l @1y,5 q8 z @1g,6 10 @52,6 11 0 5 @44,4 q8 12 0 1 7r 13 0 1 bg 14 0 1 f5 15 0 1 iu 16 0 1 mj 17 0 1 q8 18 5oa 5 @2q,4 tx 19 0 5 @57,5 1a @3e,7 1b 0 1 bg 1c 0 1 f5 1d 0 1 iu 1e 0 1 mj 1f @14,7 1g @14,7 1h 0 2 ix q8 1i 0 4 7r ix ml tn 1j @4u,7 1k @f,5 q9 1l 0 1 42 1m 0 1 7r 1n 0 1 bg 1o 0 1 f5 1p 0 1 iu 1q 0 1 mj 1r 0 4 @7z,4 1s 0 1 d 1t 0 1 42 1u 0 1 7r 1v 0 1 bg 1w 0 1 f5 1x 0 1 iu 1y 0 1 mj 20 0 1 7r 21 0 1 bg 22 0 1 f5 23 0 1 iu 24 0 1 q8 25 @8p,4 26 @8p,4 27 0 1 42 28 0 1 7r 29 0 1 bg 2a 0 1 f5 2b 0 1 iu 2c 0 1 mj 2d 0 1 q8 2e 0 a d p 17 @am,4 nt pz tn 2f 0 1 d 2g 0 1 42 2h 0 1 7r 2i 0 1 bg 2j 0 1 f5 2k 0 1 iu 2l 0 1 mj 2n 0 1 7r 2o 0 1 bg 2p 0 1 f5 2q 0 1 iu 2r 0 1 mj 2s 0 1 q8 2t @di,6 2u 0 1 42 2v 0 1 7r 2w 0 1 bg 2x 0 1 f5 2y 0 1 iu 2z 0 1 mj 30 0 1 q8 31 @dc,8 32 0 1 d 33 0 1 42 34 0 1 7r 35 0 1 bg 36 0 1 f5 37 0 1 iu 38 0 1 mj 3a 0 1 42 3b 0 1 7r 3c 0 1 bg 3d 0 1 f5 3e 0 1 iu 3f 0 1 mj 3g 0 1 q8 3h @f5,8 3i 0 1 42 3j 0 1 7r"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block003.certified)
private theorem ok : specs.all (audit Port10.Block003.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block003.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block003

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block004
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨501, "37 0 0 1 bg 1 0 1 f5 2 0 1 iu 3 0 1 mj 4 0 1 q8 5 0 6 d bl f9 ix ml tn 6 0 1 42 7 0 1 7r 8 0 1 bg 9 0 1 f5 a 0 1 iu b 0 1 mj c 0 1 q8 d 0 a d p 17 @13,4 nt pz tn e 0 1 d f 0 1 42 g 0 1 7r h 0 1 bg i 0 1 f5 j 0 1 iu k 0 1 mj m 0 1 d n 0 1 42 o 0 1 7r p 0 1 bg q 0 1 f5 r 0 1 iu s 0 1 mj v 0 1 d w 0 1 42 x 0 1 7r y 0 1 bg z 0 1 f5 10 0 1 iu 11 0 1 mj 13 0 1 7r 14 0 1 f5 15 0 1 iu 16 0 1 mj 17 0 1 q8 18 0 2 ml tn 19 0 3 bg ml q9 1a 0 1 d 1b 0 1 42 1c 0 1 7r 1d 0 1 bg 1e 0 1 f5 1f 0 1 iu 1g 0 1 mj 1i 0 1 42 1j 0 1 7r 1k 0 1 bg 1l 0 1 f5 1m 0 1 iu 1n 0 1 mj 1o 0 1 q8 1p @65,8 1q 0 1 42 1r 0 1 7r 1s 0 1 bg 1t 0 1 f5 1u 0 1 iu 1v 0 1 mj 1w 0 1 q8 1x @65,c 1y 0 1 42 1z 0 1 7r 20 0 1 bg 21 0 1 f5 22 0 1 iu 23 0 1 mj 24 0 1 q8 25 @7a,c 26 0 1 d 27 0 1 42 28 0 1 7r 29 0 1 bg 2a 0 1 f5 2b 0 1 iu 2c 0 1 mj 2f 0 1 d 2g 0 1 42 2h 0 1 7r 2i 0 1 bg 2j 0 1 f5 2k 0 1 iu 2l 0 1 mj 2n 0 1 d 2o 0 1 42 2p 0 1 7r 2q 0 1 bg 2r 0 1 f5 2s 0 1 iu 2t 0 1 mj 2w 0 1 d 2x 0 1 42 2y 0 1 7r 2z 0 1 bg 30 0 1 f5 31 0 1 iu 32 0 1 mj 35 0 1 d 36 0 1 42 37 0 1 7r 38 0 1 bg 39 0 1 f5 3a 0 1 iu 3b 0 1 mj 3d 0 1 d 3e 0 1 42 3f 0 1 7r 3g 0 1 bg 3h 0 1 f5 3i 0 1 iu 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block004.certified)
private theorem ok : specs.all (audit Port10.Block004.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block004.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block004

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block005
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨484, "32 2 0 1 d 3 0 1 42 4 0 1 7r 5 0 1 bg 6 0 1 f5 7 0 1 iu 8 0 1 mj a 0 1 bg b 0 1 f5 c 0 1 iu d 0 1 mj e 0 1 q8 f 0 4 f9 ix ml tn g 0 6 d 7r ix ml q9 tx h 0 4 7r ix ml tn i 0 1 d j 0 1 42 k 0 1 7r l 0 1 bg m 0 1 f5 n 0 1 iu o 0 1 mj q 0 1 d r 0 1 42 s 0 1 7r t 0 1 bg u 0 1 f5 v 0 1 iu w 0 1 mj 10 0 1 d 11 0 1 42 12 0 1 7r 13 0 1 bg 14 0 1 f5 15 0 1 iu 16 0 1 mj 18 0 1 7r 19 0 1 bg 1a 0 1 f5 1b 0 1 iu 1c 0 1 mj 1d 0 1 q8 1e 0 3 f9 ix ml 1f 0 1 d 1g 0 1 42 1h 0 1 7r 1i 0 1 bg 1j 0 1 f5 1k 0 1 iu 1l 0 1 mj 1n 0 1 42 1o 0 1 7r 1p 0 1 bg 1q 0 1 f5 1r 0 1 iu 1s 0 1 mj 1t 0 1 q8 1u 0 6 d bl @5f,4 1v 0 1 42 1w 0 1 7r 1x 0 1 bg 1y 0 1 f5 1z 0 1 iu 20 0 1 mj 21 0 1 q8 22 @11,8 23 0 1 42 24 0 1 7r 25 0 1 bg 26 0 1 f5 27 0 1 iu 28 0 1 mj 29 0 1 q8 2a @22,8 2b 0 1 d 2d 0 1 bg 2e 0 1 f5 2f 0 1 iu 2g 0 1 mj 2h 0 1 q8 2j 0 5 42 @8d,4 2k 0 1 d 2l 0 1 42 2n 0 1 bg 2o 0 1 f5 2p 0 1 iu 2q 0 1 mj 2t 0 1 d 2u 0 1 7r 2v 0 1 bg 2w 0 1 f5 2x 0 1 iu 2y 0 1 mj 2z 0 1 q8 31 @1o,7 32 0 1 d 33 0 1 42 34 0 1 7r 35 0 1 bg 36 0 1 f5 37 0 1 iu 38 0 1 mj 3c 0 1 7r 3d 0 1 f5 3e 0 1 iu 3f 0 1 mj 3g 0 1 q8 3h @bk,6 3i 0 3 bg ml tn 3j @6,4 q9"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block005.certified)
private theorem ok : specs.all (audit Port10.Block005.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block005.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block005

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block006
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨490, "38 0 0 1 d 2 0 1 bg 3 0 1 f5 4 0 1 iu 5 0 1 mj 6 0 1 q8 7 0 1 tn 8 0 1 d a 0 1 bg b 0 1 f5 c 0 1 iu d 0 1 mj e 0 1 q8 f 0 1 tn g 0 1 d i 0 1 bg j 0 1 f5 k 0 1 iu l 0 1 mj m 0 1 q8 n 0 1 tn o 0 1 d p 0 1 7r q 0 1 bg r 0 1 f5 s 0 1 iu t 0 1 mj u 0 1 q8 v 0 4 42 f9 ix ml w 0 1 d y 0 1 bg z 0 1 f5 10 0 1 iu 11 0 1 mj 12 0 1 q8 13 0 1 tn 14 0 1 d 16 0 1 bg 17 0 1 f5 18 0 1 iu 19 0 1 mj 1a 0 1 q8 1b 0 1 tn 1c 0 1 d 1d 0 1 7r 1e 0 1 bg 1f 0 1 f5 1g 0 1 iu 1h 0 1 mj 1i 0 1 q8 1j @2j,6 1k 0 1 d 1l 0 1 7r 1m 0 1 bg 1n 0 1 f5 1o 0 1 iu 1p 0 1 mj 1q 0 1 q8 1r @3i,6 1s 0 1 7r 1t 0 1 bg 1u 0 1 f5 1v 0 1 iu 1w 0 1 mj 1x 0 1 q8 1y 0 4 f9 ix ml tn 1z 0 1 7r 20 0 1 bg 21 0 1 f5 22 0 1 iu 23 0 1 mj 24 0 1 q8 25 5oa 5 f9 ix ml q9 tx 26 @13,6 27 0 1 d 28 0 1 7r 29 0 1 bg 2a 0 1 f5 2b 0 1 iu 2c 0 1 mj 2d 0 1 q8 2e @6f,6 2f 0 1 d 2h 0 1 bg 2i 0 1 f5 2j 0 1 iu 2k 0 1 mj 2l 0 1 q8 2m 0 1 tn 2n 0 1 d 2o 0 1 42 2p 0 1 7r 2q 0 1 bg 2r 0 1 f5 2s 0 1 iu 2t 0 1 mj 2x 0 1 d 2y 0 1 7r 2z 0 1 bg 30 0 1 f5 31 0 1 iu 32 0 1 mj 33 0 1 q8 34 @8y,6 35 0 1 d 36 0 1 42 37 0 1 7r 38 0 1 bg 39 0 1 f5 3a 0 1 iu 3b 0 1 mj 3f 0 1 d 3g 0 1 7r 3h 0 1 bg 3i 0 1 iu 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block006.certified)
private theorem ok : specs.all (audit Port10.Block006.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block006.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block006

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block007
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨519, "3a 0 0 1 q8 1 0 5 42 f9 ix ml tn 2 0 2 f5 tn 3 0 2 f5 q9 4 0 1 d 6 0 1 bg 7 0 1 f5 8 0 1 iu 9 0 1 mj a 0 1 q8 b 0 1 tn c 0 1 d e 0 1 bg f 0 1 f5 g 0 1 iu h 0 1 mj i 0 1 q8 j 0 1 tn k 0 1 d l 0 1 7r m 0 1 bg n 0 1 f5 o 0 1 iu p 0 1 mj q 0 1 q8 r 0 4 @2u,4 s 0 1 d u 0 1 bg v 0 1 f5 w 0 1 iu x 0 1 mj y 0 1 q8 z 0 1 tn 10 0 1 7r 11 0 1 bg 12 0 1 f5 13 0 1 iu 14 0 1 mj 15 0 1 q8 16 0 4 @4g,4 17 0 1 bg 18 0 1 f5 19 0 1 iu 1a 0 1 mj 1b 0 1 q8 1c 5oa 5 f9 ix ml q9 tx 1d 0 5 bl @5g,4 1e 0 4 7r ix ml tn 1f @5v,7 1g @f,5 q9 1h 0 1 d 1i 0 1 42 1j 0 1 7r 1k 0 1 bg 1l 0 1 f5 1m 0 1 iu 1n 0 1 mj 1p 0 1 d 1q 0 1 42 1r 0 1 7r 1s 0 1 bg 1t 0 1 f5 1u 0 1 iu 1v 0 1 mj 1y 0 1 d 1z 0 1 42 20 0 1 7r 21 0 1 bg 22 0 1 f5 23 0 1 iu 24 0 1 mj 27 0 1 d 28 0 1 7r 29 0 1 bg 2a 0 1 f5 2b 0 1 mj 2c 0 1 q8 2d 0 1 iu 2e @9e,7 2f 0 1 d 2g 0 1 7r 2h 0 1 bg 2i 0 1 f5 2j 0 1 iu 2k 0 1 mj 2l 0 1 q8 2m @7k,6 2n 0 1 d 2o 0 1 7r 2p 0 1 bg 2q 0 1 f5 2r 0 1 iu 2s 0 1 mj 2t 0 1 q8 2u @8j,6 2v 0 1 7r 2w 0 1 bg 2x 0 1 f5 2y 0 1 mj 2z 0 1 q8 30 @7n,5 q9 31 @7u,6 32 0 1 iu 33 0 1 d 34 0 1 42 35 0 1 7r 36 0 1 bg 37 0 1 f5 38 0 1 iu 39 0 1 mj 3b 0 1 d 3c 0 1 42 3d 0 1 7r 3e 0 1 bg 3f 0 1 f5 3h 0 1 q8 3i 0 1 tn 3j 0 1 d"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block007.certified)
private theorem ok : specs.all (audit Port10.Block007.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block007.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block007
