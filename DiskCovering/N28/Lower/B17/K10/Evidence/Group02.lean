module

public import DiskCovering.N28.Lower.B17.K10.Evidence
public import DiskCovering.N28.Lower.B17.Port10.Group02
public import DiskCovering.N28.Lower.B17.Port10.Group03
public import DiskCovering.N28.Lower.B17.Port10.Group04
meta import DiskCovering.N28.Lower.B17.K10.Evidence
meta import DiskCovering.N28.Lower.B17.Port10.Group02
meta import DiskCovering.N28.Lower.B17.Port10.Group03
meta import DiskCovering.N28.Lower.B17.Port10.Group04

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block016
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨554, "32 0 0 1 f5 1 0 1 iu 2 0 1 q8 3 0 6 d bl f9 ix ml tn 4 0 3 bl f9 mj 5 0 1 42 6 0 1 f5 7 0 1 iu 8 0 5 d bg ml q9 tx 9 0 2 bg tn a 0 2 7r tn b @19,8 c 0 6 d 7r ix ml q9 tx d 0 1 mj e 0 1 q8 f 0 1 42 g 0 1 7r h 0 1 bg i 0 1 f5 j 0 1 iu k 0 1 q8 l @2e,5 m @2k,4 tn n 0 1 42 o 0 1 7r p 0 1 bg q 0 1 f5 r 0 1 iu t 0 1 q8 v 0 a d p 17 @3p,4 nt pz tn w 0 1 42 x 0 1 7r y 0 1 bg z 0 1 f5 10 0 1 iu 12 0 1 tn 14 0 5 @4o,4 q8 15 0 1 42 16 0 1 7r 17 0 1 bg 18 0 1 f5 19 0 1 iu 1a 0 1 mj 1b 0 1 q8 1c @5o,8 1d 0 1 42 1e 0 1 7r 1f 0 1 bg 1g 0 1 f5 1h 0 1 iu 1i 0 1 mj 1j 0 4 @6l,4 1k 0 1 42 1l 0 1 7r 1m 0 1 bg 1n 0 1 f5 1o 0 1 iu 1p 0 1 mj 1s @3t,c 1t 0 1 42 1u 0 1 iu 1v 0 1 mj 1w 0 1 q8 1x @89,8 1y 0 2 f5 tn 1z 0 2 f5 q9 20 0 4 @79,4 21 @7,5 tn 24 0 1 f5 25 0 1 iu 26 0 1 mj 27 0 1 q8 28 0 1 tn 2a 0 a d 7r 83 8j @8a,4 ub v5 2d 0 1 f5 2e 0 1 iu 2f 0 1 mj 2g 0 1 q8 2h 0 1 tn 2j @x,c 2m 0 1 f5 2n 0 1 iu 2o 0 1 mj 2p 0 1 q8 2q 0 1 tn 2r @2s,6 2u 0 1 iu 2v 0 1 mj 2w 0 1 q8 2x 0 1 tn 2y @3k,4 2z @3k,6 30 0 1 42 31 0 1 iu 32 0 1 mj 33 0 1 q8 34 0 4 d ml q9 tx 35 @d6,8 36 0 3 bg ml tn 37 @53,4 38 @53,4 39 @4w,6 3b 0 1 bg 3c 0 1 f5 3d 0 1 iu 3e 0 1 mj 3f 0 1 q8 3g 0 1 tn 3h @5y,6 3j 0 1 bg"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block016.certified)
private theorem ok : specs.all (audit Port10.Block016.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block016.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block016

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block017
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨635, "3d 0 0 1 f5 1 0 1 iu 2 0 1 mj 3 0 1 q8 4 0 1 tn 5 0 4 7r ix ml q9 6 0 1 42 7 0 1 bg 8 0 1 f5 9 0 1 iu a 0 1 mj b 0 1 q8 c 0 3 ix ml tn d @11,6 e 0 1 42 f 0 1 bg g 0 1 iu h 0 1 mj i 0 1 q8 j @x,5 k 0 2 f5 tn l 0 3 f5 q9 tx m @29,6 o 0 1 bg p 0 1 iu q 0 1 mj r 0 1 q8 s 0 1 tn t 0 2 f5 q9 u @35,6 v 0 1 d w 0 1 42 x 0 1 bg y 0 1 f5 z 0 1 iu 10 0 1 mj 11 0 1 q8 13 @44,5 tn 15 0 1 bg 16 0 1 f5 17 0 1 iu 18 0 1 q8 19 0 1 mj 1a 0 1 tn 1b @4z,6 1c 0 1 42 1d 0 1 bg 1e 0 1 f5 1f 0 1 iu 1g 0 1 mj 1h 0 1 q8 1i 0 6 d w @1s,4 1j 0 6 d bl f9 ix ml tn 1k 0 7 l 7r ix ml nt pz tn 1l @6m,6 1n 0 1 42 1o 0 1 bg 1p 0 1 f5 1q 0 1 iu 1r 0 1 mj 1s @6i,5 1t 0 3 7r ix q8 1u @7p,6 1v 0 4 bl f9 ix q8 1w 0 1 42 1x 0 1 bg 1y 0 1 f5 1z 0 1 iu 20 0 1 mj 21 0 1 q8 22 @2x,8 23 @2x,8 24 0 6 d @9a,4 tx 25 @36,9 26 0 7 @9s,4 qx rh tn 27 1lt @5y,5 28 0 1 iu 29 0 1 mj 2a 5oa 5 f9 @17,4 2b @8r,4 2c @50,8 2d @11,6 2e 0 5 @56,5 2f @56,9 2g 0 5 42 @5o,4 2h 0 3 bg ml tn 2i 0 4 bg ml q9 tx 2j @34,8 2k 5oa @6a,5 q9 tx uj 2l 0 1 q8 2m @38,9 2n @aa,4 2p 0 1 bg 2q 0 1 f5 2r 0 1 iu 2s 0 1 q8 2t 0 1 mj 2u 0 1 tn 2v @e3,6 2x 0 1 bg 2y 0 1 f5 2z 0 1 mj 30 0 1 q8 31 0 1 iu 32 0 1 tn 33 @dx,6 35 0 1 bg 36 0 1 iu 37 0 1 mj 38 0 1 q8 39 0 1 tn 3a @cp,4 3b @dl,6 3c 0 1 42 3d 0 1 bg 3e 0 1 f5 3f 0 1 iu 3g 0 1 mj 3h 0 1 q8 3i @fu,5 3j @dq,6"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block017.certified)
private theorem ok : specs.all (audit Port10.Block017.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block017.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block017

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block018
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨545, "36 0 0 1 42 1 0 1 mj 2 0 1 q8 4 0 4 d ml q9 tx 5 0 1 tn 6 0 2 iu tx 7 0 1 d 8 0 1 42 9 0 1 7r a 0 1 bg c 0 1 iu f 0 1 tn h 0 1 42 i 0 1 7r j 0 1 bg l 0 1 iu m 0 1 mj n 0 1 q8 o 0 1 tn r 0 1 bg t 0 1 mj u 0 1 q8 v 0 1 iu w 0 1 tn x 0 4 7r ix ml q9 y 0 1 42 z 0 1 bg 10 0 1 mj 11 0 1 q8 12 0 3 ix ml tn 13 0 1 iu 14 0 2 f5 tn 15 0 2 f5 q9 16 @17,6 18 0 1 7r 19 0 1 bg 1a 0 1 f5 1b 0 1 iu 1c 0 1 mj 1d 0 1 q8 1e 0 1 tn 1g 0 1 bg 1h 0 1 f5 1i 0 1 iu 1j 0 1 q8 1k 0 1 mj 1l 0 1 tn 1m @2u,6 1n 0 1 42 1o 0 1 bg 1p 0 1 f5 1q 0 1 mj 1r 0 1 q8 1s 0 6 d bl f9 ix ml tn 1t 0 1 iu 1u @3y,6 1v @45,5 tn 1w 0 1 42 1x 0 1 bg 1y 0 1 f5 1z 0 1 mj 20 0 1 iu 21 0 3 d bl q8 22 0 1 tn 23 0 2 7r q8 24 @5b,6 25 0 1 42 26 0 1 bg 27 0 1 f5 28 0 1 iu 29 0 1 mj 2a 0 1 q8 2b @2l,8 2c 0 6 d @6g,4 tx 2d @2j,6 2e 0 1 f5 2f 5oa 5 f9 @j,4 2g 0 5 @3l,5 2h 0 2 iu tn 2i 0 3 42 f9 tn 2j 0 1 mj 2k @3p,6 2l @a6,4 2m 0 4 bg ml q9 tx 2n @1y,8 2o 5oa 7 l @27,5 uj 2p 0 1 q8 2q 0 2 bg tn 2r 0 1 42 2s 0 1 bg 2t 0 1 f5 2u 0 1 mj 2v 0 1 tn 2w @9p,6 2x 0 1 42 2y 0 1 bg 2z 0 1 f5 30 0 1 mj 31 0 1 q8 32 0 1 tn 33 0 4 d bl iu tx 34 @9k,6 35 0 2 7r iu 36 0 1 42 37 0 1 7r 39 0 1 q8 3b 0 2 d tx 3c 0 1 tn 3d 0 1 mj 3e 0 1 42 3f 0 1 7r 3g 0 1 bg 3h 0 1 f5 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block018.certified)
private theorem ok : specs.all (audit Port10.Block018.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block018.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block018

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block019
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨534, "36 0 0 1 q8 1 0 1 tn 3 0 1 42 4 0 1 7r 5 0 1 bg 6 0 1 f5 8 0 1 q8 9 0 3 bl f9 mj a @6,4 tn b 0 1 42 c 0 1 bg d 0 1 f5 e 0 1 q8 f 0 2 7r tn g 0 6 d bl f9 ix ml tn h 0 1 iu i 0 1 mj j 0 4 7r ix ml q9 k 0 1 42 l 0 1 7r m 0 1 bg n 0 1 f5 o 0 1 iu p 0 1 mj q 0 4 @1c,4 r 0 1 42 s 0 1 bg t 0 1 f5 u 0 1 iu v 0 1 q8 w @28,4 x @28,8 y 0 1 mj z @24,6 10 0 1 bg 11 0 1 f5 12 0 2 f9 mj 13 0 5 @34,5 14 0 2 7r mj 15 0 2 iu tn 16 0 3 42 f9 tn 17 0 2 iu tx 18 0 1 q8 19 @47,4 1a 0 4 ix ml q9 tx 1b 0 1 42 1c 0 1 7r 1d 0 1 bg 1e 0 1 f5 1f 0 1 iu 1h 0 3 d bl f9 1i 0 1 42 1j 0 1 7r 1k 0 1 bg 1l 0 1 f5 1m 0 1 iu 1o @6l,4 ix 1p 0 1 42 1q 0 1 bg 1r 0 1 f5 1s 0 1 iu 1t @6f,4 1u @6f,8 1v 0 1 mj 1w 0 2 ix q8 1x @6g,6 1y 0 1 bg 1z 0 1 f5 20 @7h,4 21 0 2 42 q8 22 @7m,8 23 0 6 d @7f,4 tx 24 @4h,5 25 0 1 mj 26 0 2 7r q8 27 @4q,4 28 @56,4 29 0 2 bl q8 2a 0 1 42 2b 0 1 7r 2c 0 1 bg 2d 0 1 f5 2e 0 1 iu 2f @af,5 2g @af,5 2i 0 1 7r 2k 0 1 iu 2l 0 1 mj 2m 0 1 q8 2n 0 1 tn 2o 0 3 bg ml q9 2q 0 1 7r 2r 0 1 bg 2s 0 1 f5 2t 0 1 iu 2u 0 1 mj 2v 0 1 q8 2w 0 1 tn 2z 0 1 7r 30 0 1 bg 31 0 1 f5 32 0 1 iu 33 0 1 mj 34 0 1 q8 35 0 1 tn 37 0 1 d 38 0 1 42 3a 0 1 bg 3b 0 1 f5 3c 0 1 iu 3d 0 1 mj 3h 0 1 f5 3i 0 1 iu 3j 0 1 mj"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block019.certified)
private theorem ok : specs.all (audit Port10.Block019.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block019.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block019

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block020
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨521, "33 0 0 1 q8 1 0 5 bl f9 ix ml tn 2 0 5 42 @8,4 3 0 3 bg ml tn 4 0 4 bg ml q9 tx 5 0 4 f9 ix ml q9 6 0 1 f5 7 0 1 iu 8 0 1 mj 9 0 1 q8 a 0 2 ml tn b @15,4 q9 c 0 1 d d 0 1 42 f 0 1 bg g 0 1 f5 h 0 1 iu i 0 1 mj l 0 1 f5 m 0 1 iu n 0 1 mj o 0 1 q8 p @1a,5 q @1l,4 r 0 1 d s 0 1 bg t 0 1 f5 u 0 1 iu v 0 1 mj w 0 1 q8 y 0 3 ix ml tn z 0 1 d 10 0 1 42 12 0 1 bg 13 0 1 f5 14 0 1 iu 15 0 1 mj 18 0 1 d 19 0 1 f5 1a 0 1 iu 1b 0 1 mj 1c 0 1 q8 1e 0 6 42 @4n,4 uj 1f @41,4 1g 0 1 d 1h 0 1 42 1i 0 1 bg 1j 0 1 f5 1k 0 1 iu 1l 0 1 mj 1o 0 1 d 1p 0 1 42 1r 0 1 bg 1s 0 1 f5 1t 0 1 iu 1u 0 1 mj 1x 0 1 f5 1y 0 1 iu 1z 0 1 mj 20 0 1 q8 21 @6s,6 22 @6s,5 tn 23 @7c,5 24 0 1 f5 25 0 1 iu 26 0 1 mj 27 0 1 q8 28 @7s,6 29 @4r,5 2a @8b,5 2b 0 1 d 2c 0 1 42 2d 0 1 7r 2e 0 1 bg 2f 0 1 f5 2g 0 1 iu 2h 0 1 mj 2k 0 1 iu 2l 0 1 mj 2m 0 1 q8 2n 0 2 f5 tn 2o @a6,7 2p 0 4 7r ix ml tn 2q @ad,7 2r @ad,5 2s 0 2 f5 q9 2t @9j,5 2u 0 4 ix ml q9 tx 2v 0 1 f5 2w 0 1 iu 2x 0 1 mj 2y 0 1 q8 2z @83,4 q9 30 @an,4 31 @an,5 32 0 1 d 33 0 1 42 34 0 1 7r 35 0 1 bg 36 0 1 f5 37 0 1 iu 38 0 1 mj 3b 0 1 f5 3c 0 1 iu 3d 0 1 mj 3e 0 1 q8 3f @c6,4 3g @3d,5 q9 3h @cd,5 3i 0 1 d 3j 0 1 42"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block020.certified)
private theorem ok : specs.all (audit Port10.Block020.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block020.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block020

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block021
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨532, "34 0 0 1 bg 1 0 1 f5 2 0 1 iu 3 0 1 mj 4 0 1 q8 5 0 3 7r ix ml 6 0 1 d 7 0 1 42 8 0 1 7r 9 0 1 bg a 0 1 f5 b 0 1 iu c 0 1 mj g 0 1 d h 0 1 42 i 0 1 7r j 0 1 bg k 0 1 f5 l 0 1 iu m 0 1 mj p 0 1 f5 q 0 1 iu r 0 1 mj s 0 1 q8 t 0 2 ml tn u 0 3 ml q9 tx v 0 1 42 w 0 1 iu x 0 1 mj y 0 1 q8 z 0 3 ix ml tn 10 0 4 d ml q9 tx 11 0 4 d f5 q9 tx 12 0 3 bg ml tn 13 0 2 f5 tn 14 0 6 l 7r f5 q9 tx uj 15 0 1 d 16 0 1 42 17 0 1 7r 18 0 1 bg 1a 0 1 mj 1b 0 1 q8 1c 0 1 tn 1d 0 1 d 1e 0 1 42 1f 0 1 7r 1g 0 1 bg 1h 0 1 f5 1i 0 1 iu 1j 0 1 mj 1m 0 1 42 1n 0 1 iu 1o 0 1 mj 1p 0 1 q8 1q 0 6 d bl f9 ix ml tn 1r @30,6 1s @30,5 1t @30,4 1u @30,8 1v 0 2 ml q9 1w 0 4 7r ix ml tn 1y 0 1 7r 1z 0 1 bg 20 0 1 iu 21 0 1 mj 22 0 1 q8 23 0 1 tn 24 0 2 f5 q9 25 0 1 42 26 0 1 iu 27 0 1 mj 28 0 1 q8 29 @5j,6 2a @2s,8 2b @5l,5 2c @5l,4 2d @1c,4 2e @2c,6 2f 0 1 iu 2g 0 1 mj 2h 0 1 q8 2i 0 5 l @68,4 2j @6m,4 2k @38,6 2l @74,5 2m @7h,6 2n 0 4 @4v,4 2o 0 3 42 f5 q9 2p @7u,4 q9 2q 0 4 ix ml q9 tx 2r 0 1 d 2s 0 1 42 2t 0 1 7r 2u 0 1 bg 2v 0 1 f5 2w 0 1 iu 2x 0 1 mj 31 0 1 d 32 0 1 42 33 0 1 7r 34 0 1 bg 35 0 1 f5 36 0 1 iu 37 0 1 mj 3b 0 1 d 3c 0 1 42 3d 0 1 7r 3e 0 1 f5 3f 0 1 iu 3g 0 1 mj 3h 0 1 q8 3j 0 4 49 bg ml tn"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block021.certified)
private theorem ok : specs.all (audit Port10.Block021.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block021.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block021

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block022
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨684, "3g 0 0 1 mj 1 0 1 q8 2 5oa 5 f9 ix ml q9 tx 3 0 2 f5 tn 4 0 5 7r @d,4 5 0 4 7r ix ml tn 6 0 3 bg ml tn 7 0 4 bg ml q9 tx 8 0 4 f9 ix ml tn 9 0 1 iu a 0 2 f5 q9 b 0 1 f5 c 0 1 iu d 0 1 mj e 0 6 42 @10,4 uj f 0 5 d @19,4 g 0 6 d @22,5 h 0 2 ml tn i 0 1 q8 j 0 1 7r k 0 1 f5 l 0 1 iu m 0 1 mj n 0 1 q8 o @2b,6 p @2v,5 q @31,4 q9 r 0 1 f5 s 0 1 iu t 0 1 q8 u @1x,8 v 0 1 mj w 0 1 tn x @z,5 y 0 1 7r z 0 1 f5 10 0 1 mj 11 0 1 q8 12 @49,6 13 0 2 42 iu 14 0 6 l 49 bg iu tx uj 15 @57,5 16 0 2 iu tn 17 0 3 d iu tx 18 @2n,5 1a 0 1 7r 1b 0 1 f5 1c 0 1 mj 1d 0 1 q8 1e 0 1 iu 1f 0 1 tn 1g @3h,5 1h 0 1 7r 1i 0 1 f5 1j 0 1 mj 1k 0 1 q8 1l @6r,6 1m @2i,4 1n @2i,8 1o @7p,5 1p @2i,4 1q @2i,5 1r @55,5 1s 0 1 f5 1t 0 1 mj 1u 0 1 q8 1v 0 4 42 iu tx uj 1w @9n,7 1x 0 3 ix ml tn 1y @9o,7 1z 0 5 l 49 iu tx uj 20 @4c,4 21 @6z,5 22 @4i,5 23 @75,5 24 0 2 7r iu 25 0 1 d 26 0 1 42 27 0 1 7r 2a 0 a 49 7x bl f9 iv jj mj qx rh tn 2b 0 1 d 2c 0 1 42 2d 0 1 7r 2e 0 1 bg 2f 0 1 f5 2g 0 1 iu 2h 0 1 mj 2j 0 5 l f5 q9 tx uj 2k @cq,4 2l 0 5 bl @bz,4 2m @76,4 2n 0 3 42 f9 tn 2o 0 1 mj 2p 0 5 42 @10,4 2q 0 2 iu tx 2r 0 4 d f5 q9 tx 2s 0 5 @cc,5 2t @cc,7 2u 0 1 q8 2v 0 2 7r tn 2w 0 2 bg tn 2x 0 4 @f3,4 2y 0 1 iu 2z 0 3 bl f9 tn 30 0 4 42 f9 ix q8 31 @fk,4 32 0 2 bg q8 33 @2m,5 34 0 1 mj 35 @fe,6 36 5oa 7 l @4z,4 ix q8 37 0 3 f5 q9 tx 38 0 2 f5 q8 39 @2a,4 3a @2a,4 3b 0 3 7r ix q8 3c @2g,6 3d 0 5 d @16,4 3e 0 1 7r 3f 0 1 f5 3g 0 1 iu 3h 0 1 q8 3i 0 4 d bl f9 mj 3j @3n,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block022.certified)
private theorem ok : specs.all (audit Port10.Block022.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block022.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block022

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block023
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨698, "3f 0 0 6 d bl f9 ix ml tn 1 0 3 42 f9 tn 2 0 4 42 f9 mj uj 3 0 4 bl f9 mj tn 4 0 3 bg ml q9 5 0 2 bg mj 6 0 1 iu 7 0 1 q8 8 0 3 bl f9 tn 9 5oa 5 f9 ix ml q9 tx a 0 5 l 49 7x mj uj b 0 2 f5 tn c 0 5 7r @l,4 d 0 2 7r mj e 0 3 42 mj uj f @2d,5 g @1t,4 h 0 4 bg ml q9 tx i 0 2 f5 q9 j 0 2 7r tn k 0 2 bg tn l 0 2 d mj m 0 1 d n 0 1 42 o 0 1 7r p 0 1 bg q 0 1 f5 r 0 1 iu u 0 4 42 iu tx uj v @2l,4 w 5oa 7 49 7x @4p,5 x 0 2 bl q8 y @53,8 z 0 2 bg q8 10 @3r,4 iu tx uj 11 0 3 7r iu tx 12 0 2 iu tn 13 @5r,5 14 0 1 mj 15 0 2 42 q8 16 @3i,6 17 0 3 f5 q9 tx 18 0 2 f5 q8 19 0 3 d iu tx 1a @3u,4 1b @3u,4 1c 0 2 7r q8 1d 0 4 @5z,4 1e 0 1 mj 1f @5v,4 1g 0 3 d bl q8 1h @2s,4 1i 0 5 @88,5 1j 0 4 7r ix ml tn 1k @2e,4 1l 0 5 42 @8s,4 1m @88,4 tn 1n @6a,6 1o @2s,5 1p @2s,4 1q 0 1 iu 1r @2g,4 1s @88,5 bl q8 1t @2o,6 1u @8f,4 1v @5u,9 1w @as,8 1x @56,4 1y @ax,5 1z 0 1 mj 20 0 2 iu tx 21 @8o,6 22 @56,5 23 0 1 q8 24 @8t,4 25 @8t,4 26 @4u,6 27 @ca,5 28 @b7,7 29 @6n,4 2a @8e,9 2b @dc,8 2c @8n,4 2d @bn,7 2e @83,4 2f @ap,4 2g @7g,4 2h 0 1 mj 2i @95,4 2j 0 5 @bp,4 uj 2k 0 5 d @by,4 2l @bt,4 2m @8l,5 2n @df,4 2o @42,4 2p @8a,4 2q 0 1 7r 2r 0 1 bg 2s 0 1 f5 2t 0 1 iu 2v 0 2 f9 mj 2w @gd,8 2x @gd,5 2y 0 1 42 2z 0 1 7r 30 0 1 bg 31 0 1 f5 33 0 1 q8 34 0 3 bl iu tn 35 @hi,8 36 0 4 d bl iu tx 37 0 1 42 38 0 1 7r 39 0 1 bg 3a 0 1 f5 3c @dg,4 3d 0 2 bl iu 3e 0 2 bl tn 3f 0 1 7r 3g 0 1 bg 3h 0 1 f5 3i 0 1 mj 3j 0 1 q8"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block023.certified)
private theorem ok : specs.all (audit Port10.Block023.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block023.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block023
