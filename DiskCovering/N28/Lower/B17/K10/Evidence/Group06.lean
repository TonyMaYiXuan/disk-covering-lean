module

public import DiskCovering.N28.Lower.B17.K10.Evidence
public import DiskCovering.N28.Lower.B17.Port10.Group08
public import DiskCovering.N28.Lower.B17.Port10.Group09
meta import DiskCovering.N28.Lower.B17.K10.Evidence
meta import DiskCovering.N28.Lower.B17.Port10.Group08
meta import DiskCovering.N28.Lower.B17.Port10.Group09

@[expose] public section
namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block048
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨725, "3j 0 0 1 mj 1 0 1 q8 2 0 2 f5 tn 3 0 4 7r ix ml tn 4 0 3 bg ml tn 5 @d,5 q9 6 0 4 f9 ix ml q9 7 @7,5 tn 8 0 1 iu 9 0 2 f5 q9 a @10,4 q9 b 0 1 iu c 0 1 mj d 0 1 q8 e 0 1 tn f @r,4 g @1l,6 h 0 6 42 @1m,4 ua i @17,5 j 0 1 d k 0 1 42 l 0 1 7r m 0 1 bg n 0 1 f5 o 0 1 iu p 0 1 mj q 0 1 q8 s 0 1 42 t 0 1 7r u 0 1 mj v 0 1 q8 w 0 6 d bl @37,4 x 0 6 l 49 bg iu tx uj y @47,5 z @4p,4 10 @3i,5 11 0 2 iu tn 12 0 3 d iu tx 13 @44,4 14 0 2 iu ua 15 0 1 q8 16 0 5 l f5 q9 tx uj 17 0 5 @1v,5 18 0 3 d f5 tn 19 0 3 42 f9 tn 1a 0 1 mj 1b 0 3 42 f5 tn 1c 0 4 49 7x f5 tn 1d 0 4 d f5 q9 tx 1e @6n,6 1f @6n,6 1g 0 1 iu 1h 0 3 f5 q9 ua 1i 0 2 7r tn 1j 0 2 bg tn 1k @1i,4 q9 1l @6x,5 1m 0 1 iu 1n @2u,7 1o 0 2 bg q8 1p 0 4 42 f9 ix q8 1q 0 1 tn 1r 0 1 mj 1s 0 4 bl f9 ix q8 1t @2k,6 1u @97,6 1v @97,6 1w 0 2 f5 q8 1x @2l,5 1y @2b,5 1z @98,5 20 0 3 7r ix q8 21 0 1 bg 22 0 1 iu 23 0 1 q8 24 @3f,4 25 0 2 42 mj 26 @57,5 27 @7e,4 7x f5 mj uj 28 0 3 7x mj ua 29 0 2 d mj 2a @c8,4 2b @b6,4 2c 0 3 ix ml q9 2d 0 3 bl f9 tn 2e 0 2 7r mj 2f 0 1 iu 2g 0 1 q8 2h @7i,7 2i 0 5 l 49 7x mj uj 2j @2a,4 2k @y,4 2l 0 2 bg mj 2m 0 1 tn 2n @78,6 2o @dv,6 2p @2n,5 2q @e1,6 2r @7a,5 2s @70,5 2t @dx,5 2u @3c,4 2v @9v,7 2w @fs,4 2x 5oa 7 49 7x @bx,5 2y 0 2 bl q8 2z @cb,8 30 @7u,4 31 @3b,4 iu tx uj 32 @by,4 33 @as,5 34 0 1 mj 35 @h8,6 36 0 2 42 q8 37 @ar,6 38 @cg,4 39 @hj,6 3a 0 5 @fy,5 3b @8d,4 3c @dg,5 3d 5oa @cu,5 q9 3e @bc,5 3f @b7,4 3g 0 2 7r q8 3h 0 2 42 iu 3i @bh,5 3j @ie,5"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block048.certified)
private theorem ok : specs.all (audit Port10.Block048.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block048.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block048

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block049
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨757, "3k 0 0 2 7r iu 1 0 1 mj 2 0 5 l f5 q9 tx uj 3 0 2 f5 tn 4 0 5 7x bl f9 ix q8 5 0 3 d bl q8 6 0 2 bg q8 7 0 2 ml tn 8 0 2 42 q8 9 0 4 d f5 q9 tx a 0 2 f5 q8 b 0 3 ix ml q9 c 0 1 iu d 0 3 f5 q9 ua e 0 2 7r q8 f 0 3 42 f5 q9 g 0 3 bg ml q9 h @2f,7 i @2f,4 j 0 5 7r ix ml q9 ua k @8,6 tx l 0 5 bl f9 ix ml tn m 0 3 42 f9 tn n 0 1 mj o 0 4 7r ix ml tn p @2r,6 q 0 5 42 f9 ix ml q9 r 0 1 q8 s 5oa @18,5 q9 t 0 1 iu u @30,5 v 0 2 bg tn w @30,5 x @30,5 y 0 3 bl f9 tn z @5l,7 10 @2d,5 11 @4y,4 12 0 6 @20,5 ua 13 @4a,5 14 0 2 bl q8 15 @3w,7 16 @1y,4 17 @5v,6 18 0 6 d @49,5 19 5oa 7 l @4i,5 uj 1a @6e,4 1b 0 1 mj 1c @79,4 1d 0 2 7r tn 1e 5oa 7 @46,5 tx uj 1f @8c,4 1g @49,7 1h @75,5 1i 0 1 iu 1j @79,4 1k @73,5 1l 0 1 42 1m 0 1 7r 1n 0 1 bg 1o 0 1 f5 1p 0 1 mj 1q 0 1 q8 1r 0 3 bl iu tn 1s 0 6 d @75,5 1t 0 4 d bl iu tx 1u 0 4 7x bl iu ua 1v 0 1 bg 1w 0 1 mj 1x @f,6 1y 0 1 tn 1z @x,6 20 @7z,5 q9 21 @7s,7 22 0 1 q8 23 @7s,7 24 5oa 7 l 49 7x bl iu tx uj 25 0 2 f5 q9 26 0 2 42 iu 27 @d9,4 28 0 1 42 29 0 1 7r 2a 0 1 bg 2b 0 1 mj 2c 0 1 q8 2d @3d,8 2e 0 3 d f5 tn 2f 0 4 7x f5 q9 ua 2g @d5,6 2h 0 2 bl iu 2i 0 4 49 7x f5 tn 2j 0 1 42 2k 0 1 7r 2l 0 1 bg 2m 0 1 iu 2n 0 1 mj 2o @e1,4 2p 0 1 tn 2q @1j,6 2r @eo,6 2s 0 4 @fn,4 2t 0 1 bg 2u 0 1 iu 2v 0 1 q8 2w @8f,4 2x @6d,8 2y @30,5 2z @do,5 30 @g4,6 31 @fe,4 tn 32 0 1 mj 33 0 7 49 7x bh c7 f5 ml tn 34 0 6 l 7r @i2,4 35 @gs,5 36 @gd,5 37 @gu,5 38 1lt @45,5 39 @18,4 bl f5 fh fv tn 3a @j9,7 3b 0 2 f9 tn 3c @je,4 3d 0 1 mj 3e @ip,6 3f @ik,5 3g 0 1 q8 3h 0 1 iu 3i @io,5 3j @ch,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block049.certified)
private theorem ok : specs.all (audit Port10.Block049.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block049.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block049

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block050
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨749, "3k 0 0 2 bg tn 1 0 3 42 f5 q9 2 0 3 bg ml q9 3 0 1 42 4 0 1 7r 5 0 1 bg 6 0 1 iu 7 0 1 mj 8 0 6 d bl f9 ix ml tn 9 0 2 f5 tn a 0 4 7x f5 q9 ua b 0 4 d f5 q9 tx c 0 1 q8 d 0 1 q8 e @r,4 f 0 5 @14,5 g 0 3 42 f9 tn h 0 1 mj i 0 4 7r ix ml q9 j 0 4 f9 ix ml q9 k 0 1 iu l 0 2 f5 q9 m 0 2 7r tn n @3g,4 o @3a,5 p 0 2 42 q8 q 0 1 iu r 0 2 bg q8 s 0 1 mj t 0 3 d bl q8 u 0 2 f5 q8 v 0 1 tn w @1i,4 x 0 2 7r q8 y 0 6 7x bl f9 ix q8 ua z @2j,6 10 0 6 42 @2k,4 ua 11 @5c,5 12 0 1 42 13 0 1 7r 14 0 1 q8 15 @54,8 16 0 6 l 49 7x f5 mj uj 17 0 3 7x mj ua 18 0 2 d mj 19 @5o,4 1a 0 4 bl f9 mj tn 1b @44,4 1c 0 2 bl iu 1d 0 3 f6 fv iu 1e 0 3 qx rh tn 1f 0 4 d bl iu tn 1g @6t,4 1h @3z,5 1i @4e,4 1j 0 5 l 49 iu tx uj 1k @6l,7 1l @6l,5 1m 0 1 mj 1n @5i,4 1o 0 2 iu ua 1p @6v,6 1q 0 3 7x bl q8 1r 1lt 5 49 7x bl iu tn 1s @79,6 1t @5w,4 1u 0 3 d iu tx 1v @7g,4 1w @7g,4 1x @aw,4 1y @68,4 1z 0 2 42 iu 20 @b0,5 21 0 2 7r iu 22 0 2 f9 tn 23 @ah,4 24 0 5 @6y,5 25 @7v,5 26 @8a,4 27 0 4 7x bl iu q8 28 @43,7 29 0 2 iu tn 2a 0 1 mj 2b @9c,4 2c @3u,4 2d @ap,6 2e @ap,6 2f @9c,4 2g @3g,5 2h @aw,4 2i @aw,4 2j @ec,4 2k @9o,4 2l @3g,4 2m @eg,5 2n @3g,4 2o @ds,4 2p @6o,7 2q @d9,7 2r @2t,4 2s @de,5 2t 0 1 mj 2u @fr,4 tn 2v @6u,4 2w @dp,6 2x 0 5 @b6,5 2y 0 5 bg ml q9 tx uj 2z 0 5 d @9,4 30 @6s,5 31 0 1 q8 32 5oa @fc,5 q9 33 @ek,4 34 0 4 bg ml q9 ua 35 @er,4 36 @71,4 37 @6v,4 38 @g3,5 39 @ew,4 3a @a9,4 7x mj uj 3b @74,7 3c @6t,6 3d @g9,4 3e 0 5 @gw,4 ua 3f 0 2 7r mj 3g @cu,6 3h 0 6 42 @3d,5 3i 5oa 7 l 49 @3n,5 3j @7t,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block050.certified)
private theorem ok : specs.all (audit Port10.Block050.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block050.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block050

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block051
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨754, "3k 0 0 5 l 49 iu tx uj 1 0 5 bl f9 ix ml tn 2 0 3 7x mj ua 3 0 2 d mj 4 0 2 iu ua 5 0 3 d bl q8 6 0 3 d iu tx 7 0 2 bg tn 8 0 6 d 7r ix ml q9 tx 9 5oa 7 l @9,5 uj a 0 2 f5 q8 b 0 5 42 f9 ix ml q9 c 0 2 bg q8 d 0 5 d bg ml q9 tx e 0 2 7r tn f 0 2 f5 tn g 5oa @2o,5 q9 h 0 2 bg mj i 0 4 bg ml q9 ua j 0 2 42 mj k 0 2 7r q8 l 0 2 42 iu m 0 2 7r iu n 0 1 42 o 0 1 7r p 0 1 bg q 0 1 f5 r 0 1 mj s 0 1 q8 t 0 4 d bl iu tn u 0 6 d @4o,5 v 0 5 49 7x bl iu tn w @o,5 tx x 0 4 7x bl iu ua y @2z,4 z 5oa 7 49 7x @5p,5 10 @1a,8 11 @5i,5 12 @4b,4 13 0 3 42 f9 tn 14 0 1 mj 15 0 2 42 q8 16 0 3 7x bl q8 17 @5e,4 18 0 3 ix ml q9 19 0 1 iu 1a 0 2 f5 q9 1b @58,4 1c @6r,4 1d @4j,4 1e 0 3 bg ml q9 1f 0 5 l f5 q9 tx uj 1g @1y,5 1h 0 1 q8 1i @8x,4 7x mj uj 1j @3a,9 1k @4k,8 1l 0 3 42 f5 q9 1m 0 2 7r mj 1n @9j,5 1o @9j,4 1p @92,4 1q 0 4 d f5 q9 tx 1r 0 4 @98,4 1s @87,4 1t 0 4 @8w,4 1u @8e,4 1v 0 3 f5 q9 ua 1w @8c,4 1x 0 1 iu 1y 0 6 @5u,4 mj tn 1z @8i,4 20 @3u,5 21 @5k,5 22 0 1 q8 23 @6o,9 24 @7y,8 25 @5d,4 26 0 2 iu tn 27 @dc,7 28 @ct,4 29 @cn,5 2a @cn,4 2b @3e,6 2c @c6,7 2d 0 1 mj 2e @bx,4 2f @bx,4 2g @bx,7 2h @6s,5 2i @bh,4 2j @bh,4 2k 0 1 bg 2l 0 1 iu 2m 0 1 q8 2n @6w,7 2o @da,4 2p @cq,4 2q 0 4 @4k,4 2r @ga,7 2s @6w,4 2t @a6,5 2u @6f,5 tn 2v @6m,6 2w @gz,5 2x @6n,6 2y @a3,4 2z @hb,4 30 0 1 d 31 0 1 bg 32 0 1 iu 33 0 1 mj 34 0 5 42 @a3,4 35 0 1 tn 36 0 1 7r 37 0 1 f5 38 0 1 mj 39 @j6,7 3a @67,4 3b @ba,4 tn 3c @iy,4 3d @8w,6 3e @iz,5 3f 0 1 q8 3g @9d,5 tn 3h @gs,4 3i @ce,5 3j 0 1 7r"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block051.certified)
private theorem ok : specs.all (audit Port10.Block051.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block051.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block051

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block052
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨761, "3h 0 0 1 f5 1 0 1 q8 2 0 5 bl f9 ix ml tn 3 0 1 mj 4 0 5 42 @c,4 5 0 5 bg ml q9 tx uj 6 0 5 d @9,4 7 0 4 f9 ix ml q9 8 0 1 iu 9 0 4 bg ml q9 ua a 0 2 bg tn b 0 1 q8 c 0 5 l f5 q9 tx uj d 0 2 f5 tn e @24,7 f 0 3 42 f9 tn g 0 1 mj h 0 4 d f5 q9 tx i 0 4 7r ix ml q9 j @20,6 k 0 1 iu l 0 3 f5 q9 ua m 0 2 7r tn n @24,4 o 0 3 42 f5 q9 p 0 3 bg ml q9 q @2c,7 r 0 5 7x bl f9 ix q8 s 0 3 d bl q8 t 0 2 bg q8 u 0 1 tn v 0 1 mj w 0 2 42 q8 x @2l,6 y 0 2 f5 q8 z 0 3 ix ml q9 10 0 1 iu 11 @2i,5 12 0 2 7r q8 13 @2d,5 14 @2d,5 15 0 1 iu 16 0 1 q8 17 0 3 42 mj uj 18 @5c,4 19 @3i,4 1a @4s,5 1b 0 6 l 49 7x f5 mj uj 1c 0 2 d mj 1d @5p,4 1e @4i,4 tx 1f 0 3 bl f9 tn 1g 0 3 ml q9 tx 1h 0 2 7r mj 1i 0 2 bg mj 1j @6u,7 1k @6u,4 1l 0 2 bl q8 1m 0 6 d w 7r ix ml tn 1o @4n,4 1p 0 5 l 49 iu tx uj 1q @9p,7 1r 0 2 iu tn 1s @7q,5 1t 0 1 mj 1u 0 7 l 7r ix ml nt pz tn 1v @5k,4 1w @85,6 1x 0 2 iu ua 1y @8a,6 1z @ay,6 q9 20 @64,4 21 0 3 d iu tx 22 5oa @bt,5 q9 23 @8q,5 24 @ap,4 25 @6d,4 26 0 2 42 iu 27 @8v,5 28 @8v,5 29 0 2 7r iu 2a @bc,7 2b 0 2 f9 tn 2c @bh,4 2d @9a,7 2e @9a,5 2f @9a,4 2g @bb,4 q8 ua 2h 0 1 mj 2i 0 4 l 7r ix q8 2j 0 4 d 7r ix q8 2k @9r,4 2l @cc,6 2m @cc,6 2n @ec,6 2o @a5,4 2p 0 1 iu 2q @ch,5 2r @ch,4 2s @el,4 2t @ch,5 2u @ch,5 2v @et,7 2w 5oa 7 @ch,4 ml q9 ua 2x 0 3 qx rh tn 2y @f9,4 2z @8a,8 30 0 5 @et,4 ua 31 @8,6 tx 32 @i2,7 33 0 3 nt pz tn 34 0 4 l 49 7r 88 36 0 1 mj 37 @g5,6 38 0 3 7r 83 8j 39 @7u,7 3a 0 1 q8 3b 5oa 7 d @7o,5 tx 3c 0 1 iu 3d @gj,5 3f 0 3 43 4v 7r 3g @gf,5 3h @gf,5 3i @cj,5 3j @ix,7"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block052.certified)
private theorem ok : specs.all (audit Port10.Block052.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block052.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block052

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block053
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨791, "3j 0 0 3 42 f9 tn 1 0 2 42 q8 2 0 3 42 f5 q9 3 0 5 7r ix ml q9 ua 4 0 2 iu tn 5 0 5 l 49 iu tx uj 6 0 2 iu ua 7 0 3 d bl q8 8 0 3 d iu tx 9 0 2 bg tn a 0 4 d f5 q9 tx b 0 6 d @1f,4 tx c 5oa 7 l @9,5 uj d 0 2 f5 q8 e 0 5 42 f9 ix ml q9 f 0 1 mj g 0 3 7x bl q8 h 0 2 bg q8 i 0 2 7r tn j 0 2 f5 tn k 5oa 5 bl @x,4 l 0 3 f5 q9 ua m 0 2 7r q8 n 0 3 bg ml q9 o 0 2 42 iu p 0 2 7r iu q 0 1 iu r 0 5 l f5 q9 tx uj s 0 @1b,5 tn t 0 3 d f5 tn u @55,5 v 0 1 mj w @54,4 tn x 0 4 49 7x f5 tn y @44,6 z 0 4 @5i,4 10 0 4 @3m,4 11 @2p,5 12 @3d,4 13 @55,4 14 @6i,5 15 @30,5 16 0 4 d bl iu tn 17 @41,4 18 0 2 bl q8 19 @4l,4 1a @6x,7 1b @38,7 1c @87,5 1d 0 1 mj 1e @2i,5 tn 1f @8i,4 1g @4u,4 tn 1h @7x,4 1i @35,6 1j 0 3 bg iu tn 1k @3b,6 1l @7a,4 1m @8g,5 1n 0 2 f5 q9 1o @6a,4 1p @64,4 1q @6f,5 1r @6a,4 1s 0 5 49 7x bl iu tn 1t 0 4 49 bg ml tn 1u @7t,4 1v 0 4 42 bg ml tn 1w 0 2 42 mj 1x @b4,7 1y @bc,6 tx 20 0 2 7x mj 21 @bc,7 22 @7n,7 23 0 2 7r mj 24 @c2,4 25 @cw,5 26 0 2 bg mj 27 0 4 d bg ml tn 28 @4x,6 29 @cj,4 2a @b7,7 2b 0 5 bg @bs,4 2c 0 5 d @9,4 2d @d1,5 2e 0 1 q8 2f @b8,7 2g @4x,4 2h 0 4 bg ml q9 ua 2i @b3,4 2j @b3,4 2k 0 2 d mj 2l @fn,5 2m @fn,4 2n @f4,4 7x mj uj 2o 0 5 7x bl f9 ix q8 2p 0 4 7x bl iu q8 2q @6m,4 2r @g9,7 2s @4c,4 2t 0 4 bl f9 mj tn 2u 0 6 42 @3d,5 2v 5oa 7 l 49 @3n,5 2w @h4,4 2x @h4,7 2y @df,7 2z 0 3 7x mj ua 30 @32,4 31 @hn,4 32 @hn,5 33 @hn,5 34 @hn,4 35 @hg,8 36 @hg,9 37 @hg,4 38 @hg,7 39 @h6,4 3a @66,7 3b @he,4 3c @he,4 3d @he,7 3e @80,4 3f @66,6 3g @9y,4 3h @hp,4 3i @hj,4 3j @hj,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block053.certified)
private theorem ok : specs.all (audit Port10.Block053.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block053.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block053

namespace DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block054
open DiskCovering.N28.Lower.B17.K10.TenEvidence (Info Physical atRow audit physical)
open Exact.Certificate.CompactData
def payload : Payload := ⟨668, "2z 0 0 2 f5 tn 1 0 4 d bg iu tx 2 0 3 d bl q8 3 0 2 bg q8 4 0 5 l 49 iu tx uj 5 0 5 bl f9 ix ml tn 6 0 2 iu tn 7 0 3 42 f9 tn 8 0 1 mj 9 0 2 42 q8 a 0 2 iu ua b 0 4 d bl iu tx c 0 4 7r ix ml q9 d 0 3 7x bl q8 e 0 4 f9 ix ml q9 f 0 2 f5 q8 g 0 2 f5 q9 h 0 2 7r tn i 0 2 bg tn j 0 2 7r q8 k 0 2 42 iu l 0 3 bg ml q9 m 0 2 7r iu n 0 5 l f5 q9 tx uj o 0 3 7r f5 tn p @3f,4 7x mj uj q 5oa 7 49 7x @3h,5 r 0 6 d @3q,5 s 0 2 42 mj t 0 3 d f5 tn u 0 2 7r mj v @41,5 w 0 2 bg mj x 0 3 42 f5 tn y 0 4 49 7x f5 tn z @3y,5 tn 10 0 4 d f5 q9 tx 11 @4c,6 12 0 3 7x mj ua 13 @4c,6 14 0 1 q8 15 0 1 iu 16 0 3 f5 q9 ua 17 @4b,4 18 @1u,4 q9 19 0 6 @3a,4 mj tn 1a @4g,5 1b 0 2 d mj 1c @4g,7 1d @74,5 1e @70,4 1f @4l,7 1g @1h,5 1h @3x,4 1i 0 4 @1k,4 1j 0 6 42 bg ml q9 tx uj 1k 0 6 @5b,4 q8 ua 1l 5oa 7 l 49 @j,5 1m @9a,7 1n @3v,5 1o @2k,4 1p @ac,5 1q @7w,4 1r @4v,6 1s @8n,4 1t @9c,6 1u @1n,4 @1y,5 1v @ba,4 1w 0 5 d @2k,4 1x @9c,4 1y @9y,6 1z @ch,4 20 @5j,5 21 @7d,4 22 0 1 iu 23 0 4 bg ml q9 ua 24 @8f,4 25 @aa,4 26 @9u,7 27 @ci,5 28 @ce,4 29 @9z,7 2a @6v,5 2b @9b,4 2c @5e,6 2d @5e,8 2e @55,9 2f @ef,7 2g @90,5 2h @7p,4 2i @fh,5 2j @d1,4 2k @a0,6 2l @ds,4 2m @eh,6 2n @eh,5 2o @gb,4 2p @51,7 2q @ed,4 2r @ez,6 2s @hi,4 2t @ak,5 2u @ce,4 2v 0 1 iu 2w @51,6 2x @dg,4 2y @fb,4"⟩
def specs := DiskCovering.N28.Lower.B17.K10.TenEvidence.decode payload
def items := specs.filterMap (atRow Port10.Block054.certified)
private theorem ok : specs.all (audit Port10.Block054.certified)=true := by native_decide
theorem paid {s : Info} (hs : s∈items) : Physical s := physical Port10.Block054.certified specs ok hs
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K10.Evidence.TenEvidence.Block054
