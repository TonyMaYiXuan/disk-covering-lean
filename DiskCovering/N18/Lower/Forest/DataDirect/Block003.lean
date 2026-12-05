module

public import DiskCovering.N18.Lower.Forest.DataDirectDomains
meta import DiskCovering.N18.Lower.Forest.DataDirectDomains
public import DiskCovering.N18.Lower.Forest.DataForce.Block004
meta import DiskCovering.N18.Lower.Forest.DataForce.Block004
public import DiskCovering.N18.Lower.Forest.DataForce.Block005
meta import DiskCovering.N18.Lower.Forest.DataForce.Block005
public import DiskCovering.N18.Lower.Forest.DataForce.Block006
meta import DiskCovering.N18.Lower.Forest.DataForce.Block006

@[expose] public section

namespace DiskCovering.N18.Forest.Data
set_option maxRecDepth 1000000

def directData003Payload : CompactData.Payload := ⟨7911, "28 a3 b m 3 0 1 2 3 0 2 c 3 0 b d 3 0 c d 3 2 3 c 3 3 4 g 3 3 c h 3 3 g h 3 4 5 g 3 5 6 e 3 5 e g 3 6 7 f 3 6 e f 3 7 8 f 3 8 9 f 3 9 a d 3 9 d f 3 a b d 3 c d e 3 c e h 3 d e f 3 e g h 4 4 1 0 4 1 6v a4 @2q,p h @2q,5 @2m,4 4 g h @2q,17 g 3 c g @2u,5 @2q,6 6w a6 @2q,x @2m,a 5 g h @2q,1e 6x a8 @2q,15 @2m,c g 3 7 f g 3 8 9 g @86,7 g @86,h d f g 3 3 3 1 3 1 8 ltb uv4 0 5 2 6y 0 6 3 6z a9 @30,19 g 3 6 e g @b2,5 @30,6 @b6,r @30,4 1 0 3 1 70 aa @2q,1h @2m,6 8 f @5q,8 @2q,n @5q,4 a 23y 2et 0 8 4 71 0 9 5 72 ab @30,1l @2w,a 9 f @8q,i e f g @gw,6 73 ac @8g,1d f 3 6 f @2u,g @bg,l @jm,6 74 ad @jm,t g @mc,7 f 3 4 f @jq,4 f 3 6 7 e @mc,7 e 3 8 9 e @mc,7 e @mc,b f 3 c f g 3 f @mc,8 75 af @mc,p @p2,c @2q,4 @p6,4 @2q,10 h @ds,5 @p2,9 76 ah @mc,x @2m,6 @p6,6 @5g,10 @p2,6 @aw,9 77 ak @5g,t g @p2,5 @2m,8 5 f @p2,4 @86,1b 78 am @aw,11 @2q,1n 79 an @m2,11 @5c,4 @ui,8 @dm,12 c @zy,8 7a ap @86,29 g @re,5 @gc,9 7b aq @ls,x @di,a @5k,4 @dm,1d 7c as @aw,29 @5g,f 7d at @aw,29 @j2,f 7e av @dm,29 @oi,f 7f aw @ls,x @1g6,4 h @g8,d 6 f h @ls,16 7g ax @gc,15 @2q,1j 7h b0 @5g,29 @j2,f 7i b1 @5g,29 @ls,f 7j b2 @aw,t @1r6,c @lo,8 @1g0,4 @lo,4 f 3 8 e @1r6,t 1 1 1 0 1 1 7k b3 @j2,x @1r6,8 @2q,14 @1r6,9 @1iq,6 7l b4 @2q,29 @5g,9 @1lg,6 7m b5 @ls,11 @za,c @5g,1b 7n b6 @2q,29 @5g,f 7o b7 @5g,11 @5c,a 6 g @oe,8 @aw,x @dm,6 7p b8 @2q,19 @r0,8 g 3 8 e @1qm,x @gc,6 7q b9 @2q,1l @1wc,c @222,l @j2,6 7r ba @ls,1h f 3 7 @2q,4 @2cy,u @ls,6 7s bc @ls,1h @2q,11 @27i,6 b 10rt 12kw 0 c 8 7t 0 d 9 7u bd @jc,1h @5q,s @os,f 7v bf @gm,1h @2q,11 @u8,6 7w bg @gm,1d @b2,8 g @dw,12 7x bi @jc,1d g 3 7 e @29y,11 @zo,6 7y bj @2q,1h @2ie,8 @jc,z 7z bn @jc,11 @278,c @21o,6 @jc,6 @1iq,t 5 7 1 0 7 1 80 bq @jc,x @278,g @2q,1b 81 br @5g,11 @2ck,6 @1wc,6 @5g,w @2fe,4 h @278,4 @2qk,6 82 bs @ls,x @1z2,g @2q,10 @1z6,6 @2ta,5 83 bu @ls,11 @278,c @2q,1b 84 bw @86,29 @2ku,9 @u8,c 85 0 d 9 86 bx @30,2d @b6,7 @x8,a 87 0 d 9 88 by @bg,29 @252,9 @1m0,6 89 bz @e6,29 @8q,b @1m0,4 8a c0 @2q,2d @jm,b 8b c1 @gw,29 @86,b @3fw,a 8c 0 6 3 8d c2 @jw,29 @8g,f 8e c3 @jw,15 @ry,6 @3a2,6 @mm,w @s2,5 @1p0,6 8f c5 @gm,15 @2q,1d @1du,6 8g c6 @b6,11 @ry,a @5g,12 @us,b 8h c8 @dw,11 @2m,a @1x6,8 @2q,z @1ug,6 8i cb @aw,29 @rs,9 @1ug,6 8j cc @aw,29 @ri,f 8k ce @dm,29 @os,f 8l cf @dm,29 @wy,f 8m cg @gc,29 @wy,f 8n ci @gc,29 @12e,9 @25c,6 8o cj @j2,29 @ty,9 @1zm,6 8p cl @gc,19 @tu,a @4fk,6 @ls,o @1m0,5 @1rg,6 8q cm @dm,19 @2q,14 @1ja,b 8r cn @2q,2d @1ga,b 2 maj 4abk 0 a 6 8s 0 b 7 8t cp @dw,15 @u4,e @8g,z @282,6 8u cq @b6,29 @u8,9 @22m,6 8v cr @b6,29 @ri,f 8w ct @gm,1h @2di,4 @3ag,x @282,6 8x cu @2q,29 @2u4,9 @2as,6 8y cv @jc,1h @5g,11 @1da,6 8z cw @2q,29 @5g,9 @1da,6 90 cx @j2,1h @aw,11 @2oe,6 91 d0 @j2,15 @282,c @1fw,6 @3fw,a @ri,l 2 2 1 0 2 1 92 d1 @ls,t @4ng,k @2q,12 f @2q,8 93 d2 @ls,11 @1zc,g @5g,17 94 d5 @86,29 @1da,9 @86,6 95 d6 @aw,29 @1da,9 @aw,6 96 d7 @aw,29 @4sw,9 @dm,6 97 d8 @aw,29 @86,f 98 da @dm,29 @86,f 99"⟩

def directData003Forces : Array RawForce := forceData004 ++ forceData005 ++ forceData006

def directData003Force (i : Nat) : Option RawForce :=
  if i < 200 then none else directData003Forces[i - 200]?

def directData003 := materializeDirects directDomains directData003Force (decodeDirects directData003Payload)

theorem directData003_check : directBlockCheck directData003 80 = true := by native_decide

opaque checkedDirect003 : CheckedDirectBlock 80 :=
  checkedDirectBlock directData003 directData003_check

def records003 : List (Nat × DirectRecord) := checkedDirect003.rows.toList

theorem records003_check : records003.all (fun p => p.2.check) = true :=
  by simpa only [records003, Array.all_toList] using checkedDirect003.checked

theorem records003_length : records003.length = 80 :=
  by simpa only [records003, Array.length_toList] using checkedDirect003.count

def direct00363 : DirectRecord := (checkedDirect003.get ⟨0, by decide⟩).2
theorem direct00363_check : direct00363.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨0, by decide⟩
def direct00364 : DirectRecord := (checkedDirect003.get ⟨1, by decide⟩).2
theorem direct00364_check : direct00364.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨1, by decide⟩
def direct00366 : DirectRecord := (checkedDirect003.get ⟨2, by decide⟩).2
theorem direct00366_check : direct00366.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨2, by decide⟩
def direct00368 : DirectRecord := (checkedDirect003.get ⟨3, by decide⟩).2
theorem direct00368_check : direct00368.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨3, by decide⟩
def direct00369 : DirectRecord := (checkedDirect003.get ⟨4, by decide⟩).2
theorem direct00369_check : direct00369.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨4, by decide⟩
def direct00370 : DirectRecord := (checkedDirect003.get ⟨5, by decide⟩).2
theorem direct00370_check : direct00370.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨5, by decide⟩
def direct00371 : DirectRecord := (checkedDirect003.get ⟨6, by decide⟩).2
theorem direct00371_check : direct00371.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨6, by decide⟩
def direct00372 : DirectRecord := (checkedDirect003.get ⟨7, by decide⟩).2
theorem direct00372_check : direct00372.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨7, by decide⟩
def direct00373 : DirectRecord := (checkedDirect003.get ⟨8, by decide⟩).2
theorem direct00373_check : direct00373.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨8, by decide⟩
def direct00375 : DirectRecord := (checkedDirect003.get ⟨9, by decide⟩).2
theorem direct00375_check : direct00375.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨9, by decide⟩
def direct00377 : DirectRecord := (checkedDirect003.get ⟨10, by decide⟩).2
theorem direct00377_check : direct00377.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨10, by decide⟩
def direct00380 : DirectRecord := (checkedDirect003.get ⟨11, by decide⟩).2
theorem direct00380_check : direct00380.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨11, by decide⟩
def direct00382 : DirectRecord := (checkedDirect003.get ⟨12, by decide⟩).2
theorem direct00382_check : direct00382.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨12, by decide⟩
def direct00383 : DirectRecord := (checkedDirect003.get ⟨13, by decide⟩).2
theorem direct00383_check : direct00383.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨13, by decide⟩
def direct00385 : DirectRecord := (checkedDirect003.get ⟨14, by decide⟩).2
theorem direct00385_check : direct00385.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨14, by decide⟩
def direct00386 : DirectRecord := (checkedDirect003.get ⟨15, by decide⟩).2
theorem direct00386_check : direct00386.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨15, by decide⟩
def direct00388 : DirectRecord := (checkedDirect003.get ⟨16, by decide⟩).2
theorem direct00388_check : direct00388.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨16, by decide⟩
def direct00389 : DirectRecord := (checkedDirect003.get ⟨17, by decide⟩).2
theorem direct00389_check : direct00389.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨17, by decide⟩
def direct00391 : DirectRecord := (checkedDirect003.get ⟨18, by decide⟩).2
theorem direct00391_check : direct00391.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨18, by decide⟩
def direct00392 : DirectRecord := (checkedDirect003.get ⟨19, by decide⟩).2
theorem direct00392_check : direct00392.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨19, by decide⟩
def direct00393 : DirectRecord := (checkedDirect003.get ⟨20, by decide⟩).2
theorem direct00393_check : direct00393.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨20, by decide⟩
def direct00396 : DirectRecord := (checkedDirect003.get ⟨21, by decide⟩).2
theorem direct00396_check : direct00396.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨21, by decide⟩
def direct00397 : DirectRecord := (checkedDirect003.get ⟨22, by decide⟩).2
theorem direct00397_check : direct00397.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨22, by decide⟩
def direct00398 : DirectRecord := (checkedDirect003.get ⟨23, by decide⟩).2
theorem direct00398_check : direct00398.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨23, by decide⟩
def direct00399 : DirectRecord := (checkedDirect003.get ⟨24, by decide⟩).2
theorem direct00399_check : direct00399.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨24, by decide⟩
def direct00400 : DirectRecord := (checkedDirect003.get ⟨25, by decide⟩).2
theorem direct00400_check : direct00400.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨25, by decide⟩
def direct00401 : DirectRecord := (checkedDirect003.get ⟨26, by decide⟩).2
theorem direct00401_check : direct00401.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨26, by decide⟩
def direct00402 : DirectRecord := (checkedDirect003.get ⟨27, by decide⟩).2
theorem direct00402_check : direct00402.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨27, by decide⟩
def direct00403 : DirectRecord := (checkedDirect003.get ⟨28, by decide⟩).2
theorem direct00403_check : direct00403.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨28, by decide⟩
def direct00404 : DirectRecord := (checkedDirect003.get ⟨29, by decide⟩).2
theorem direct00404_check : direct00404.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨29, by decide⟩
def direct00405 : DirectRecord := (checkedDirect003.get ⟨30, by decide⟩).2
theorem direct00405_check : direct00405.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨30, by decide⟩
def direct00406 : DirectRecord := (checkedDirect003.get ⟨31, by decide⟩).2
theorem direct00406_check : direct00406.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨31, by decide⟩
def direct00408 : DirectRecord := (checkedDirect003.get ⟨32, by decide⟩).2
theorem direct00408_check : direct00408.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨32, by decide⟩
def direct00409 : DirectRecord := (checkedDirect003.get ⟨33, by decide⟩).2
theorem direct00409_check : direct00409.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨33, by decide⟩
def direct00411 : DirectRecord := (checkedDirect003.get ⟨34, by decide⟩).2
theorem direct00411_check : direct00411.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨34, by decide⟩
def direct00412 : DirectRecord := (checkedDirect003.get ⟨35, by decide⟩).2
theorem direct00412_check : direct00412.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨35, by decide⟩
def direct00414 : DirectRecord := (checkedDirect003.get ⟨36, by decide⟩).2
theorem direct00414_check : direct00414.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨36, by decide⟩
def direct00415 : DirectRecord := (checkedDirect003.get ⟨37, by decide⟩).2
theorem direct00415_check : direct00415.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨37, by decide⟩
def direct00419 : DirectRecord := (checkedDirect003.get ⟨38, by decide⟩).2
theorem direct00419_check : direct00419.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨38, by decide⟩
def direct00422 : DirectRecord := (checkedDirect003.get ⟨39, by decide⟩).2
theorem direct00422_check : direct00422.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨39, by decide⟩
def direct00423 : DirectRecord := (checkedDirect003.get ⟨40, by decide⟩).2
theorem direct00423_check : direct00423.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨40, by decide⟩
def direct00424 : DirectRecord := (checkedDirect003.get ⟨41, by decide⟩).2
theorem direct00424_check : direct00424.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨41, by decide⟩
def direct00426 : DirectRecord := (checkedDirect003.get ⟨42, by decide⟩).2
theorem direct00426_check : direct00426.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨42, by decide⟩
def direct00428 : DirectRecord := (checkedDirect003.get ⟨43, by decide⟩).2
theorem direct00428_check : direct00428.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨43, by decide⟩
def direct00429 : DirectRecord := (checkedDirect003.get ⟨44, by decide⟩).2
theorem direct00429_check : direct00429.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨44, by decide⟩
def direct00430 : DirectRecord := (checkedDirect003.get ⟨45, by decide⟩).2
theorem direct00430_check : direct00430.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨45, by decide⟩
def direct00431 : DirectRecord := (checkedDirect003.get ⟨46, by decide⟩).2
theorem direct00431_check : direct00431.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨46, by decide⟩
def direct00432 : DirectRecord := (checkedDirect003.get ⟨47, by decide⟩).2
theorem direct00432_check : direct00432.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨47, by decide⟩
def direct00433 : DirectRecord := (checkedDirect003.get ⟨48, by decide⟩).2
theorem direct00433_check : direct00433.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨48, by decide⟩
def direct00434 : DirectRecord := (checkedDirect003.get ⟨49, by decide⟩).2
theorem direct00434_check : direct00434.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨49, by decide⟩
def direct00435 : DirectRecord := (checkedDirect003.get ⟨50, by decide⟩).2
theorem direct00435_check : direct00435.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨50, by decide⟩
def direct00437 : DirectRecord := (checkedDirect003.get ⟨51, by decide⟩).2
theorem direct00437_check : direct00437.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨51, by decide⟩
def direct00438 : DirectRecord := (checkedDirect003.get ⟨52, by decide⟩).2
theorem direct00438_check : direct00438.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨52, by decide⟩
def direct00440 : DirectRecord := (checkedDirect003.get ⟨53, by decide⟩).2
theorem direct00440_check : direct00440.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨53, by decide⟩
def direct00443 : DirectRecord := (checkedDirect003.get ⟨54, by decide⟩).2
theorem direct00443_check : direct00443.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨54, by decide⟩
def direct00444 : DirectRecord := (checkedDirect003.get ⟨55, by decide⟩).2
theorem direct00444_check : direct00444.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨55, by decide⟩
def direct00446 : DirectRecord := (checkedDirect003.get ⟨56, by decide⟩).2
theorem direct00446_check : direct00446.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨56, by decide⟩
def direct00447 : DirectRecord := (checkedDirect003.get ⟨57, by decide⟩).2
theorem direct00447_check : direct00447.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨57, by decide⟩
def direct00448 : DirectRecord := (checkedDirect003.get ⟨58, by decide⟩).2
theorem direct00448_check : direct00448.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨58, by decide⟩
def direct00450 : DirectRecord := (checkedDirect003.get ⟨59, by decide⟩).2
theorem direct00450_check : direct00450.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨59, by decide⟩
def direct00451 : DirectRecord := (checkedDirect003.get ⟨60, by decide⟩).2
theorem direct00451_check : direct00451.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨60, by decide⟩
def direct00453 : DirectRecord := (checkedDirect003.get ⟨61, by decide⟩).2
theorem direct00453_check : direct00453.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨61, by decide⟩
def direct00454 : DirectRecord := (checkedDirect003.get ⟨62, by decide⟩).2
theorem direct00454_check : direct00454.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨62, by decide⟩
def direct00455 : DirectRecord := (checkedDirect003.get ⟨63, by decide⟩).2
theorem direct00455_check : direct00455.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨63, by decide⟩
def direct00457 : DirectRecord := (checkedDirect003.get ⟨64, by decide⟩).2
theorem direct00457_check : direct00457.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨64, by decide⟩
def direct00458 : DirectRecord := (checkedDirect003.get ⟨65, by decide⟩).2
theorem direct00458_check : direct00458.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨65, by decide⟩
def direct00459 : DirectRecord := (checkedDirect003.get ⟨66, by decide⟩).2
theorem direct00459_check : direct00459.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨66, by decide⟩
def direct00461 : DirectRecord := (checkedDirect003.get ⟨67, by decide⟩).2
theorem direct00461_check : direct00461.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨67, by decide⟩
def direct00462 : DirectRecord := (checkedDirect003.get ⟨68, by decide⟩).2
theorem direct00462_check : direct00462.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨68, by decide⟩
def direct00463 : DirectRecord := (checkedDirect003.get ⟨69, by decide⟩).2
theorem direct00463_check : direct00463.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨69, by decide⟩
def direct00464 : DirectRecord := (checkedDirect003.get ⟨70, by decide⟩).2
theorem direct00464_check : direct00464.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨70, by decide⟩
def direct00465 : DirectRecord := (checkedDirect003.get ⟨71, by decide⟩).2
theorem direct00465_check : direct00465.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨71, by decide⟩
def direct00468 : DirectRecord := (checkedDirect003.get ⟨72, by decide⟩).2
theorem direct00468_check : direct00468.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨72, by decide⟩
def direct00469 : DirectRecord := (checkedDirect003.get ⟨73, by decide⟩).2
theorem direct00469_check : direct00469.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨73, by decide⟩
def direct00470 : DirectRecord := (checkedDirect003.get ⟨74, by decide⟩).2
theorem direct00470_check : direct00470.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨74, by decide⟩
def direct00473 : DirectRecord := (checkedDirect003.get ⟨75, by decide⟩).2
theorem direct00473_check : direct00473.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨75, by decide⟩
def direct00474 : DirectRecord := (checkedDirect003.get ⟨76, by decide⟩).2
theorem direct00474_check : direct00474.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨76, by decide⟩
def direct00475 : DirectRecord := (checkedDirect003.get ⟨77, by decide⟩).2
theorem direct00475_check : direct00475.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨77, by decide⟩
def direct00476 : DirectRecord := (checkedDirect003.get ⟨78, by decide⟩).2
theorem direct00476_check : direct00476.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨78, by decide⟩
def direct00478 : DirectRecord := (checkedDirect003.get ⟨79, by decide⟩).2
theorem direct00478_check : direct00478.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨79, by decide⟩

end DiskCovering.N18.Forest.Data
