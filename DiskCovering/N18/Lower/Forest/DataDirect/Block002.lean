module

public import DiskCovering.N18.Lower.Forest.DataDirectDomains
meta import DiskCovering.N18.Lower.Forest.DataDirectDomains
public import DiskCovering.N18.Lower.Forest.DataForce.Block003
meta import DiskCovering.N18.Lower.Forest.DataForce.Block003
public import DiskCovering.N18.Lower.Forest.DataForce.Block004
meta import DiskCovering.N18.Lower.Forest.DataForce.Block004

@[expose] public section

namespace DiskCovering.N18.Forest.Data
set_option maxRecDepth 1000000

def directData002Payload : CompactData.Payload := ⟨7911, "28 74 b m 3 0 1 2 3 0 2 c 3 0 b d 3 0 c d 3 2 3 c 3 3 4 e 3 3 c e 3 4 5 e 3 5 6 g 3 5 e g 3 6 7 h 3 6 g h 3 7 8 h 3 8 9 f 3 8 f h 3 9 a d 3 9 d f 3 a b d 3 c d e 3 d e f 3 e f g 3 f g h 3 3 1 0 3 1 4g 76 @2q,11 h 3 5 e h @2q,5 7 8 g 3 7 g @2q,8 g @2q,p e @2q,8 4h 77 @2q,15 g 3 5 g @2u,8 @5g,11 2 2 1 0 2 1 4i 78 @5g,1d @5c,a 8 g @86,q e @2q,8 4j 79 @aw,19 g @86,5 8 9 h @2m,d 9 f h @5g,q 4k 7a @2q,1d h @aw,7 @2q,x 3 3 3 1 3 1 8 ltb uv4 0 5 2 4l 0 6 3 4m 7b @gm,1l @5q,x 4 4 1 0 4 1 4n 7d @gm,1l @gi,a 9 f g @gm,q 4o 7g @m2,15 f 3 5 f @ba,o @b6,e d f h @gm,a 4p 7h @2q,1h @ba,g @2q,g g 3 d @os,8 4q 7i @2q,2d @5g,5 @dw,c 4r 0 6 3 4s 7j @8g,1d @e0,k @5q,l @dw,6 4t 7n @jm,1g f g 3 7 f @5q,u @xc,4 @x8,5 4u 7r @mc,x f 3 4 @ds,4 6 f 3 6 7 f @x8,6 @ro,4 @gm,9 h 3 9 g @dw,l 5 7 1 0 7 1 4v 7s @2q,1l @gm,s @dw,5 @2q,6 4w 7u @5g,1d @86,7 @gm,y @5g,6 4x 7v @86,19 g 3 6 @as,4 @xc,5 @86,x @ri,6 4y 7w @2q,1l @86,x @1au,6 4z 7x @2q,2d @m2,7 @1dk,4 50 7y @86,1h @ri,17 51 7z @2q,2d @5g,b 52 80 @ls,19 h @dm,5 @r8,19 53 83 @ls,15 g @zo,1i 54 84 @2q,2d @dm,b 55 85 @5g,1d @ze,1b 56 88 @ls,x g 3 4 @1r2,4 6 @1ak,8 @rc,8 @ze,13 57 89 @2q,1d @dq,4 @14u,w @124,5 @1iq,6 58 8a @5g,15 h @1wm,7 f @2q,7 f @226,5 @ls,6 @222,l @1lg,6 59 8c @ls,x h @86,5 4 g h @22a,5 @2q,1d 5a 8d @2q,11 @2m,c @ls,8 @5g,u e @1qw,8 5b 8e @dm,15 @di,6 @124,6 @82,4 h @2a8,b @dm,r 5c 8f @2q,1h @gc,13 @1zc,4 a 23y 2et 0 8 4 5d 0 9 5 5e 8h @dw,1d @ds,6 @1iq,6 @dw,t @22c,c 5f 0 6 3 5g 8j @bg,19 @bc,a @1j4,6 @bg,t @25c,c 5h 0 6 3 5i 8k @h6,1d @60,15 @1m0,6 5j 8l @h6,19 @5m,a @25g,6 @h6,t @1oq,6 5k 8m @h6,19 @h2,6 @1oq,9 @h6,u @1rg,6 5l 8n @2q,1d @2gi,8 @2u4,x @1u6,6 5m 8o @mm,19 @2wu,1b @2j8,4 2 maj 4abk 0 a 6 5n 0 b 7 5o 8q @gw,15 @2ue,8 @1jk,4 @gs,6 @2x4,v @2ue,6 5p 8r @jm,1h @2q,11 @5q,c 5q 0 b 7 5r 8t @bg,1l @bc,a @2uo,n @25m,6 5s 8u @bg,1l @2q,x @2ds,6 5t 8v @8g,1l @2ro,x @22w,6 5u 8w @b6,19 @b2,6 @288,6 @2ue,x @2ds,6 5v 8x @mc,11 f 3 4 f @b0,s @1mk,l @2ds,6 5w 8y @2q,2d @2j8,b 5x 8z @5g,1d @2re,1b 5y 90 @2q,2d @2gi,b 5z 91 @ls,1g @2jc,4 @2u4,y @15e,6 60 93 @ls,1c @2zo,4 @1uq,18 61 95 @ls,p g 3 3 c h 3 3 g h @3ja,5 @15i,6 e 3 6 7 e @1gu,6 e @1uq,m c e h @lw,6 @2re,8 62 96 @ls,p h @2q,5 @2m,8 @1uq,6 @2q,10 g 3 c g @2u,5 @184,6 63 97 @2q,11 @2m,k g @3zi,b @3iw,a @5g,8 d @1au,8 64 99 @2q,1d g 3 7 e @ty,q @86,9 @1dk,8 65 9a @2q,1h @1oq,8 @5g,z 66 9b @dm,1d f 3 6 @2q,4 @28c,n @dm,b @28c,6 67 9c @dm,1d @2q,w @dm,9 @28c,6 68 9d @dm,19 @5c,c @dm,x @350,6 69 9e @2q,1h @3iq,g @2q,r 6a 9f @j2,19 g 3 6 e @1u0,c @oi,r @3o2,8 6b 9g @2q,1h @1o6,q @2q,h 6c 9h @2q,1l @ls,x @2j8,6 6d 9i @86,1d @2jc,8 @ls,x @1l6,6 6e 9j @gc,15 f @4a8,5 @2re,4 @gc,13 @4qq,6 6f 9k @2q,1h @gc,17 6g 9l @5g,1d @3tm,k @86,r 6h 9n @ls,15 @4tk,c @j2,17 6i 9o @2q,1h @j2,11 @51m,6 6j 9p @ls,p @1d0,c @1cw,6 @59w,6 @1d0,4 e @ls,6 e @1d0,t @54c,6 6k 9q @ls,x @1cw,a @2q,12 @1d0,9 @572,6 6l 9s @ls,x @2m,a @59s,6 @2q,1b 6m 9t @2q,15 @2m,c g 3 8 e @r8,x @572,6 6n 9u @2q,1l @2ku,c @oi,r 6o 9v @dm,1h @1qm,11 @3qs,6 6p 9w @dm,1h @1qm,11 @3fw,6 6q 9y @dm,1h @2q,17 6r 9z @dm,1d @1tc,15 @1d0,6 6s a1 @gc,1d @1tc,15 @1d0,6 6t a2 @2q,1h @1tc,11 @1d0,6 6u"⟩

def directData002Forces : Array RawForce := forceData003 ++ forceData004

def directData002Force (i : Nat) : Option RawForce :=
  if i < 150 then none else directData002Forces[i - 150]?

def directData002 := materializeDirects directDomains directData002Force (decodeDirects directData002Payload)

theorem directData002_check : directBlockCheck directData002 80 = true := by native_decide

opaque checkedDirect002 : CheckedDirectBlock 80 :=
  checkedDirectBlock directData002 directData002_check

def records002 : List (Nat × DirectRecord) := checkedDirect002.rows.toList

theorem records002_check : records002.all (fun p => p.2.check) = true :=
  by simpa only [records002, Array.all_toList] using checkedDirect002.checked

theorem records002_length : records002.length = 80 :=
  by simpa only [records002, Array.length_toList] using checkedDirect002.count

def direct00256 : DirectRecord := (checkedDirect002.get ⟨0, by decide⟩).2
theorem direct00256_check : direct00256.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨0, by decide⟩
def direct00258 : DirectRecord := (checkedDirect002.get ⟨1, by decide⟩).2
theorem direct00258_check : direct00258.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨1, by decide⟩
def direct00259 : DirectRecord := (checkedDirect002.get ⟨2, by decide⟩).2
theorem direct00259_check : direct00259.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨2, by decide⟩
def direct00260 : DirectRecord := (checkedDirect002.get ⟨3, by decide⟩).2
theorem direct00260_check : direct00260.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨3, by decide⟩
def direct00261 : DirectRecord := (checkedDirect002.get ⟨4, by decide⟩).2
theorem direct00261_check : direct00261.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨4, by decide⟩
def direct00262 : DirectRecord := (checkedDirect002.get ⟨5, by decide⟩).2
theorem direct00262_check : direct00262.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨5, by decide⟩
def direct00263 : DirectRecord := (checkedDirect002.get ⟨6, by decide⟩).2
theorem direct00263_check : direct00263.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨6, by decide⟩
def direct00265 : DirectRecord := (checkedDirect002.get ⟨7, by decide⟩).2
theorem direct00265_check : direct00265.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨7, by decide⟩
def direct00268 : DirectRecord := (checkedDirect002.get ⟨8, by decide⟩).2
theorem direct00268_check : direct00268.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨8, by decide⟩
def direct00269 : DirectRecord := (checkedDirect002.get ⟨9, by decide⟩).2
theorem direct00269_check : direct00269.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨9, by decide⟩
def direct00270 : DirectRecord := (checkedDirect002.get ⟨10, by decide⟩).2
theorem direct00270_check : direct00270.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨10, by decide⟩
def direct00271 : DirectRecord := (checkedDirect002.get ⟨11, by decide⟩).2
theorem direct00271_check : direct00271.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨11, by decide⟩
def direct00275 : DirectRecord := (checkedDirect002.get ⟨12, by decide⟩).2
theorem direct00275_check : direct00275.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨12, by decide⟩
def direct00279 : DirectRecord := (checkedDirect002.get ⟨13, by decide⟩).2
theorem direct00279_check : direct00279.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨13, by decide⟩
def direct00280 : DirectRecord := (checkedDirect002.get ⟨14, by decide⟩).2
theorem direct00280_check : direct00280.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨14, by decide⟩
def direct00282 : DirectRecord := (checkedDirect002.get ⟨15, by decide⟩).2
theorem direct00282_check : direct00282.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨15, by decide⟩
def direct00283 : DirectRecord := (checkedDirect002.get ⟨16, by decide⟩).2
theorem direct00283_check : direct00283.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨16, by decide⟩
def direct00284 : DirectRecord := (checkedDirect002.get ⟨17, by decide⟩).2
theorem direct00284_check : direct00284.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨17, by decide⟩
def direct00285 : DirectRecord := (checkedDirect002.get ⟨18, by decide⟩).2
theorem direct00285_check : direct00285.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨18, by decide⟩
def direct00286 : DirectRecord := (checkedDirect002.get ⟨19, by decide⟩).2
theorem direct00286_check : direct00286.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨19, by decide⟩
def direct00287 : DirectRecord := (checkedDirect002.get ⟨20, by decide⟩).2
theorem direct00287_check : direct00287.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨20, by decide⟩
def direct00288 : DirectRecord := (checkedDirect002.get ⟨21, by decide⟩).2
theorem direct00288_check : direct00288.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨21, by decide⟩
def direct00291 : DirectRecord := (checkedDirect002.get ⟨22, by decide⟩).2
theorem direct00291_check : direct00291.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨22, by decide⟩
def direct00292 : DirectRecord := (checkedDirect002.get ⟨23, by decide⟩).2
theorem direct00292_check : direct00292.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨23, by decide⟩
def direct00293 : DirectRecord := (checkedDirect002.get ⟨24, by decide⟩).2
theorem direct00293_check : direct00293.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨24, by decide⟩
def direct00296 : DirectRecord := (checkedDirect002.get ⟨25, by decide⟩).2
theorem direct00296_check : direct00296.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨25, by decide⟩
def direct00297 : DirectRecord := (checkedDirect002.get ⟨26, by decide⟩).2
theorem direct00297_check : direct00297.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨26, by decide⟩
def direct00298 : DirectRecord := (checkedDirect002.get ⟨27, by decide⟩).2
theorem direct00298_check : direct00298.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨27, by decide⟩
def direct00300 : DirectRecord := (checkedDirect002.get ⟨28, by decide⟩).2
theorem direct00300_check : direct00300.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨28, by decide⟩
def direct00301 : DirectRecord := (checkedDirect002.get ⟨29, by decide⟩).2
theorem direct00301_check : direct00301.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨29, by decide⟩
def direct00302 : DirectRecord := (checkedDirect002.get ⟨30, by decide⟩).2
theorem direct00302_check : direct00302.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨30, by decide⟩
def direct00303 : DirectRecord := (checkedDirect002.get ⟨31, by decide⟩).2
theorem direct00303_check : direct00303.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨31, by decide⟩
def direct00305 : DirectRecord := (checkedDirect002.get ⟨32, by decide⟩).2
theorem direct00305_check : direct00305.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨32, by decide⟩
def direct00307 : DirectRecord := (checkedDirect002.get ⟨33, by decide⟩).2
theorem direct00307_check : direct00307.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨33, by decide⟩
def direct00308 : DirectRecord := (checkedDirect002.get ⟨34, by decide⟩).2
theorem direct00308_check : direct00308.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨34, by decide⟩
def direct00309 : DirectRecord := (checkedDirect002.get ⟨35, by decide⟩).2
theorem direct00309_check : direct00309.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨35, by decide⟩
def direct00310 : DirectRecord := (checkedDirect002.get ⟨36, by decide⟩).2
theorem direct00310_check : direct00310.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨36, by decide⟩
def direct00311 : DirectRecord := (checkedDirect002.get ⟨37, by decide⟩).2
theorem direct00311_check : direct00311.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨37, by decide⟩
def direct00312 : DirectRecord := (checkedDirect002.get ⟨38, by decide⟩).2
theorem direct00312_check : direct00312.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨38, by decide⟩
def direct00314 : DirectRecord := (checkedDirect002.get ⟨39, by decide⟩).2
theorem direct00314_check : direct00314.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨39, by decide⟩
def direct00315 : DirectRecord := (checkedDirect002.get ⟨40, by decide⟩).2
theorem direct00315_check : direct00315.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨40, by decide⟩
def direct00317 : DirectRecord := (checkedDirect002.get ⟨41, by decide⟩).2
theorem direct00317_check : direct00317.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨41, by decide⟩
def direct00318 : DirectRecord := (checkedDirect002.get ⟨42, by decide⟩).2
theorem direct00318_check : direct00318.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨42, by decide⟩
def direct00319 : DirectRecord := (checkedDirect002.get ⟨43, by decide⟩).2
theorem direct00319_check : direct00319.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨43, by decide⟩
def direct00320 : DirectRecord := (checkedDirect002.get ⟨44, by decide⟩).2
theorem direct00320_check : direct00320.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨44, by decide⟩
def direct00321 : DirectRecord := (checkedDirect002.get ⟨45, by decide⟩).2
theorem direct00321_check : direct00321.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨45, by decide⟩
def direct00322 : DirectRecord := (checkedDirect002.get ⟨46, by decide⟩).2
theorem direct00322_check : direct00322.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨46, by decide⟩
def direct00323 : DirectRecord := (checkedDirect002.get ⟨47, by decide⟩).2
theorem direct00323_check : direct00323.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨47, by decide⟩
def direct00324 : DirectRecord := (checkedDirect002.get ⟨48, by decide⟩).2
theorem direct00324_check : direct00324.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨48, by decide⟩
def direct00325 : DirectRecord := (checkedDirect002.get ⟨49, by decide⟩).2
theorem direct00325_check : direct00325.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨49, by decide⟩
def direct00327 : DirectRecord := (checkedDirect002.get ⟨50, by decide⟩).2
theorem direct00327_check : direct00327.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨50, by decide⟩
def direct00329 : DirectRecord := (checkedDirect002.get ⟨51, by decide⟩).2
theorem direct00329_check : direct00329.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨51, by decide⟩
def direct00330 : DirectRecord := (checkedDirect002.get ⟨52, by decide⟩).2
theorem direct00330_check : direct00330.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨52, by decide⟩
def direct00331 : DirectRecord := (checkedDirect002.get ⟨53, by decide⟩).2
theorem direct00331_check : direct00331.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨53, by decide⟩
def direct00333 : DirectRecord := (checkedDirect002.get ⟨54, by decide⟩).2
theorem direct00333_check : direct00333.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨54, by decide⟩
def direct00334 : DirectRecord := (checkedDirect002.get ⟨55, by decide⟩).2
theorem direct00334_check : direct00334.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨55, by decide⟩
def direct00335 : DirectRecord := (checkedDirect002.get ⟨56, by decide⟩).2
theorem direct00335_check : direct00335.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨56, by decide⟩
def direct00336 : DirectRecord := (checkedDirect002.get ⟨57, by decide⟩).2
theorem direct00336_check : direct00336.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨57, by decide⟩
def direct00337 : DirectRecord := (checkedDirect002.get ⟨58, by decide⟩).2
theorem direct00337_check : direct00337.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨58, by decide⟩
def direct00338 : DirectRecord := (checkedDirect002.get ⟨59, by decide⟩).2
theorem direct00338_check : direct00338.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨59, by decide⟩
def direct00339 : DirectRecord := (checkedDirect002.get ⟨60, by decide⟩).2
theorem direct00339_check : direct00339.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨60, by decide⟩
def direct00340 : DirectRecord := (checkedDirect002.get ⟨61, by decide⟩).2
theorem direct00340_check : direct00340.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨61, by decide⟩
def direct00341 : DirectRecord := (checkedDirect002.get ⟨62, by decide⟩).2
theorem direct00341_check : direct00341.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨62, by decide⟩
def direct00342 : DirectRecord := (checkedDirect002.get ⟨63, by decide⟩).2
theorem direct00342_check : direct00342.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨63, by decide⟩
def direct00343 : DirectRecord := (checkedDirect002.get ⟨64, by decide⟩).2
theorem direct00343_check : direct00343.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨64, by decide⟩
def direct00344 : DirectRecord := (checkedDirect002.get ⟨65, by decide⟩).2
theorem direct00344_check : direct00344.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨65, by decide⟩
def direct00345 : DirectRecord := (checkedDirect002.get ⟨66, by decide⟩).2
theorem direct00345_check : direct00345.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨66, by decide⟩
def direct00347 : DirectRecord := (checkedDirect002.get ⟨67, by decide⟩).2
theorem direct00347_check : direct00347.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨67, by decide⟩
def direct00348 : DirectRecord := (checkedDirect002.get ⟨68, by decide⟩).2
theorem direct00348_check : direct00348.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨68, by decide⟩
def direct00349 : DirectRecord := (checkedDirect002.get ⟨69, by decide⟩).2
theorem direct00349_check : direct00349.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨69, by decide⟩
def direct00350 : DirectRecord := (checkedDirect002.get ⟨70, by decide⟩).2
theorem direct00350_check : direct00350.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨70, by decide⟩
def direct00352 : DirectRecord := (checkedDirect002.get ⟨71, by decide⟩).2
theorem direct00352_check : direct00352.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨71, by decide⟩
def direct00353 : DirectRecord := (checkedDirect002.get ⟨72, by decide⟩).2
theorem direct00353_check : direct00353.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨72, by decide⟩
def direct00354 : DirectRecord := (checkedDirect002.get ⟨73, by decide⟩).2
theorem direct00354_check : direct00354.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨73, by decide⟩
def direct00355 : DirectRecord := (checkedDirect002.get ⟨74, by decide⟩).2
theorem direct00355_check : direct00355.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨74, by decide⟩
def direct00356 : DirectRecord := (checkedDirect002.get ⟨75, by decide⟩).2
theorem direct00356_check : direct00356.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨75, by decide⟩
def direct00358 : DirectRecord := (checkedDirect002.get ⟨76, by decide⟩).2
theorem direct00358_check : direct00358.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨76, by decide⟩
def direct00359 : DirectRecord := (checkedDirect002.get ⟨77, by decide⟩).2
theorem direct00359_check : direct00359.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨77, by decide⟩
def direct00361 : DirectRecord := (checkedDirect002.get ⟨78, by decide⟩).2
theorem direct00361_check : direct00361.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨78, by decide⟩
def direct00362 : DirectRecord := (checkedDirect002.get ⟨79, by decide⟩).2
theorem direct00362_check : direct00362.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨79, by decide⟩

end DiskCovering.N18.Forest.Data
