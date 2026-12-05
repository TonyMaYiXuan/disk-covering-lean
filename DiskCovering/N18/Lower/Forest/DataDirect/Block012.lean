module

public import DiskCovering.N18.Lower.Forest.DataDirectDomains
meta import DiskCovering.N18.Lower.Forest.DataDirectDomains
public import DiskCovering.N18.Lower.Forest.DataForce.Block023
meta import DiskCovering.N18.Lower.Forest.DataForce.Block023
public import DiskCovering.N18.Lower.Forest.DataForce.Block024
meta import DiskCovering.N18.Lower.Forest.DataForce.Block024
public import DiskCovering.N18.Lower.Forest.DataForce.Block025
meta import DiskCovering.N18.Lower.Forest.DataForce.Block025

@[expose] public section

namespace DiskCovering.N18.Forest.Data
set_option maxRecDepth 1000000

def directData012Payload : CompactData.Payload := ⟨7941, "28 10g b m 3 0 1 2 3 0 2 c 3 0 b d 3 0 c d 3 2 3 c 3 3 4 h 3 3 c h 3 4 5 h 3 5 6 h 3 6 7 g 3 6 g h 3 7 8 g 3 8 9 f 3 8 f g 3 9 a e 3 9 e f 3 a b e 3 b d e 3 c @4,4 e f 3 c f h 3 f g h 7 p 1 0 p 1 wb 10h @2q,11 g 3 5 g @2u,6 @2q,y g 3 c g h 3 e f g 8 q 1 0 q 1 wc 10j @2q,29 @2m,4 @5g,5 @2q,6 wd 10k @86,29 @5g,9 @86,6 we 10n @aw,1h @as,a 9 f g @aw,j @8a,5 6 o 1 0 o 1 wf 10o @2q,2d @dm,5 @2q,6 wg 10q @5g,1p @5c,4 f 3 a e f 3 b d f @dm,d d e f @5g,6 wh 10r @2q,29 @2m,5 3 e @86,8 wi 10s @ls,p g 3 3 c g 3 4 5 g @ls,5 @j2,6 @ls,4 f 3 7 f h @lw,5 9 a @lo,6 @5g,6 @aw,e f g h 9 r 1 0 r 1 wj 10t @2q,x h 3 4 g @om,8 @2q,19 d 1g 1 0 1g 1 wk 10u @ls,x g @2q,7 g @oi,7 @5g,4 @rc,6 @5g,s c @2q,8 wl 10v @ls,11 @r8,c @2q,15 @86,6 wm 10y @5g,29 @ty,9 @86,6 wn 110 @5g,29 @wo,9 @dm,6 wo 112 @gc,11 @as,4 h @124,7 @g8,6 8 f h @gc,w @124,6 wp 113 @j2,1d @2q,15 @124,6 wq 114 @dm,1d @g8,6 @17k,6 @gc,t @14u,6 wr 115 @gc,11 @ty,g @2q,11 @1aa,6 ws 118 @5g,29 @gc,9 @1aa,6 wt 11a @5g,29 @j2,9 @1fq,6 wu 11c @gc,1h @g8,6 9 f h @gc,s @17k,6 wv 11e @2q,29 g @1ic,4 @17k,a ww 11f @dm,1h @g8,6 @1cw,8 @aw,n @1d0,6 wx 11h @ls,p f 3 3 c e 3 3 e f 3 4 5 f 3 5 6 f @gg,6 f @1o0,8 @1d4,4 h 3 9 g @8a,4 h 3 b d h @ls,5 @17g,4 d f g 3 d @1fq,8 wy 11i @2q,2d @1fq,b wz 11j @5g,15 g 3 5 f @14y,8 @wo,4 h 3 8 g @u2,4 @5g,p e 29 1 0 29 1 x0 11l @gc,t @86,4 @1d4,8 f @2q,7 f @1d4,5 @2q,5 @ws,5 @5g,m e f g @2q,6 x1 11m @2q,15 @2m,6 @aw,6 @2q,4 @1fq,4 h @j6,7 @2q,l @1nw,6 x2 11o @gc,t @dm,4 @ws,10 @ze,4 @1nw,6 @1l2,5 f g @1l6,4 @86,6 x3 11q @2q,15 @j6,s @2q,l @1qm,6 x4 11r @ls,11 @5c,w e 3 b @1ky,4 @r8,b c @dm,8 x5 11t @2q,29 @1fq,9 @gc,6 x6 11w @5g,11 @82,w @5g,l @1w2,6 x7 11x @2q,2d @248,b x8 11y @5g,29 @wo,f x9 121 @dm,11 f 3 5 e @4,4 @zm,4 @oi,8 g @2f8,7 @29o,4 g 3 b d g @dm,7 @248,6 d @oi,8 xa 123 @aw,15 f 3 6 e @4,4 @1ae,4 @oi,8 g @2f4,7 @2q,l @124,6 xb 125 @j2,1k e @4,4 @oi,i @1w2,8 d e f @wo,6 xc 126 @2q,29 @2ce,9 @ze,6 xd 128 @ls,14 e @4,4 @lw,s @2q,f @ze,8 xe 12a @86,1k @2m,u @wo,a xf 12b @ls,1o @2sq,4 @2ne,7 @2na,p xg 12c @2q,29 @2na,f xh 12e @5g,18 e @4,4 @124,u @aw,b @17k,6 xi 12g @86,1o @2m,q @2sq,a xj 12h @ls,d h @ls,5 0 d h @lw,7 e @1o0,5 4 5 e 3 5 6 e @om,9 @oi,l g @1nw,n xk 12j @2q,1x h 3 a @2q,o xl 12l @5g,1l @wo,c @2q,l 7 p 3 1 p 1 2 maj 4abk 0 21 6 xm 0 22 7 xn 12m @30,2d @3my,7 @30,a xo 0 22 7 xp 12n @60,1t @1zg,a @bg,f 1 1 1 0 1 1 xq 12p @e6,1h g @31k,7 @2q,z xr 12q @2q,2d @3ve,5 @5g,6 xs 12r @jm,19 @p6,6 @1wm,4 @370,a @1wq,a @b6,c e f g @86,6 xt 12s @2q,1h @102,g h 3 a f @2q,h @40u,6 xu 12t @2q,1t @5g,v xv 12u @mc,d f @mc,7 f @5g,z @2a8,8 @2lc,8 @1dk,6 @mc,4 @2l4,7 @gc,6 xw 12v @2q,1h h 3 7 g @2qs,g @2q,n xx 12w @5g,19 h @12o,9 @2q,6 @106,e @5g,c e @ls,8 xy 12x @2q,1h @2m,6 @86,a @2q,r xz 12y @gc,1l @5c,e b @gc,i @1wm,6 y0 12z @2q,1x @j2,l @1tw,6 y1 130 @gc,1l @wk,c f @ls,d @gc,7 @1j0,6 y2 131 @j2,1t @2q,p @4pc,6 y3 132 @dm,1t @g8,6 a @4gu,4 @gc,e @4s2,6 y4 134 @86,1x h @dm,d @86,d y5 135 @j2,1l @5c,6 @36w,6 g 3 b @5g,i @1og,6 y6 136 @j2,15 @2d2,6 @2ag,4 @2cy,l @1lq,i @2w0,6 y7 138 @2q,1x @1lq,l 8 q 3 1 q 1 8 2v3p 4abk 0 23 2 y8 0 24 3 y9 139 @30,2d @50i,7 @30,4 4 1f7v 4abk 0 1d p ya 0 1e q yb 13a @8q,1t @1j0,p 2 2 1 0 2 1 yc 13c @bg,1h @1j0,c @8q,p 9 r 3 1 r 1 a 3o11 4abk 0 1b 4 yd 0 1c 5 ye 13d @30,2d @5eo,5 @30,c yf 0 1c 5 yg 13e @60,1t @1rq,p 3 3 5 1 3 1 8 ltb uv4 1 5 2 2 187l 8kn4 0 k 6 yh 0 l c yi 0 6 3 yj 13f @3a,2d @5fi,5 3 3 3 1 3 1 a 23y 2et 0 8 4 yk 0 9 5 yl 13g @nq,1d @3xg,q @nq,f 4 4 1 0 4 1 ym 13h @2q,2d @5d2,5 @2q,6 yn 13i @ng,15 @2vc,6 @t6,4 @3s0,o @ng,c e f g @5g,6 yo 13j @2q,1d @2m,6 @4wu,e @1va,l @5ac,6 yp 13k @2q,1t @20q,p @dw,6 @2ew,4 a 6 yq 0 b 7 yr 13l @5q,1h @5m,6 @210,a @1ko,l @3s6,6 ys"⟩

def directData012Forces : Array RawForce := forceData023 ++ forceData024 ++ forceData025

def directData012Force (i : Nat) : Option RawForce :=
  if i < 1150 then none else directData012Forces[i - 1150]?

def directData012 := materializeDirects directDomains directData012Force (decodeDirects directData012Payload)

theorem directData012_check : directBlockCheck directData012 80 = true := by native_decide

opaque checkedDirect012 : CheckedDirectBlock 80 :=
  checkedDirectBlock directData012 directData012_check

def records012 : List (Nat × DirectRecord) := checkedDirect012.rows.toList

theorem records012_check : records012.all (fun p => p.2.check) = true :=
  by simpa only [records012, Array.all_toList] using checkedDirect012.checked

theorem records012_length : records012.length = 80 :=
  by simpa only [records012, Array.length_toList] using checkedDirect012.count

def direct01312 : DirectRecord := (checkedDirect012.get ⟨0, by decide⟩).2
theorem direct01312_check : direct01312.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨0, by decide⟩
def direct01313 : DirectRecord := (checkedDirect012.get ⟨1, by decide⟩).2
theorem direct01313_check : direct01313.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨1, by decide⟩
def direct01315 : DirectRecord := (checkedDirect012.get ⟨2, by decide⟩).2
theorem direct01315_check : direct01315.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨2, by decide⟩
def direct01316 : DirectRecord := (checkedDirect012.get ⟨3, by decide⟩).2
theorem direct01316_check : direct01316.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨3, by decide⟩
def direct01319 : DirectRecord := (checkedDirect012.get ⟨4, by decide⟩).2
theorem direct01319_check : direct01319.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨4, by decide⟩
def direct01320 : DirectRecord := (checkedDirect012.get ⟨5, by decide⟩).2
theorem direct01320_check : direct01320.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨5, by decide⟩
def direct01322 : DirectRecord := (checkedDirect012.get ⟨6, by decide⟩).2
theorem direct01322_check : direct01322.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨6, by decide⟩
def direct01323 : DirectRecord := (checkedDirect012.get ⟨7, by decide⟩).2
theorem direct01323_check : direct01323.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨7, by decide⟩
def direct01324 : DirectRecord := (checkedDirect012.get ⟨8, by decide⟩).2
theorem direct01324_check : direct01324.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨8, by decide⟩
def direct01325 : DirectRecord := (checkedDirect012.get ⟨9, by decide⟩).2
theorem direct01325_check : direct01325.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨9, by decide⟩
def direct01326 : DirectRecord := (checkedDirect012.get ⟨10, by decide⟩).2
theorem direct01326_check : direct01326.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨10, by decide⟩
def direct01327 : DirectRecord := (checkedDirect012.get ⟨11, by decide⟩).2
theorem direct01327_check : direct01327.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨11, by decide⟩
def direct01330 : DirectRecord := (checkedDirect012.get ⟨12, by decide⟩).2
theorem direct01330_check : direct01330.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨12, by decide⟩
def direct01332 : DirectRecord := (checkedDirect012.get ⟨13, by decide⟩).2
theorem direct01332_check : direct01332.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨13, by decide⟩
def direct01334 : DirectRecord := (checkedDirect012.get ⟨14, by decide⟩).2
theorem direct01334_check : direct01334.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨14, by decide⟩
def direct01335 : DirectRecord := (checkedDirect012.get ⟨15, by decide⟩).2
theorem direct01335_check : direct01335.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨15, by decide⟩
def direct01336 : DirectRecord := (checkedDirect012.get ⟨16, by decide⟩).2
theorem direct01336_check : direct01336.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨16, by decide⟩
def direct01337 : DirectRecord := (checkedDirect012.get ⟨17, by decide⟩).2
theorem direct01337_check : direct01337.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨17, by decide⟩
def direct01340 : DirectRecord := (checkedDirect012.get ⟨18, by decide⟩).2
theorem direct01340_check : direct01340.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨18, by decide⟩
def direct01342 : DirectRecord := (checkedDirect012.get ⟨19, by decide⟩).2
theorem direct01342_check : direct01342.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨19, by decide⟩
def direct01344 : DirectRecord := (checkedDirect012.get ⟨20, by decide⟩).2
theorem direct01344_check : direct01344.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨20, by decide⟩
def direct01346 : DirectRecord := (checkedDirect012.get ⟨21, by decide⟩).2
theorem direct01346_check : direct01346.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨21, by decide⟩
def direct01347 : DirectRecord := (checkedDirect012.get ⟨22, by decide⟩).2
theorem direct01347_check : direct01347.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨22, by decide⟩
def direct01349 : DirectRecord := (checkedDirect012.get ⟨23, by decide⟩).2
theorem direct01349_check : direct01349.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨23, by decide⟩
def direct01350 : DirectRecord := (checkedDirect012.get ⟨24, by decide⟩).2
theorem direct01350_check : direct01350.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨24, by decide⟩
def direct01351 : DirectRecord := (checkedDirect012.get ⟨25, by decide⟩).2
theorem direct01351_check : direct01351.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨25, by decide⟩
def direct01353 : DirectRecord := (checkedDirect012.get ⟨26, by decide⟩).2
theorem direct01353_check : direct01353.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨26, by decide⟩
def direct01354 : DirectRecord := (checkedDirect012.get ⟨27, by decide⟩).2
theorem direct01354_check : direct01354.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨27, by decide⟩
def direct01356 : DirectRecord := (checkedDirect012.get ⟨28, by decide⟩).2
theorem direct01356_check : direct01356.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨28, by decide⟩
def direct01358 : DirectRecord := (checkedDirect012.get ⟨29, by decide⟩).2
theorem direct01358_check : direct01358.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨29, by decide⟩
def direct01359 : DirectRecord := (checkedDirect012.get ⟨30, by decide⟩).2
theorem direct01359_check : direct01359.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨30, by decide⟩
def direct01361 : DirectRecord := (checkedDirect012.get ⟨31, by decide⟩).2
theorem direct01361_check : direct01361.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨31, by decide⟩
def direct01364 : DirectRecord := (checkedDirect012.get ⟨32, by decide⟩).2
theorem direct01364_check : direct01364.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨32, by decide⟩
def direct01365 : DirectRecord := (checkedDirect012.get ⟨33, by decide⟩).2
theorem direct01365_check : direct01365.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨33, by decide⟩
def direct01366 : DirectRecord := (checkedDirect012.get ⟨34, by decide⟩).2
theorem direct01366_check : direct01366.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨34, by decide⟩
def direct01369 : DirectRecord := (checkedDirect012.get ⟨35, by decide⟩).2
theorem direct01369_check : direct01369.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨35, by decide⟩
def direct01371 : DirectRecord := (checkedDirect012.get ⟨36, by decide⟩).2
theorem direct01371_check : direct01371.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨36, by decide⟩
def direct01373 : DirectRecord := (checkedDirect012.get ⟨37, by decide⟩).2
theorem direct01373_check : direct01373.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨37, by decide⟩
def direct01374 : DirectRecord := (checkedDirect012.get ⟨38, by decide⟩).2
theorem direct01374_check : direct01374.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨38, by decide⟩
def direct01376 : DirectRecord := (checkedDirect012.get ⟨39, by decide⟩).2
theorem direct01376_check : direct01376.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨39, by decide⟩
def direct01378 : DirectRecord := (checkedDirect012.get ⟨40, by decide⟩).2
theorem direct01378_check : direct01378.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨40, by decide⟩
def direct01379 : DirectRecord := (checkedDirect012.get ⟨41, by decide⟩).2
theorem direct01379_check : direct01379.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨41, by decide⟩
def direct01380 : DirectRecord := (checkedDirect012.get ⟨42, by decide⟩).2
theorem direct01380_check : direct01380.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨42, by decide⟩
def direct01382 : DirectRecord := (checkedDirect012.get ⟨43, by decide⟩).2
theorem direct01382_check : direct01382.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨43, by decide⟩
def direct01384 : DirectRecord := (checkedDirect012.get ⟨44, by decide⟩).2
theorem direct01384_check : direct01384.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨44, by decide⟩
def direct01385 : DirectRecord := (checkedDirect012.get ⟨45, by decide⟩).2
theorem direct01385_check : direct01385.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨45, by decide⟩
def direct01387 : DirectRecord := (checkedDirect012.get ⟨46, by decide⟩).2
theorem direct01387_check : direct01387.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨46, by decide⟩
def direct01389 : DirectRecord := (checkedDirect012.get ⟨47, by decide⟩).2
theorem direct01389_check : direct01389.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨47, by decide⟩
def direct01390 : DirectRecord := (checkedDirect012.get ⟨48, by decide⟩).2
theorem direct01390_check : direct01390.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨48, by decide⟩
def direct01391 : DirectRecord := (checkedDirect012.get ⟨49, by decide⟩).2
theorem direct01391_check : direct01391.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨49, by decide⟩
def direct01393 : DirectRecord := (checkedDirect012.get ⟨50, by decide⟩).2
theorem direct01393_check : direct01393.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨50, by decide⟩
def direct01394 : DirectRecord := (checkedDirect012.get ⟨51, by decide⟩).2
theorem direct01394_check : direct01394.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨51, by decide⟩
def direct01395 : DirectRecord := (checkedDirect012.get ⟨52, by decide⟩).2
theorem direct01395_check : direct01395.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨52, by decide⟩
def direct01396 : DirectRecord := (checkedDirect012.get ⟨53, by decide⟩).2
theorem direct01396_check : direct01396.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨53, by decide⟩
def direct01397 : DirectRecord := (checkedDirect012.get ⟨54, by decide⟩).2
theorem direct01397_check : direct01397.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨54, by decide⟩
def direct01398 : DirectRecord := (checkedDirect012.get ⟨55, by decide⟩).2
theorem direct01398_check : direct01398.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨55, by decide⟩
def direct01399 : DirectRecord := (checkedDirect012.get ⟨56, by decide⟩).2
theorem direct01399_check : direct01399.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨56, by decide⟩
def direct01400 : DirectRecord := (checkedDirect012.get ⟨57, by decide⟩).2
theorem direct01400_check : direct01400.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨57, by decide⟩
def direct01401 : DirectRecord := (checkedDirect012.get ⟨58, by decide⟩).2
theorem direct01401_check : direct01401.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨58, by decide⟩
def direct01402 : DirectRecord := (checkedDirect012.get ⟨59, by decide⟩).2
theorem direct01402_check : direct01402.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨59, by decide⟩
def direct01403 : DirectRecord := (checkedDirect012.get ⟨60, by decide⟩).2
theorem direct01403_check : direct01403.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨60, by decide⟩
def direct01404 : DirectRecord := (checkedDirect012.get ⟨61, by decide⟩).2
theorem direct01404_check : direct01404.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨61, by decide⟩
def direct01405 : DirectRecord := (checkedDirect012.get ⟨62, by decide⟩).2
theorem direct01405_check : direct01405.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨62, by decide⟩
def direct01406 : DirectRecord := (checkedDirect012.get ⟨63, by decide⟩).2
theorem direct01406_check : direct01406.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨63, by decide⟩
def direct01408 : DirectRecord := (checkedDirect012.get ⟨64, by decide⟩).2
theorem direct01408_check : direct01408.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨64, by decide⟩
def direct01409 : DirectRecord := (checkedDirect012.get ⟨65, by decide⟩).2
theorem direct01409_check : direct01409.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨65, by decide⟩
def direct01410 : DirectRecord := (checkedDirect012.get ⟨66, by decide⟩).2
theorem direct01410_check : direct01410.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨66, by decide⟩
def direct01412 : DirectRecord := (checkedDirect012.get ⟨67, by decide⟩).2
theorem direct01412_check : direct01412.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨67, by decide⟩
def direct01413 : DirectRecord := (checkedDirect012.get ⟨68, by decide⟩).2
theorem direct01413_check : direct01413.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨68, by decide⟩
def direct01414 : DirectRecord := (checkedDirect012.get ⟨69, by decide⟩).2
theorem direct01414_check : direct01414.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨69, by decide⟩
def direct01416 : DirectRecord := (checkedDirect012.get ⟨70, by decide⟩).2
theorem direct01416_check : direct01416.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨70, by decide⟩
def direct01417 : DirectRecord := (checkedDirect012.get ⟨71, by decide⟩).2
theorem direct01417_check : direct01417.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨71, by decide⟩
def direct01418 : DirectRecord := (checkedDirect012.get ⟨72, by decide⟩).2
theorem direct01418_check : direct01418.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨72, by decide⟩
def direct01419 : DirectRecord := (checkedDirect012.get ⟨73, by decide⟩).2
theorem direct01419_check : direct01419.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨73, by decide⟩
def direct01420 : DirectRecord := (checkedDirect012.get ⟨74, by decide⟩).2
theorem direct01420_check : direct01420.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨74, by decide⟩
def direct01421 : DirectRecord := (checkedDirect012.get ⟨75, by decide⟩).2
theorem direct01421_check : direct01421.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨75, by decide⟩
def direct01422 : DirectRecord := (checkedDirect012.get ⟨76, by decide⟩).2
theorem direct01422_check : direct01422.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨76, by decide⟩
def direct01423 : DirectRecord := (checkedDirect012.get ⟨77, by decide⟩).2
theorem direct01423_check : direct01423.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨77, by decide⟩
def direct01424 : DirectRecord := (checkedDirect012.get ⟨78, by decide⟩).2
theorem direct01424_check : direct01424.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨78, by decide⟩
def direct01425 : DirectRecord := (checkedDirect012.get ⟨79, by decide⟩).2
theorem direct01425_check : direct01425.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect012 ⟨79, by decide⟩

end DiskCovering.N18.Forest.Data
