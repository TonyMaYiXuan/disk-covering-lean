module

public import DiskCovering.N18.Lower.Forest.DataDirectDomains
meta import DiskCovering.N18.Lower.Forest.DataDirectDomains
public import DiskCovering.N18.Lower.Forest.DataForce.Block000
meta import DiskCovering.N18.Lower.Forest.DataForce.Block000
public import DiskCovering.N18.Lower.Forest.DataForce.Block001
meta import DiskCovering.N18.Lower.Forest.DataForce.Block001

@[expose] public section

namespace DiskCovering.N18.Forest.Data
set_option maxRecDepth 1000000

def directData000Payload : CompactData.Payload := ⟨8161, "28 2 a n 3 0 1 b 3 0 a g 3 0 b h 3 0 g h 3 1 2 b 3 2 3 c 3 2 b c 3 3 4 c 3 4 5 d 3 4 c d 3 5 6 d 3 6 7 e 3 6 d e 3 7 8 e 3 8 9 f 3 8 e f 3 9 a g 3 9 f g 3 b c d 3 b d e 3 b e f 3 b f h 3 f g h 0 0 1 0 0 0 0 3 @2u,9 h @2u,5 @2q,1k a g h @2u,f g 3 b @2u,8 1 6 @5o,9 f 3 0 b f @5k,17 h 3 8 e g 3 8 g h 3 9 a f 3 9 f @2u,e e f g @5o,a 2 a @2u,1x h 3 a @2u,s 3 b @5o,1p @2q,8 @8i,i @5o,4 e @bc,8 4 d @bc,d f 3 0 f @e6,18 g @8m,5 @e6,4 @2u,k @e6,9 5 j @e6,1l @2q,4 f 3 8 f @2u,4 h 3 9 @e6,s 6 m @2u,1p @5k,m @jq,4 @e6,d 7 n @2u,1t h @mk,5 @h0,g @2y,7 @mo,6 8 o @2u,1w @5o,w 9 q @bc,1h f 3 7 @b8,4 9 @pi,13 a t @2u,1p g @e6,7 @sc,v b u @2u,2h @y0,b c v @5o,1x @ju,v d w @2u,2h @13o,b e x @mo,1h g 3 7 @10q,4 @16i,4 @pi,5 f @y0,h @ju,d f y @2u,1x @ms,4 @mo,r g z @mo,9 @16i,18 @5o,8 h @16i,12 h 11 @2u,1h h @8i,5 7 g h @19k,5 @19c,x i 13 @5o,1p @sc,a @19c,t j 14 @8i,1x @1c6,v k 17 @h0,1p @gw,6 @1ko,5 @10u,s l 18 @mo,d @1c6,18 @8m,i @e6,p m 1a @mo,1l f 3 7 f @2u,q @1qc,d n 1b @2u,2h @1w0,b o 1c @bc,1t @1c6,z p 1d @2u,1w @13k,j @1ni,d q 1e @mo,19 g 3 6 d h 3 6 g h @1yy,5 @sg,6 e @1yu,6 @10i,4 @mo,b d e h @1t6,a r 1f @mo,19 h @2u,5 @2q,6 @s8,4 @2q,4 g 3 9 e @ju,4 @27c,e @2u,5 @1ko,8 s 1h @mo,9 @2a6,4 @1w0,4 g @2y,1l @2u,p t 1i @2u,d @2q,1k @pm,6 @ju,g d e @y0,7 u 1k @2u,1p @2fu,s @2u,b v 1m @bc,1p @24i,b @bc,s w 1n @h0,1l @gw,6 @27c,6 @h0,v x 1o @h0,1h @198,8 @2u,s g 3 d @16i,8 y 1q @ju,1h @2q,a @2li,9 @2u,s z 1r @mo,d e 3 0 e @5s,1c @8i,7 @mo,b d @pi,4 @h0,4 @13o,8 10 1s @2u,2h @2wu,b 11 1t @5o,1l @h0,7 @2u0,9 @5o,r 12 1u @2u,2h @32i,b 13 1v @bc,2d @gw,5 @1hu,a 14 1w @e6,2d @16i,6 @2wu,9 15 1x @2u,2h @3b0,b 16 1y @e6,2d @8i,f 17 1z @h0,2d @8i,f 18 21 @ju,1x @1c6,e @mo,h 19 22 @2u,2d @h0,f 1a 23 @5o,2d @h0,f 1b 24 @2u,2h @3s0,b 1c 26 @mo,9 @1hu,18 @mg,4 @3uq,6 @3jm,6 @2oc,4 @mo,a @1hu,h 1d 28 @2u,1x @1hu,v 1e 2a @mo,d @s8,1j @40m,4 @1qc,k @10u,8 1f 2b @2u,1h @mk,f @2u,w 1g 2e @5o,1k @2r6,4 @1nm,7 @10u,g @1ni,h 1h 2f @8i,1w @2q,m @3xo,a 1i 2g @8i,1w @2u,w 1j 2h @ju,19 @2wu,8 @3mc,c @358,6 @4bu,6 @jq,a c d e @2oc,a 1k 2j @mo,9 @3b0,4 g @4hi,17 @2y,i @2u,p 1l 2k @2u,d @2q,1k g @3uy,7 @mk,a b g h @5s,4 @mo,6 1m 2m @8i,29 @8e,6 @32i,d 1n 2n @5o,1t @4n6,c @2u,6 @5k,7 @1c6,a 1o 2p @bc,29 @5o,j 1p 2q @bc,29 @5o,j 1q 2s @e6,29 @8e,9 @2d0,a 1r 2u @h0,1p @40i,g @h0,n 1s 2w @h0,1p h 3 8 f @1ko,4 @pi,v 1t 2x @5o,1x @h0,v 1u 2y @2u,29 @bc,j 1v 2z @bc,29 @mo,j 1w 31 @bc,1x @ju,e @mo,h 1x 33 @e6,1h @43c,4 @3p6,4 @1qg,4 @2u,g @13o,j 1y 34 @2u,29 @y0,j 1z 35 @ju,1p @19c,g @198,a c e f @19c,a 20 37 @ju,d @19c,1s @2u,n 21 38 @mo,1p @19c,g @198,d @5s,4 @mo,6 22 39 @h0,d @5wi,18 @8m,c @5wi,8 @2m,9 3 c @1hy,4 @y0,8 23 3a @bc,25 @b8,a @2u,4 @1c6,9 24 3c @8i,1t @5zc,c @5o,n 25 3d @e6,25 @5o,n 26 3e @e6,25 @e2,d @bg,4 @mo,6 27"⟩

def directData000Forces : Array RawForce := forceData000 ++ forceData001

def directData000Force (i : Nat) : Option RawForce :=
  if i < 0 then none else directData000Forces[i - 0]?

def directData000 := materializeDirects directDomains directData000Force (decodeDirects directData000Payload)

theorem directData000_check : directBlockCheck directData000 80 = true := by native_decide

opaque checkedDirect000 : CheckedDirectBlock 80 :=
  checkedDirectBlock directData000 directData000_check

def records000 : List (Nat × DirectRecord) := checkedDirect000.rows.toList

theorem records000_check : records000.all (fun p => p.2.check) = true :=
  by simpa only [records000, Array.all_toList] using checkedDirect000.checked

theorem records000_length : records000.length = 80 :=
  by simpa only [records000, Array.length_toList] using checkedDirect000.count

def direct00002 : DirectRecord := (checkedDirect000.get ⟨0, by decide⟩).2
theorem direct00002_check : direct00002.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨0, by decide⟩
def direct00003 : DirectRecord := (checkedDirect000.get ⟨1, by decide⟩).2
theorem direct00003_check : direct00003.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨1, by decide⟩
def direct00006 : DirectRecord := (checkedDirect000.get ⟨2, by decide⟩).2
theorem direct00006_check : direct00006.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨2, by decide⟩
def direct00010 : DirectRecord := (checkedDirect000.get ⟨3, by decide⟩).2
theorem direct00010_check : direct00010.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨3, by decide⟩
def direct00011 : DirectRecord := (checkedDirect000.get ⟨4, by decide⟩).2
theorem direct00011_check : direct00011.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨4, by decide⟩
def direct00013 : DirectRecord := (checkedDirect000.get ⟨5, by decide⟩).2
theorem direct00013_check : direct00013.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨5, by decide⟩
def direct00019 : DirectRecord := (checkedDirect000.get ⟨6, by decide⟩).2
theorem direct00019_check : direct00019.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨6, by decide⟩
def direct00022 : DirectRecord := (checkedDirect000.get ⟨7, by decide⟩).2
theorem direct00022_check : direct00022.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨7, by decide⟩
def direct00023 : DirectRecord := (checkedDirect000.get ⟨8, by decide⟩).2
theorem direct00023_check : direct00023.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨8, by decide⟩
def direct00024 : DirectRecord := (checkedDirect000.get ⟨9, by decide⟩).2
theorem direct00024_check : direct00024.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨9, by decide⟩
def direct00026 : DirectRecord := (checkedDirect000.get ⟨10, by decide⟩).2
theorem direct00026_check : direct00026.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨10, by decide⟩
def direct00029 : DirectRecord := (checkedDirect000.get ⟨11, by decide⟩).2
theorem direct00029_check : direct00029.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨11, by decide⟩
def direct00030 : DirectRecord := (checkedDirect000.get ⟨12, by decide⟩).2
theorem direct00030_check : direct00030.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨12, by decide⟩
def direct00031 : DirectRecord := (checkedDirect000.get ⟨13, by decide⟩).2
theorem direct00031_check : direct00031.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨13, by decide⟩
def direct00032 : DirectRecord := (checkedDirect000.get ⟨14, by decide⟩).2
theorem direct00032_check : direct00032.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨14, by decide⟩
def direct00033 : DirectRecord := (checkedDirect000.get ⟨15, by decide⟩).2
theorem direct00033_check : direct00033.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨15, by decide⟩
def direct00034 : DirectRecord := (checkedDirect000.get ⟨16, by decide⟩).2
theorem direct00034_check : direct00034.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨16, by decide⟩
def direct00035 : DirectRecord := (checkedDirect000.get ⟨17, by decide⟩).2
theorem direct00035_check : direct00035.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨17, by decide⟩
def direct00037 : DirectRecord := (checkedDirect000.get ⟨18, by decide⟩).2
theorem direct00037_check : direct00037.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨18, by decide⟩
def direct00039 : DirectRecord := (checkedDirect000.get ⟨19, by decide⟩).2
theorem direct00039_check : direct00039.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨19, by decide⟩
def direct00040 : DirectRecord := (checkedDirect000.get ⟨20, by decide⟩).2
theorem direct00040_check : direct00040.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨20, by decide⟩
def direct00043 : DirectRecord := (checkedDirect000.get ⟨21, by decide⟩).2
theorem direct00043_check : direct00043.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨21, by decide⟩
def direct00044 : DirectRecord := (checkedDirect000.get ⟨22, by decide⟩).2
theorem direct00044_check : direct00044.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨22, by decide⟩
def direct00046 : DirectRecord := (checkedDirect000.get ⟨23, by decide⟩).2
theorem direct00046_check : direct00046.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨23, by decide⟩
def direct00047 : DirectRecord := (checkedDirect000.get ⟨24, by decide⟩).2
theorem direct00047_check : direct00047.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨24, by decide⟩
def direct00048 : DirectRecord := (checkedDirect000.get ⟨25, by decide⟩).2
theorem direct00048_check : direct00048.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨25, by decide⟩
def direct00049 : DirectRecord := (checkedDirect000.get ⟨26, by decide⟩).2
theorem direct00049_check : direct00049.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨26, by decide⟩
def direct00050 : DirectRecord := (checkedDirect000.get ⟨27, by decide⟩).2
theorem direct00050_check : direct00050.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨27, by decide⟩
def direct00051 : DirectRecord := (checkedDirect000.get ⟨28, by decide⟩).2
theorem direct00051_check : direct00051.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨28, by decide⟩
def direct00053 : DirectRecord := (checkedDirect000.get ⟨29, by decide⟩).2
theorem direct00053_check : direct00053.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨29, by decide⟩
def direct00054 : DirectRecord := (checkedDirect000.get ⟨30, by decide⟩).2
theorem direct00054_check : direct00054.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨30, by decide⟩
def direct00056 : DirectRecord := (checkedDirect000.get ⟨31, by decide⟩).2
theorem direct00056_check : direct00056.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨31, by decide⟩
def direct00058 : DirectRecord := (checkedDirect000.get ⟨32, by decide⟩).2
theorem direct00058_check : direct00058.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨32, by decide⟩
def direct00059 : DirectRecord := (checkedDirect000.get ⟨33, by decide⟩).2
theorem direct00059_check : direct00059.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨33, by decide⟩
def direct00060 : DirectRecord := (checkedDirect000.get ⟨34, by decide⟩).2
theorem direct00060_check : direct00060.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨34, by decide⟩
def direct00062 : DirectRecord := (checkedDirect000.get ⟨35, by decide⟩).2
theorem direct00062_check : direct00062.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨35, by decide⟩
def direct00063 : DirectRecord := (checkedDirect000.get ⟨36, by decide⟩).2
theorem direct00063_check : direct00063.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨36, by decide⟩
def direct00064 : DirectRecord := (checkedDirect000.get ⟨37, by decide⟩).2
theorem direct00064_check : direct00064.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨37, by decide⟩
def direct00065 : DirectRecord := (checkedDirect000.get ⟨38, by decide⟩).2
theorem direct00065_check : direct00065.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨38, by decide⟩
def direct00066 : DirectRecord := (checkedDirect000.get ⟨39, by decide⟩).2
theorem direct00066_check : direct00066.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨39, by decide⟩
def direct00067 : DirectRecord := (checkedDirect000.get ⟨40, by decide⟩).2
theorem direct00067_check : direct00067.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨40, by decide⟩
def direct00068 : DirectRecord := (checkedDirect000.get ⟨41, by decide⟩).2
theorem direct00068_check : direct00068.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨41, by decide⟩
def direct00069 : DirectRecord := (checkedDirect000.get ⟨42, by decide⟩).2
theorem direct00069_check : direct00069.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨42, by decide⟩
def direct00070 : DirectRecord := (checkedDirect000.get ⟨43, by decide⟩).2
theorem direct00070_check : direct00070.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨43, by decide⟩
def direct00071 : DirectRecord := (checkedDirect000.get ⟨44, by decide⟩).2
theorem direct00071_check : direct00071.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨44, by decide⟩
def direct00073 : DirectRecord := (checkedDirect000.get ⟨45, by decide⟩).2
theorem direct00073_check : direct00073.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨45, by decide⟩
def direct00074 : DirectRecord := (checkedDirect000.get ⟨46, by decide⟩).2
theorem direct00074_check : direct00074.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨46, by decide⟩
def direct00075 : DirectRecord := (checkedDirect000.get ⟨47, by decide⟩).2
theorem direct00075_check : direct00075.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨47, by decide⟩
def direct00076 : DirectRecord := (checkedDirect000.get ⟨48, by decide⟩).2
theorem direct00076_check : direct00076.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨48, by decide⟩
def direct00078 : DirectRecord := (checkedDirect000.get ⟨49, by decide⟩).2
theorem direct00078_check : direct00078.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨49, by decide⟩
def direct00080 : DirectRecord := (checkedDirect000.get ⟨50, by decide⟩).2
theorem direct00080_check : direct00080.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨50, by decide⟩
def direct00082 : DirectRecord := (checkedDirect000.get ⟨51, by decide⟩).2
theorem direct00082_check : direct00082.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨51, by decide⟩
def direct00083 : DirectRecord := (checkedDirect000.get ⟨52, by decide⟩).2
theorem direct00083_check : direct00083.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨52, by decide⟩
def direct00086 : DirectRecord := (checkedDirect000.get ⟨53, by decide⟩).2
theorem direct00086_check : direct00086.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨53, by decide⟩
def direct00087 : DirectRecord := (checkedDirect000.get ⟨54, by decide⟩).2
theorem direct00087_check : direct00087.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨54, by decide⟩
def direct00088 : DirectRecord := (checkedDirect000.get ⟨55, by decide⟩).2
theorem direct00088_check : direct00088.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨55, by decide⟩
def direct00089 : DirectRecord := (checkedDirect000.get ⟨56, by decide⟩).2
theorem direct00089_check : direct00089.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨56, by decide⟩
def direct00091 : DirectRecord := (checkedDirect000.get ⟨57, by decide⟩).2
theorem direct00091_check : direct00091.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨57, by decide⟩
def direct00092 : DirectRecord := (checkedDirect000.get ⟨58, by decide⟩).2
theorem direct00092_check : direct00092.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨58, by decide⟩
def direct00094 : DirectRecord := (checkedDirect000.get ⟨59, by decide⟩).2
theorem direct00094_check : direct00094.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨59, by decide⟩
def direct00095 : DirectRecord := (checkedDirect000.get ⟨60, by decide⟩).2
theorem direct00095_check : direct00095.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨60, by decide⟩
def direct00097 : DirectRecord := (checkedDirect000.get ⟨61, by decide⟩).2
theorem direct00097_check : direct00097.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨61, by decide⟩
def direct00098 : DirectRecord := (checkedDirect000.get ⟨62, by decide⟩).2
theorem direct00098_check : direct00098.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨62, by decide⟩
def direct00100 : DirectRecord := (checkedDirect000.get ⟨63, by decide⟩).2
theorem direct00100_check : direct00100.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨63, by decide⟩
def direct00102 : DirectRecord := (checkedDirect000.get ⟨64, by decide⟩).2
theorem direct00102_check : direct00102.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨64, by decide⟩
def direct00104 : DirectRecord := (checkedDirect000.get ⟨65, by decide⟩).2
theorem direct00104_check : direct00104.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨65, by decide⟩
def direct00105 : DirectRecord := (checkedDirect000.get ⟨66, by decide⟩).2
theorem direct00105_check : direct00105.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨66, by decide⟩
def direct00106 : DirectRecord := (checkedDirect000.get ⟨67, by decide⟩).2
theorem direct00106_check : direct00106.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨67, by decide⟩
def direct00107 : DirectRecord := (checkedDirect000.get ⟨68, by decide⟩).2
theorem direct00107_check : direct00107.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨68, by decide⟩
def direct00109 : DirectRecord := (checkedDirect000.get ⟨69, by decide⟩).2
theorem direct00109_check : direct00109.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨69, by decide⟩
def direct00111 : DirectRecord := (checkedDirect000.get ⟨70, by decide⟩).2
theorem direct00111_check : direct00111.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨70, by decide⟩
def direct00112 : DirectRecord := (checkedDirect000.get ⟨71, by decide⟩).2
theorem direct00112_check : direct00112.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨71, by decide⟩
def direct00113 : DirectRecord := (checkedDirect000.get ⟨72, by decide⟩).2
theorem direct00113_check : direct00113.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨72, by decide⟩
def direct00115 : DirectRecord := (checkedDirect000.get ⟨73, by decide⟩).2
theorem direct00115_check : direct00115.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨73, by decide⟩
def direct00116 : DirectRecord := (checkedDirect000.get ⟨74, by decide⟩).2
theorem direct00116_check : direct00116.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨74, by decide⟩
def direct00117 : DirectRecord := (checkedDirect000.get ⟨75, by decide⟩).2
theorem direct00117_check : direct00117.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨75, by decide⟩
def direct00118 : DirectRecord := (checkedDirect000.get ⟨76, by decide⟩).2
theorem direct00118_check : direct00118.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨76, by decide⟩
def direct00120 : DirectRecord := (checkedDirect000.get ⟨77, by decide⟩).2
theorem direct00120_check : direct00120.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨77, by decide⟩
def direct00121 : DirectRecord := (checkedDirect000.get ⟨78, by decide⟩).2
theorem direct00121_check : direct00121.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨78, by decide⟩
def direct00122 : DirectRecord := (checkedDirect000.get ⟨79, by decide⟩).2
theorem direct00122_check : direct00122.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨79, by decide⟩

end DiskCovering.N18.Forest.Data
