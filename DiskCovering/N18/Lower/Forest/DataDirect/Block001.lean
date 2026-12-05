module

public import DiskCovering.N18.Lower.Forest.DataDirectDomains
meta import DiskCovering.N18.Lower.Forest.DataDirectDomains
public import DiskCovering.N18.Lower.Forest.DataForce.Block001
meta import DiskCovering.N18.Lower.Forest.DataForce.Block001
public import DiskCovering.N18.Lower.Forest.DataForce.Block002
meta import DiskCovering.N18.Lower.Forest.DataForce.Block002
public import DiskCovering.N18.Lower.Forest.DataForce.Block003
meta import DiskCovering.N18.Lower.Forest.DataForce.Block003

@[expose] public section

namespace DiskCovering.N18.Forest.Data
set_option maxRecDepth 1000000

def directData001Payload : CompactData.Payload := ⟨8061, "28 3h a n 3 0 1 b 3 0 a g 3 0 b h 3 0 g h 3 1 2 b 3 2 3 c 3 2 b c 3 3 4 c 3 4 5 d 3 4 c d 3 5 6 d 3 6 7 e 3 6 d e 3 7 8 f 3 7 e f 3 8 9 f 3 9 a g 3 9 f g 3 b c h 3 c d e 3 c e g 3 c g h 3 e f g 0 0 1 0 0 0 28 3j @2u,d g @2q,1f h 3 9 f h 3 a g h 3 b c g @2u,9 e f g 3 f g h @2u,6 29 3l @5o,9 h @5o,5 @5k,1k @2u,6 @5o,n 2a 3n @2u,d g @8i,1j @5s,6 @5o,p 2b 3o @5o,1t @8i,4 g 3 9 @8i,7 b g @bg,a @bc,9 2c 3p @2u,1x @2q,l @bc,a 2d 3r @bc,1p g 3 8 @5k,4 @ea,4 @e6,5 f 3 b @h8,4 @5s,9 f @h0,6 2e 3t @h0,1p h 3 8 f h @h4,5 @h0,6 @2u,6 @2q,7 @h0,a 2f 3u @5o,1x @h0,8 @5k,d 3 c @mo,8 2g 3v @2u,2h @e6,b 2h 3w @8i,1h h @mo,5 7 f h @8m,5 @sc,5 @8i,s 2i 41 @bc,19 f 3 6 d f 3 7 8 e @mk,7 e @v2,6 e @v2,6 @jq,a h 3 d e f 3 e @sc,8 2j 43 @e6,d @y0,10 @2y,u @2u,l 2k 45 @mo,19 @5o,k h @5o,5 @pi,k d @ju,8 2l 49 @mo,9 e @5o,6 e @5o,14 g 3 7 f g @ms,5 9 a e @5o,m @13o,8 2m 4b @ju,d e @2u,17 @ju,k e @mk,5 @2q,7 @bc,a 2n 4c @2u,1x @sc,8 @2u,n 2o 4e @5o,1l @8i,c @2u,v 2p 4f @mo,d @8i,4 @jy,14 h @mo,j @8i,e @1c6,9 2q 4g @2u,1d h 3 6 d h @16m,6 @pi,5 @1hu,c @bc,a d f @1hu,b 2r 4h @mo,9 f @e6,7 f @2u,13 g 3 7 g @sc,4 @13o,4 f @2u,j g 3 d @10u,8 2s 4i @2u,2h h @1ko,a 2t 4j @ju,d @jq,1q b @ve,4 @1f0,7 @mo,d 2u 4k @2u,25 @2q,d @y0,a 2v 4l @5o,15 e 3 5 d e @1ni,5 @1c6,a @1qc,g d 3 b d @5w,4 @1f8,9 @mo,6 2w 4o @2u,1p @1c6,g @2u,c @bc,b 2x 4p @5o,1h g 3 7 e @xw,4 f @1ko,7 f 3 a @1t6,5 @2u,e @21o,9 2y 4r @ju,d @jq,s @2u,k h 3 8 g @1ko,7 @2u,f @21o,d 2z 4t @2u,1h @1f0,4 @1ew,e a @27c,5 @2u,e @1c6,9 30 4u @8i,1p @pe,a @8i,t 31 4v @h0,1d f 3 6 @1kk,4 @16i,l @h0,n 32 4w @ju,1d g 3 6 e g @1c6,5 @e6,15 33 4x @e6,1d @2u,c @e6,13 34 4y @h0,1d h 3 6 e @13o,4 @10q,6 @h0,6 @bc,4 @e6,r 35 4z @mo,9 @2li,w h 3 5 d h @1yy,6 @2u,5 e @mo,6 e @2oc,4 @mo,4 @h0,e @27k,4 d e @v6,7 36 50 @mo,15 @2u,8 @2q,6 @ju,6 @1w0,a @ju,g d e @2r6,b 37 51 @5o,1d @2u,c @5o,13 38 53 @5o,1d g 3 6 g @1c6,6 @21o,4 8 @1vw,4 a e 3 a @10i,4 @5o,d @1c6,b 39 54 @8i,1h @1ew,8 @2u,13 3a 57 @mo,9 @1yu,4 e @5o,1b @10u,b @5o,b @1hu,h 3b 58 @2u,1d @1hq,c @2u,13 3c 59 @5o,15 g 3 5 d g @sc,5 @2fu,5 @2u,9 @2oc,4 @5o,g @35c,f 3d 5a @2u,1d h @e6,7 @2u,17 3e 5b @bc,2d @1t2,5 @13o,a 3f 5c @e6,2d @3gk,5 @2li,a 3g 5d @e6,2d @5o,f 3h 5f @h0,1p @16e,6 @3go,5 @ju,s 3i 5g @2u,2d @bc,f 3j 5h @5o,2d @bc,f 3k 5i @mo,9 @1yu,1w @16e,a @3jq,7 @mo,6 3l 5k @2u,29 @386,6 e @2a6,c 3m 5m @5o,1p @2aa,k @21k,6 @2ok,4 @2li,9 3n 5n @2u,29 @3mc,a @2d0,9 3o 5p @5o,29 @8i,j 3p 5s @e6,15 f 3 5 d f @35c,5 @3du,a g @1c6,7 @bc,i @2io,5 @10u,8 3q 5y b m 3 0 1 2 3 0 2 c 3 0 b d 3 0 c d @mo,5 3 4 e 3 3 c e 3 4 5 e @1vw,5 @1ym,a @2wm,4 @2r2,8 @3je,4 d 3 9 d h 3 a b d @2la,9 @2r2,7 1 1 1 0 1 1 3r 60 @2q,15 @1su,8 @3m0,4 @198,a @2q,6 f @2q,d @274,7 @2q,6 3s 62 @5g,15 @218,8 @190,g @2q,m f @5g,8 3t 66 @2q,1d @2fa,c @5c,6 @4h6,5 @2q,o 3u 67 @5g,1l @2q,13 3v 6b @86,19 f 3 6 @di,4 @5k,h @dm,g @31u,5 @dm,6 3w 6c @2q,1h @5k,g @gc,r 3x 6e @aw,1k @3r4,4 @dm,9 @5g,i e f g @j2,6 3y 6g @gc,1g @ls,4 @456,9 @2q,v 3z 6i @ls,11 f 3 5 @as,4 @r8,5 @31a,c @as,6 @2t0,5 @aw,i 2 2 1 0 2 1 40 6k @2q,1d @3z6,c @2q,t 3 3 1 0 3 1 41 6l @2q,1l @gc,s @1ry,6 @2q,5 42 6n @86,1d @wo,15 @5g,6 43 6o @aw,19 g @ls,b @aw,x 4 4 1 0 4 1 44 6q @2q,1l @oi,x @aw,6 45 6r @5g,1h @oi,11 @dm,6 46 6s @2q,2d @gc,b 47 6t @ls,19 h @wo,5 @2b4,a @ty,t @aw,6 48 6w @ls,11 g 3 5 e @2gk,4 @ze,8 @3bq,4 @54w,8 @aw,m @2go,4 @ls,5 49 6x @2q,1h @4cg,c @2q,v 4a 6y @5g,19 @2j6,8 @4cc,c @ls,4 @1d0,l @r8,6 4b 70 @ls,11 h @86,5 5 g @2ro,8 @2q,17 4c 71 @2q,15 @2m,c @1l6,11 @r8,6 4d 72 @dm,19 @di,6 @wo,9 @dm,10 4e 73 @2q,1d @1nw,15 @oi,6 4f"⟩

def directData001Forces : Array RawForce := forceData001 ++ forceData002 ++ forceData003

def directData001Force (i : Nat) : Option RawForce :=
  if i < 50 then none else directData001Forces[i - 50]?

def directData001 := materializeDirects directDomains directData001Force (decodeDirects directData001Payload)

theorem directData001_check : directBlockCheck directData001 80 = true := by native_decide

opaque checkedDirect001 : CheckedDirectBlock 80 :=
  checkedDirectBlock directData001 directData001_check

def records001 : List (Nat × DirectRecord) := checkedDirect001.rows.toList

theorem records001_check : records001.all (fun p => p.2.check) = true :=
  by simpa only [records001, Array.all_toList] using checkedDirect001.checked

theorem records001_length : records001.length = 80 :=
  by simpa only [records001, Array.length_toList] using checkedDirect001.count

def direct00125 : DirectRecord := (checkedDirect001.get ⟨0, by decide⟩).2
theorem direct00125_check : direct00125.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨0, by decide⟩
def direct00127 : DirectRecord := (checkedDirect001.get ⟨1, by decide⟩).2
theorem direct00127_check : direct00127.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨1, by decide⟩
def direct00129 : DirectRecord := (checkedDirect001.get ⟨2, by decide⟩).2
theorem direct00129_check : direct00129.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨2, by decide⟩
def direct00131 : DirectRecord := (checkedDirect001.get ⟨3, by decide⟩).2
theorem direct00131_check : direct00131.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨3, by decide⟩
def direct00132 : DirectRecord := (checkedDirect001.get ⟨4, by decide⟩).2
theorem direct00132_check : direct00132.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨4, by decide⟩
def direct00133 : DirectRecord := (checkedDirect001.get ⟨5, by decide⟩).2
theorem direct00133_check : direct00133.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨5, by decide⟩
def direct00135 : DirectRecord := (checkedDirect001.get ⟨6, by decide⟩).2
theorem direct00135_check : direct00135.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨6, by decide⟩
def direct00137 : DirectRecord := (checkedDirect001.get ⟨7, by decide⟩).2
theorem direct00137_check : direct00137.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨7, by decide⟩
def direct00138 : DirectRecord := (checkedDirect001.get ⟨8, by decide⟩).2
theorem direct00138_check : direct00138.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨8, by decide⟩
def direct00139 : DirectRecord := (checkedDirect001.get ⟨9, by decide⟩).2
theorem direct00139_check : direct00139.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨9, by decide⟩
def direct00140 : DirectRecord := (checkedDirect001.get ⟨10, by decide⟩).2
theorem direct00140_check : direct00140.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨10, by decide⟩
def direct00145 : DirectRecord := (checkedDirect001.get ⟨11, by decide⟩).2
theorem direct00145_check : direct00145.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨11, by decide⟩
def direct00147 : DirectRecord := (checkedDirect001.get ⟨12, by decide⟩).2
theorem direct00147_check : direct00147.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨12, by decide⟩
def direct00149 : DirectRecord := (checkedDirect001.get ⟨13, by decide⟩).2
theorem direct00149_check : direct00149.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨13, by decide⟩
def direct00153 : DirectRecord := (checkedDirect001.get ⟨14, by decide⟩).2
theorem direct00153_check : direct00153.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨14, by decide⟩
def direct00155 : DirectRecord := (checkedDirect001.get ⟨15, by decide⟩).2
theorem direct00155_check : direct00155.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨15, by decide⟩
def direct00156 : DirectRecord := (checkedDirect001.get ⟨16, by decide⟩).2
theorem direct00156_check : direct00156.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨16, by decide⟩
def direct00158 : DirectRecord := (checkedDirect001.get ⟨17, by decide⟩).2
theorem direct00158_check : direct00158.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨17, by decide⟩
def direct00159 : DirectRecord := (checkedDirect001.get ⟨18, by decide⟩).2
theorem direct00159_check : direct00159.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨18, by decide⟩
def direct00160 : DirectRecord := (checkedDirect001.get ⟨19, by decide⟩).2
theorem direct00160_check : direct00160.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨19, by decide⟩
def direct00161 : DirectRecord := (checkedDirect001.get ⟨20, by decide⟩).2
theorem direct00161_check : direct00161.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨20, by decide⟩
def direct00162 : DirectRecord := (checkedDirect001.get ⟨21, by decide⟩).2
theorem direct00162_check : direct00162.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨21, by decide⟩
def direct00163 : DirectRecord := (checkedDirect001.get ⟨22, by decide⟩).2
theorem direct00163_check : direct00163.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨22, by decide⟩
def direct00164 : DirectRecord := (checkedDirect001.get ⟨23, by decide⟩).2
theorem direct00164_check : direct00164.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨23, by decide⟩
def direct00165 : DirectRecord := (checkedDirect001.get ⟨24, by decide⟩).2
theorem direct00165_check : direct00165.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨24, by decide⟩
def direct00168 : DirectRecord := (checkedDirect001.get ⟨25, by decide⟩).2
theorem direct00168_check : direct00168.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨25, by decide⟩
def direct00169 : DirectRecord := (checkedDirect001.get ⟨26, by decide⟩).2
theorem direct00169_check : direct00169.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨26, by decide⟩
def direct00171 : DirectRecord := (checkedDirect001.get ⟨27, by decide⟩).2
theorem direct00171_check : direct00171.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨27, by decide⟩
def direct00173 : DirectRecord := (checkedDirect001.get ⟨28, by decide⟩).2
theorem direct00173_check : direct00173.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨28, by decide⟩
def direct00174 : DirectRecord := (checkedDirect001.get ⟨29, by decide⟩).2
theorem direct00174_check : direct00174.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨29, by decide⟩
def direct00175 : DirectRecord := (checkedDirect001.get ⟨30, by decide⟩).2
theorem direct00175_check : direct00175.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨30, by decide⟩
def direct00176 : DirectRecord := (checkedDirect001.get ⟨31, by decide⟩).2
theorem direct00176_check : direct00176.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨31, by decide⟩
def direct00177 : DirectRecord := (checkedDirect001.get ⟨32, by decide⟩).2
theorem direct00177_check : direct00177.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨32, by decide⟩
def direct00178 : DirectRecord := (checkedDirect001.get ⟨33, by decide⟩).2
theorem direct00178_check : direct00178.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨33, by decide⟩
def direct00179 : DirectRecord := (checkedDirect001.get ⟨34, by decide⟩).2
theorem direct00179_check : direct00179.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨34, by decide⟩
def direct00180 : DirectRecord := (checkedDirect001.get ⟨35, by decide⟩).2
theorem direct00180_check : direct00180.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨35, by decide⟩
def direct00181 : DirectRecord := (checkedDirect001.get ⟨36, by decide⟩).2
theorem direct00181_check : direct00181.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨36, by decide⟩
def direct00183 : DirectRecord := (checkedDirect001.get ⟨37, by decide⟩).2
theorem direct00183_check : direct00183.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨37, by decide⟩
def direct00184 : DirectRecord := (checkedDirect001.get ⟨38, by decide⟩).2
theorem direct00184_check : direct00184.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨38, by decide⟩
def direct00187 : DirectRecord := (checkedDirect001.get ⟨39, by decide⟩).2
theorem direct00187_check : direct00187.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨39, by decide⟩
def direct00188 : DirectRecord := (checkedDirect001.get ⟨40, by decide⟩).2
theorem direct00188_check : direct00188.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨40, by decide⟩
def direct00189 : DirectRecord := (checkedDirect001.get ⟨41, by decide⟩).2
theorem direct00189_check : direct00189.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨41, by decide⟩
def direct00190 : DirectRecord := (checkedDirect001.get ⟨42, by decide⟩).2
theorem direct00190_check : direct00190.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨42, by decide⟩
def direct00191 : DirectRecord := (checkedDirect001.get ⟨43, by decide⟩).2
theorem direct00191_check : direct00191.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨43, by decide⟩
def direct00192 : DirectRecord := (checkedDirect001.get ⟨44, by decide⟩).2
theorem direct00192_check : direct00192.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨44, by decide⟩
def direct00193 : DirectRecord := (checkedDirect001.get ⟨45, by decide⟩).2
theorem direct00193_check : direct00193.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨45, by decide⟩
def direct00195 : DirectRecord := (checkedDirect001.get ⟨46, by decide⟩).2
theorem direct00195_check : direct00195.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨46, by decide⟩
def direct00196 : DirectRecord := (checkedDirect001.get ⟨47, by decide⟩).2
theorem direct00196_check : direct00196.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨47, by decide⟩
def direct00197 : DirectRecord := (checkedDirect001.get ⟨48, by decide⟩).2
theorem direct00197_check : direct00197.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨48, by decide⟩
def direct00198 : DirectRecord := (checkedDirect001.get ⟨49, by decide⟩).2
theorem direct00198_check : direct00198.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨49, by decide⟩
def direct00200 : DirectRecord := (checkedDirect001.get ⟨50, by decide⟩).2
theorem direct00200_check : direct00200.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨50, by decide⟩
def direct00202 : DirectRecord := (checkedDirect001.get ⟨51, by decide⟩).2
theorem direct00202_check : direct00202.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨51, by decide⟩
def direct00203 : DirectRecord := (checkedDirect001.get ⟨52, by decide⟩).2
theorem direct00203_check : direct00203.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨52, by decide⟩
def direct00205 : DirectRecord := (checkedDirect001.get ⟨53, by decide⟩).2
theorem direct00205_check : direct00205.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨53, by decide⟩
def direct00208 : DirectRecord := (checkedDirect001.get ⟨54, by decide⟩).2
theorem direct00208_check : direct00208.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨54, by decide⟩
def direct00214 : DirectRecord := (checkedDirect001.get ⟨55, by decide⟩).2
theorem direct00214_check : direct00214.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨55, by decide⟩
def direct00216 : DirectRecord := (checkedDirect001.get ⟨56, by decide⟩).2
theorem direct00216_check : direct00216.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨56, by decide⟩
def direct00218 : DirectRecord := (checkedDirect001.get ⟨57, by decide⟩).2
theorem direct00218_check : direct00218.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨57, by decide⟩
def direct00222 : DirectRecord := (checkedDirect001.get ⟨58, by decide⟩).2
theorem direct00222_check : direct00222.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨58, by decide⟩
def direct00223 : DirectRecord := (checkedDirect001.get ⟨59, by decide⟩).2
theorem direct00223_check : direct00223.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨59, by decide⟩
def direct00227 : DirectRecord := (checkedDirect001.get ⟨60, by decide⟩).2
theorem direct00227_check : direct00227.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨60, by decide⟩
def direct00228 : DirectRecord := (checkedDirect001.get ⟨61, by decide⟩).2
theorem direct00228_check : direct00228.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨61, by decide⟩
def direct00230 : DirectRecord := (checkedDirect001.get ⟨62, by decide⟩).2
theorem direct00230_check : direct00230.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨62, by decide⟩
def direct00232 : DirectRecord := (checkedDirect001.get ⟨63, by decide⟩).2
theorem direct00232_check : direct00232.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨63, by decide⟩
def direct00234 : DirectRecord := (checkedDirect001.get ⟨64, by decide⟩).2
theorem direct00234_check : direct00234.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨64, by decide⟩
def direct00236 : DirectRecord := (checkedDirect001.get ⟨65, by decide⟩).2
theorem direct00236_check : direct00236.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨65, by decide⟩
def direct00237 : DirectRecord := (checkedDirect001.get ⟨66, by decide⟩).2
theorem direct00237_check : direct00237.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨66, by decide⟩
def direct00239 : DirectRecord := (checkedDirect001.get ⟨67, by decide⟩).2
theorem direct00239_check : direct00239.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨67, by decide⟩
def direct00240 : DirectRecord := (checkedDirect001.get ⟨68, by decide⟩).2
theorem direct00240_check : direct00240.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨68, by decide⟩
def direct00242 : DirectRecord := (checkedDirect001.get ⟨69, by decide⟩).2
theorem direct00242_check : direct00242.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨69, by decide⟩
def direct00243 : DirectRecord := (checkedDirect001.get ⟨70, by decide⟩).2
theorem direct00243_check : direct00243.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨70, by decide⟩
def direct00244 : DirectRecord := (checkedDirect001.get ⟨71, by decide⟩).2
theorem direct00244_check : direct00244.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨71, by decide⟩
def direct00245 : DirectRecord := (checkedDirect001.get ⟨72, by decide⟩).2
theorem direct00245_check : direct00245.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨72, by decide⟩
def direct00248 : DirectRecord := (checkedDirect001.get ⟨73, by decide⟩).2
theorem direct00248_check : direct00248.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨73, by decide⟩
def direct00249 : DirectRecord := (checkedDirect001.get ⟨74, by decide⟩).2
theorem direct00249_check : direct00249.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨74, by decide⟩
def direct00250 : DirectRecord := (checkedDirect001.get ⟨75, by decide⟩).2
theorem direct00250_check : direct00250.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨75, by decide⟩
def direct00252 : DirectRecord := (checkedDirect001.get ⟨76, by decide⟩).2
theorem direct00252_check : direct00252.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨76, by decide⟩
def direct00253 : DirectRecord := (checkedDirect001.get ⟨77, by decide⟩).2
theorem direct00253_check : direct00253.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨77, by decide⟩
def direct00254 : DirectRecord := (checkedDirect001.get ⟨78, by decide⟩).2
theorem direct00254_check : direct00254.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨78, by decide⟩
def direct00255 : DirectRecord := (checkedDirect001.get ⟨79, by decide⟩).2
theorem direct00255_check : direct00255.check = true := IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨79, by decide⟩

end DiskCovering.N18.Forest.Data
