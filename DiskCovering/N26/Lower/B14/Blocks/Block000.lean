module

public import DiskCovering.N26.Lower.Residual.FanTopology
meta import DiskCovering.N26.Lower.Residual.FanTopology

-- N26 declarations ["DiskCovering.N26.Residual.B14.Block000","import DiskCovering.N26.Residual.FanTopology\n",1716]

@[expose] public section

section

namespace DiskCovering.N26.Residual.B14.Block000

/-- window, original cyclic data [3]. -/
def code : CompactData.Payload := ⟨273, "e 3 4 4 5 5 6 6 7 7 8 8 9 9 a a b b c c d d e e f f g g 3 e h i i j j k k l l m m n n o o p p q q r r s s t t u u h 9 h i i v v h i j j v v i j k k v v j x 1h 1afdac 0 3 h 13tg8z 0 3 i 19n86k 0 4 @4,4 j 13tg8z 0 5 j 1afdac 0 5 k 2rst1v 0 6 k 2fl739 0 6 l 2edrw9 0 7 l 2eml5h 0 7 m 2eo7nx 0 8 m 2eo174 0 8 n 2enzqd 0 9 n 2eo1n9 0 9 o 2eo1ra 0 a o 2eo2o1 0 a p 2eo2oy 0 b @4,4 q 2eo2o1 0 c q 2eo1ra 0 c r 2eo1n9 0 d r 2enzqd 0 d s 2eo174 0 e s 2eo7nx 0 e t 2eml5h 0 f t 2edrw9 0 f u 2fl739 0 g u 2rst1v 0 g h 22ucx9 0 0 h hwank 0 0 i 1zwpfb 0 0 v 5epd4 0 1 i 5epd4 0 1 j 41yda 0 1 v hwank 0 2 j 22ucx9 0 2 k 1zwpfb 0 2 v 3z1lj 1 3 5tfoe 1 4 3z1lj 1 5 69lbn 2 6 1flzp 1 7 18zjf 1 8 195si 1 9 195dg 1 a 195a9 1 b 195dg 1 c 195si 1 d 18zjf 1 e 1flzp 1 f 69lbn 2 g zxmk 3 s4369 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,3,14⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 32 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 32 code = true := by native_decide

theorem sound : ∃ p : FanPacket 32, CompactData.parse code (readFan 32) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block000
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block001","import DiskCovering.N26.Residual.FanTopology\n",2057]
section

namespace DiskCovering.N26.Residual.B14.Block001

/-- window, original cyclic data [2, 2, 2]. -/
def code : CompactData.Payload := ⟨363, "e 8 9 9 a a b b c c d d e e f f g g h h i i j j k k l l 8 e m n n o o p p q q r r s s t t u u v v w w x x y y z z m o m n n 10 10 m n o o 10 10 n o 11 11 10 10 @17,4 11 11 o p q q 11 11 p q 12 12 11 11 @1l,4 12 12 q r s s 12 12 r s 1w 1aza5g 0 8 m 15malj 0 8 n 1kito7 0 9 n 1uyy30 0 9 o 1glmvl 0 a o 175t1d 0 a p 175t1d 0 b p 1glmvl 0 b q 1uyy30 0 c q 1kito7 0 c r 15malj 0 d r 1aza5g 0 d s 2q30mx 0 e s 2be3dv 0 e t 29to2x 0 f t 2a5amo 0 f u 2a7jbn 0 g u 2a77vf 0 g v 2a75ju 0 h v 2a76hs 0 h w 2a76hs 0 i w 2a75ju 0 i x 2a77vf 0 j x 2a7jbn 0 j y 2a5amo 0 k y 29to2x 0 k z 2be3dv 0 l z 2q30mx 0 l m 1zrglj 0 0 m qdpp2 0 0 n 1u090f 0 0 10 1kmub 0 1 n 1pew4 0 1 o 1aahm 0 1 10 1m1wdx 0 2 o 2bup38 0 2 11 1wobo0 0 2 10 93ghz 0 3 o 7j3qv 0 3 p 8rg3m 0 3 11 7j3qv 0 4 p 93ghz 0 4 q 8rg3m 0 4 11 1m1wdx 0 5 q 1wobo0 0 5 12 2bup38 0 5 11 1pew4 0 6 q 1kmub 0 6 r 1aahm 0 6 12 qdpp2 0 7 r 1zrglj 0 7 s 1u090f 0 7 12 42m3x 1 8 1i4mo 2 9 30ji7 1 a 30ji7 1 b 1i4mo 2 c 42m3x 1 d 6jrx0 2 e 1oiwx 1 f 1g7ch 1 g 1ggah 1 h 1ggah 1 i 1g7ch 1 j 1oiwx 1 k 6jrx0 2 l 7hgy 3 up33b 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,4,15⟩,⟨4,16,15⟩,⟨4,5,16⟩,⟨5,6,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 39 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 39 code = true := by native_decide

theorem sound : ∃ p : FanPacket 39, CompactData.parse code (readFan 39) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block001
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block002","import DiskCovering.N26.Residual.FanTopology\n",2378]
section

namespace DiskCovering.N26.Residual.B14.Block002

/-- window, original cyclic data [2, 2, 1, 2, 2]. -/
def code : CompactData.Payload := ⟨453, "e d e e f f g g h h i i j j k k l l m m n n o o p p q q d e r s s t t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 r 13 r s s 15 15 r s t t 15 15 s t 16 16 15 15 @17,4 16 16 t u v v 16 16 u v 17 17 16 16 @1l,4 17 17 v w 18 18 17 17 @1v,4 18 18 w x y y 18 18 x y 19 19 18 18 @29,4 19 19 y z 10 10 19 19 z n 2b 1hcvct 0 d r 1cb28b 0 d s 1l8s54 0 e s 1r9ew7 0 e t 1mc39x 0 f t 1g2g12 0 f u 1ctml1 0 g u 1j2qng 0 g v 2fxynx 0 h @4,4 w 1j2qng 0 i w 1ctml1 0 i x 1g2g12 0 j x 1mc39x 0 j y 1r9ew7 0 k y 1l8s54 0 k z 1cb28b 0 l z 1hcvct 0 l 10 2p5zvd 0 m 10 2e9nhq 0 m 11 2d5buw 0 n 11 2dcjms 0 n 12 2ddxhf 0 o @4,4 13 2dcjms 0 p 13 2d5buw 0 p 14 2e9nhq 0 q 14 2p5zvd 0 q r 1rscge 0 0 r mvrex 0 0 s 1l6grf 0 0 15 7crqv 0 1 s 8k5j5 0 1 t 5pkup 0 1 15 14gg05 0 2 t 1quex7 0 2 16 1m8obu 0 2 15 c7npa 0 3 t 9oh0f 0 3 u 9f1db 0 3 16 fmyko 0 4 u r8liq 0 4 v ncosm 0 4 16 17iwlh 0 5 v xhqqq 0 5 17 1f1vp9 0 5 16 73ljc 0 6 v 73ljc 0 6 w 68tw0 0 6 17 17iwlh 0 7 w 1f1vp9 0 7 18 xhqqq 0 7 17 r8liq 0 8 w fmyko 0 8 x ncosm 0 8 18 9oh0f 0 9 x c7npa 0 9 y 9f1db 0 9 18 14gg05 0 a y 1m8obu 0 a 19 1quex7 0 a 18 8k5j5 0 b y 7crqv 0 b z 5pkup 0 b 19 mvrex 0 c z 1rscge 0 c 10 1l6grf 0 c 19 3hs44 1 d 16hxy 1 e 2mmtt 1 f 38qr9 1 g 9eqbg 2 h 38qr9 1 i 2mmtt 1 j 16hxy 1 k 3hs44 1 l 4psne 2 m 1rstn 1 n 1m0xk 1 o 1rstn 1 p 4psne 2 q exmy 3 rjelx 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,4,15⟩,⟨4,16,15⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,7,17⟩,⟨7,18,17⟩,⟨7,8,18⟩,⟨8,9,18⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 46 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 46 code = true := by native_decide

theorem sound : ∃ p : FanPacket 46, CompactData.parse code (readFan 46) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block002
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block003","import DiskCovering.N26.Residual.FanTopology\n",2389]
section

namespace DiskCovering.N26.Residual.B14.Block003

/-- window, original cyclic data [1, 2, 2, 0, 1, 2]. -/
def code : CompactData.Payload := ⟨453, "e d e e f f g g h h i i j j k k l l m m n n o o p p q q d e r s s t t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 r 13 r s s 15 15 r s 16 16 15 15 @13,4 16 16 s t u u 16 16 t u 17 17 16 16 @1h,4 17 17 u v w w 17 17 v w 18 18 17 17 w w 19 19 18 18 @21,4 19 19 w x 1a 1a 19 19 @2b,4 1a 1a x y z z 1a 1a y n 2b 20lyop 0 d r 2aljxq 0 d s 1d0uja 0 e s 1659iz 0 e t 1ernnb 0 f t 1kxuf4 0 f u 1p08kx 0 g u 1i9s7z 0 g v 18151c 0 h v 1fwls7 0 h w 2jwrw9 0 i w 29ae4f 0 i x 1o8yos 0 j x 1kz3q7 0 j y 1pyo54 0 k y 1tqj1f 0 k z 1xbk82 0 l z 1w0gwz 0 l 10 1vpsd2 0 m 10 1vsbph 0 m 11 1vsxg4 0 n 11 1vssbq 0 n 12 1vsqqh 0 o 12 1vsp95 0 o 13 1vsvpg 0 p 13 1vtoto 0 p 14 1vq6ju 0 q 14 1vcl7g 0 q r fd6jw 0 0 r b4fng 0 0 s f1mpt 0 0 15 14uish 0 1 s 148p12 0 1 16 omdf5 0 1 15 uqu8b 0 2 s hwk8w 0 2 t san6d 0 2 16 2r6ya 0 3 t 3fk4l 0 3 u 2wj4w 0 3 16 1aec2g 0 4 u 1fbcpt 0 4 17 1ll50u 0 4 16 1mw43 0 5 u 1g0ke 0 5 v 178kc 0 5 17 jl5qk 0 6 v 16bwy2 0 6 w 12hvjw 0 6 17 ujqh8 0 7 w fpvbl 0 7 18 jnq22 0 7 17 9bndm 0 8 w 4ueo4 0 8 19 6zumc 0 8 18 icp48 0 9 w g7275 0 9 x k16vl 0 9 19 bhecj 0 a x 9qw85 0 a 1a 60fxl 0 a 19 vq7mi 0 b x hv7pn 0 b y pfdia 0 b 1a b16s8 0 c y j5iog 0 c z f98nv 0 c 1a 5662t 2 d 405a1 1 e 2zngn 1 f 26cce 1 g 37qc1 1 h 8plm4 2 i 3wu2t 1 j 2p32b 1 k 6v2y 1 l 10zh0 1 m zc3r 1 n zged 1 o yxyi 1 p 186ao 1 q 336m 3 160ick 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 47 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 47 code = true := by native_decide

theorem sound : ∃ p : FanPacket 47, CompactData.parse code (readFan 47) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block003
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block004","import DiskCovering.N26.Residual.FanTopology\n",2467]
section

namespace DiskCovering.N26.Residual.B14.Block004

/-- window, original cyclic data [1, 2, 2, 0, 2, 2]. -/
def code : CompactData.Payload := ⟨471, "e e f f g g h h i i j j k k l l m m n n o o p p q q r r e e s t t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 s 16 s t t 16 16 s t 17 17 16 16 @13,4 17 17 t u v v 17 17 u v 18 18 17 17 @1h,4 18 18 v w x x 18 18 w x 19 19 18 18 x x 1a 1a 19 19 @21,4 1a 1a x y z z 1a 1a y z 1b 1b 1a 1a @2f,4 1b 1b z 10 11 11 1b 1b 10 m 2e 25o43q 0 e s 2fasx5 0 e t 1fi5vl 0 f t 194bup 0 f u 1jlbg5 0 g u 1plxf5 0 g v 1vx4ez 0 h v 1p3fww 0 h w 1h1aax 0 i w 1xl5y6 0 i x 20tbgg 0 j x 1j6m51 0 j y 1qkcaw 0 k y 1wdrwj 0 k z 1ssy6k 0 l z 1oe9yn 0 l 10 19nf1f 0 m 10 1fd831 0 m 11 2ddzk7 0 n 11 23qmhb 0 n 12 22c9qq 0 o 12 22nyey 0 o 13 22qkkb 0 p 13 22q23o 0 p 14 22pxi5 0 q 14 22pvzr 0 q 15 22q8bm 0 r 15 22s2n0 0 r s flnfm 0 0 s b6cr6 0 0 t eix61 0 0 16 11ly4k 0 1 t 121c07 0 1 17 m5je0 0 1 16 xgd34 0 2 t iq3c4 0 2 u tc91d 0 2 17 1pk6s 0 3 u 28cof 0 3 v 1r652 0 3 17 1bugwk 0 4 v 1erok4 0 4 18 1m3j60 0 4 17 1a9hk 0 5 v 17n76 0 5 w z6t1 0 5 18 is13p 0 6 w 114zps 0 6 x zkrof 0 6 18 seaak 0 7 x e0j1r 0 7 19 njz3h 0 7 18 r9e2p 0 8 x mkx6y 0 8 1a ds3jm 0 8 19 ypbzc 0 9 x hzj3m 0 9 y x5su0 0 9 1a 1lbd5 0 a y 1qcvk 0 a z 1avkf 0 a 1a 188zrj 0 b z 1fl9c3 0 b 1b 1b9dhc 0 b 1a 1ntgw 0 c z 19h85 0 c 10 18r7w 0 c 1b ovudt 0 d 10 1htq0t 0 d 11 1buwye 0 d 1b 4z8t4 2 e 47x1q 1 f 2q343 1 g 1he5u 1 h 26t95 2 i 2tzn3 2 j 213pp 1 k 1z74l 1 l 3unxu 1 m 4979f 2 n 19nid 1 o 11pmp 1 p 123ps 1 q 11000 1 r 28nn 3 11euty 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,9,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 48 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 48 code = true := by native_decide

theorem sound : ∃ p : FanPacket 48, CompactData.parse code (readFan 48) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block004
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block005","import DiskCovering.N26.Residual.FanTopology\n",2387]
section

namespace DiskCovering.N26.Residual.B14.Block005

/-- window, original cyclic data [1, 2, 2, 1, 0, 2]. -/
def code : CompactData.Payload := ⟨453, "e d e e f f g g h h i i j j k k l l m m n n o o p p q q d e r s s t t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 r 13 r s s 15 15 r s 16 16 15 15 @13,4 16 16 s t u u 16 16 t u 17 17 16 16 @1h,4 17 17 u v w w 17 17 v w 18 18 17 17 @1v,4 18 18 w x 19 19 18 18 x x 1a 1a 19 19 @2b,4 1a 1a x y z z 1a 1a y n 2b 2179oz 0 d r 2a8yub 0 d s 1ewgud 0 e s 187aap 0 e t 1f94c6 0 f t 1lyeac 0 f u 1o7qqs 0 g u 1hcqvf 0 g v 16ww2d 0 h v 1bxl5u 0 h w 2gahxr 0 i w 2diji4 0 i x 1x8ox4 0 j x 1qrmwj 0 j y 1qnwg9 0 k y 1ugur9 0 k z 20jjdn 0 l z 1z96ta 0 l 10 1yzc9j 0 m 10 1z1hjl 0 m 11 1z20vo 0 n 11 1z1tny 0 n 12 1z1sqm 0 o 12 1z1og2 0 o 13 1z1le6 0 p 13 1z17zi 0 p 14 1z2ar7 0 q 14 1z8w0u 0 q r hu3we 0 0 r dex23 0 0 s gnx52 0 0 15 124ydm 0 1 s 1386va 0 1 16 ni75r 0 1 15 wly8n 0 2 s if2r7 0 2 t trzea 0 2 16 5p31y 0 3 t 6w6jy 0 3 u 5s2oz 0 3 16 19zx2u 0 4 u 1jdumu 0 4 17 1ldu1q 0 4 16 4ofcr 0 5 u 3wmtt 0 5 v 3nlm0 0 5 17 ldw5v 0 6 v 17lvrp 0 6 w 13307j 0 6 17 qn88o 0 7 w c2tts 0 7 18 q9bnv 0 7 17 bdngp 0 8 w g3j5c 0 8 x f6y7k 0 8 18 fq4m5 0 9 x aim5a 0 9 19 94tel 0 9 18 k6dr5 0 a x cskjy 0 a 1a bz4rw 0 a 19 noct0 0 b x dxrmc 0 b y ikaot 0 b 1a d8105 0 c y kc6wi 0 c z eziib 0 c 1a 4tqce 2 d 3fm9m 1 e 26mre 1 f 1lxya 1 g 4krgw 1 h 85akk 2 i 1kf6o 1 j 33kzk 1 k 2rd8 1 l wr7h 1 m v9g9 1 n vcl9 1 o vk4m 1 p s1qy 1 q 7igd 3 14gn5b 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 47 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 47 code = true := by native_decide

theorem sound : ∃ p : FanPacket 47, CompactData.parse code (readFan 47) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block005
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block006","import DiskCovering.N26.Residual.FanTopology\n",2688]
section

namespace DiskCovering.N26.Residual.B14.Block006

/-- window, original cyclic data [1, 2, 2, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w 1a 1a 19 19 @13,4 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 10 10 1b 1b z 10 1c 1c 1b 1b @1v,4 1c 1c 10 11 1d 1d 1c 1c @25,4 1d 1d 11 12 13 13 1d 1d 12 13 1e 1e 1d 1d @2j,4 1e 1e 13 14 1f 1f 1e 1e @2t,4 1f 1f 14 15 16 16 1f 1f 15 j 2n 25lq4f 0 h v 2i6tmv 0 h w 196fi2 0 i w 1361qv 0 i x 1enq2n 0 j x 1msxuw 0 j y 1l45v2 0 k y 1cxnka 0 k z 12xnmd 0 l z 193zsy 0 l 10 2j7n7w 0 m 10 2cfg6m 0 m 11 1nm2ft 0 n 11 1hv1ea 0 n 12 1gwsqb 0 o 12 1mduqm 0 o 13 2bbm7a 0 p 13 28kge4 0 p 14 1wem7u 0 q 14 1sm59x 0 q 15 1flknj 0 r 15 1khdd4 0 r 16 28kshw 0 s 16 22rwj3 0 s 17 21uaj5 0 t 17 2218gt 0 t 18 2238ym 0 u 18 225mvp 0 u v ef57s 0 0 v 9abpg 0 0 w dg5om 0 0 19 13x07p 0 1 w 14syve 0 1 1a li91w 0 1 19 12rm9f 0 2 w jys4e 0 2 x zas3x 0 2 1a hsql 0 3 x kdcf 0 3 y gfv9 0 3 1a 1ij9be 0 4 y 1ym09g 0 4 1b 1vmlsr 0 4 1a seld 0 5 y o3mb 0 5 z o2l3 0 5 1b hmwwr 0 6 z txb1j 0 6 10 r8ws0 0 6 1b 1ee9k8 0 7 10 vm097 0 7 1c 1g2vth 0 7 1b il0k 0 8 10 krhp 0 8 11 km1z 0 8 1c 19y2fi 0 9 11 17v8fl 0 9 1d vz629 0 9 1c cl3m8 0 a 11 860lo 0 a 12 a2v7x 0 a 1d 9il4h 0 b 12 eov4p 0 b 13 br4z4 0 b 1d 16ktka 0 c 13 tx7g1 0 c 1e 16hfr3 0 c 1d 1d3xk 0 d 13 1gf5m 0 d 14 1d2tf 0 d 1e 14olwr 0 e 14 11zqte 0 e 1f u5vyd 0 e 1e 3qbb1 0 f 14 2grle 0 f 15 2sqw9 0 f 1f lmyoy 0 g 15 14m9e5 0 g 16 xktbv 0 g 1f 61w6k 2 h 4veoz 1 i 1rn25 1 j 2ddwo 1 k 537tw 1 l 9p39l 2 m 40ywh 1 n 4ccq5 1 o 468lt 2 p 2ppg3 1 q 48jan 1 r 1s5jn 2 s 1r57v 1 t 1kmem 1 u 19pr 3 ysnnq 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,11,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 52 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 52 code = true := by native_decide

theorem sound : ∃ p : FanPacket 52, CompactData.parse code (readFan 52) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block006
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block007","import DiskCovering.N26.Residual.FanTopology\n",2615]
section

namespace DiskCovering.N26.Residual.B14.Block007

/-- window, original cyclic data [1, 2, 2, 1, 2, 0, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v 19 19 18 18 @13,4 19 19 v w x x 19 19 w x 1a 1a 19 19 @1h,4 1a 1a x y z z 1a 1a y z 1b 1b 1a 1a @1v,4 1b 1b z 10 1c 1c 1b 1b @25,4 1c 1c 10 11 12 12 1c 1c 11 12 1d 1d 1c 1c 12 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 240hm6 0 g u 2fxno0 0 g v 1b9tn8 0 h v 14omdt 0 h w 1f2m6n 0 i w 1ncttz 0 i x 1m9lms 0 j x 1e1zb5 0 j y 141mr1 0 k y 1a4uoy 0 k z 2if69s 0 l z 28rscc 0 l 10 1xdqdl 0 m 10 1sy1hm 0 m 11 1p892w 0 n 11 1z767m 0 n 12 25nrdd 0 o 12 1v7eyb 0 o 13 1r851j 0 p 13 1uyur1 0 p 14 219n71 0 q 14 1zung5 0 q 15 1zk01h 0 r 15 1zmakm 0 r 16 1zmw19 0 s 16 1zn3mn 0 s 17 1zlkov 0 t 17 1zfqvk 0 t u f6h68 0 0 u ac5oz 0 0 v ejbf3 0 0 18 15ja3o 0 1 v 15pkce 0 1 19 nmtmw 0 1 18 zvuxc 0 2 v jnsaw 0 2 w x3yxo 0 2 19 1md2z 0 3 w 1v897 0 3 x 1kt4v 0 3 19 1ieh6q 0 4 x 1uh2n1 0 4 1a 1t3yg4 0 4 19 23xeo 0 5 x 1s7jk 0 5 y 1syym 0 5 1a itbew 0 6 y wvikx 0 6 z u4oiq 0 6 1a 19x54w 0 7 z rjagt 0 7 1b 1a75lb 0 7 1a 397qk 0 8 z 458ss 0 8 10 40rmd 0 8 1b ywfnu 0 9 10 smmk0 0 9 1c re6x8 0 9 1b 8r7vs 0 a 10 6f41a 0 a 11 6d3mb 0 a 1c djiqw 0 b 11 nwov9 0 b 12 k5q5o 0 b 1c nfuem 0 c 12 de2vr 0 c 1d h4z66 0 c 1c m40pn 0 d 12 g3kg8 0 d 1e cz3l4 0 d 1d ionym 0 e 12 aszqy 0 e 13 fx8t7 0 e 1e elj8f 0 f 13 l80cb 0 f 14 ga5cz 0 f 1e 65qlq 2 g 482dv 1 h 1jak0 1 i 1ugdz 1 j 4pot6 1 k 7kmqt 2 l 3620t 1 m lyjf 1 n 15hbd 2 o 39eh8 1 p 6s3h 1 q 13em8 1 r 11ntf 1 s 15wub 1 t 3fqb 3 138tj2 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block007
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block008","import DiskCovering.N26.Residual.FanTopology\n",2607]
section

namespace DiskCovering.N26.Residual.B14.Block008

/-- window, original cyclic data [1, 2, 2, 1, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v 19 19 18 18 @13,4 19 19 v w x x 19 19 w x 1a 1a 19 19 @1h,4 1a 1a x y z z 1a 1a y z 1b 1b 1a 1a @1v,4 1b 1b z 10 1c 1c 1b 1b @25,4 1c 1c 10 11 1d 1d 1c 1c @2f,4 1d 1d 11 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 21i98f 0 g u 2cerqj 0 g v 1bzomg 0 h v 155gmd 0 h w 1ekk17 0 i w 1lou33 0 i x 1nld51 0 j x 1gmkfu 0 j y 141nem 0 k y 19e18m 0 k z 2dpi9p 0 l z 24iqrt 0 l 10 20t13t 0 m 10 20qapl 0 m 11 1zqmpk 0 n 11 224iqt 0 n 12 1pzk0b 0 o 12 1m6np8 0 o 13 1oq4sb 0 p 13 1smpq8 0 p 14 1yr8eh 0 q 14 1wtka0 0 q 15 1wekwe 0 r 15 1wi2wm 0 r 16 1wj3hi 0 s 16 1wjotf 0 s 17 1wg7bb 0 t 17 1w2v0p 0 t u fa4j0 0 0 u aswda 0 0 v ey42j 0 0 18 15pccm 0 1 v 158fal 0 1 19 opxp3 0 1 18 wo17l 0 2 v iqxmc 0 2 w uabow 0 2 19 260uf 0 3 w 2llx8 0 3 x 27yxl 0 3 19 1edj6f 0 4 x 1lun6a 0 4 1a 1oysq9 0 4 19 1nfl2 0 5 x 1e99y 0 5 y 1b5ed 0 5 1a mfhox 0 6 y 1bc4kf 0 6 z 176ycf 0 6 1a oalhg 0 7 z beduf 0 7 1b o8x1e 0 7 1a eqmj3 0 8 z nbtrx 0 8 10 lwo3v 0 8 1b 48b6e 0 9 10 20ett 0 9 1c 3ie8l 0 9 1b ohhf4 0 a 10 oa6es 0 a 11 mg6re 0 a 1c 273ka 0 b 11 1pah9 0 b 1d 19f5w 0 b 1c quq8g 0 c 11 lqond 0 c 12 o5eid 0 c 1d d1orh 0 d 12 clxei 0 d 1e 79i5m 0 d 1d tbt3y 0 e 12 goafc 0 e 13 nx6xn 0 e 1e d2mmr 0 f 13 mkkh3 0 f 14 iam2e 0 f 1e 5ox5p 2 g 429co 1 h 2cgtu 1 i 1ma1c 1 j 4swjx 1 k 5k5z3 2 l d6ki 1 m tnnv 2 n 35vgj 1 o 2mtc4 1 p 7kp4 2 q 1056l 1 r xc18 1 s 16k7q 1 t 2xty 3 15sfhz 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block008
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block009","import DiskCovering.N26.Residual.FanTopology\n",2614]
section

namespace DiskCovering.N26.Residual.B14.Block009

/-- window, original cyclic data [2, 1, 1, 2, 0, 2, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v w w 18 18 v w 19 19 18 18 @17,4 19 19 w x 1a 1a 19 19 @1h,4 1a 1a x y 1b 1b 1a 1a @1r,4 1b 1b y z 10 10 1b 1b z 10 1c 1c 1b 1b 10 10 1d 1d 1c 1c @2b,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 1tevpc 0 g u 1pcvri 0 g v 1mtrwz 0 h v 1qruv9 0 h w 23vlab 0 i w 229jlr 0 i x 20rws0 0 j x 20qblg 0 j y 1ugwm6 0 k y 1qmil3 0 k z 21zey0 0 l z 2i4pha 0 l 10 1kbt3w 0 m 10 1bdyk0 0 m 11 1kj4o0 0 n 11 1qtcz3 0 n 12 1q29d3 0 o 12 1kx5k8 0 o 13 18ewq1 0 p 13 1etgol 0 p 14 289j7n 0 q 14 1yq2ow 0 q 15 1x8mak 0 r 15 1xnbke 0 r 16 1xq23z 0 s 16 1xll7q 0 s 17 1y0mz2 0 t 17 202glq 0 t u nryfu 0 0 u dz704 0 0 v j6rsb 0 0 18 hkgm1 0 1 v u4syk 0 1 w oemxm 0 1 18 eczsf 0 2 w 80cgn 0 2 19 dppy2 0 2 18 mb546 0 3 w rbrrs 0 3 x oscrm 0 3 19 4d4c5 0 4 x 2rycn 0 4 1a 385lx 0 4 19 sjs4e 0 5 x q3zdw 0 5 y q1j6k 0 5 1a 6pyal 0 6 y 5zz2z 0 6 1b 4dy26 0 6 1a suzya 0 7 y klxrg 0 7 z lqhj8 0 7 1b 6jbw8 0 8 z agl76 0 8 10 8yse7 0 8 1b k6311 0 9 10 d8qe9 0 9 1c eurnl 0 9 1b wuyis 0 a 10 p9sg9 0 a 1d gukz3 0 a 1c 12f0m1 0 b 10 juxi6 0 b 11 yzv0t 0 b 1d 31i83 0 c 11 3kunt 0 c 12 2r8dd 0 c 1d 19l5e6 0 d 12 1gjla0 0 d 1e 1egf1e 0 d 1d 40t8m 0 e 12 388hf 0 e 13 3alja 0 e 1e p66n6 0 f 13 1gfivs 0 f 14 1co09i 0 f 1e 28vce 1 g 2s9vh 1 h 1y53i 2 i mp3h 2 j 3cqmc 1 k 50to3 2 l 2149t 1 m 1ywm9 1 n 1dy4a 1 o 30adi 1 p 4lskj 2 q r79y 1 r k0gw 1 s orj8 2 t 4m4n 3 17fmqr 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block009
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block010","import DiskCovering.N26.Residual.FanTopology\n",2540]
section

namespace DiskCovering.N26.Residual.B14.Block010

/-- window, original cyclic data [2, 2, 1, 1, 2, 2]. -/
def code : CompactData.Payload := ⟨489, "e f g g h h i i j j k k l l m m n n o o p p q q r r s s f e t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 t 19 t u u 17 17 t u v v 17 17 u v 18 18 17 17 @17,4 18 18 v w x x 18 18 w x 19 19 18 18 @1l,4 19 19 x y 1a 1a 19 19 @1v,4 1a 1a y z 1b 1b 1a 1a @25,4 1b 1b z 10 11 11 1b 1b 10 11 1c 1c 1b 1b @2j,4 1c 1c 11 12 13 13 1c 1c 12 l 2h 1i2clw 0 f t 1ct7k9 0 f u 1ktn8k 0 g u 1pzydi 0 g v 1nplx4 0 h v 1i2jj1 0 h w 1d238e 0 i w 1idpdx 0 i x 2etu6b 0 j x 28wbp7 0 j y 28wbp7 0 k y 2etu6b 0 k z 1idpdx 0 l z 1d238e 0 l 10 1i2jj1 0 m 10 1nplx4 0 m 11 1pzydi 0 n 11 1ktn8k 0 n 12 1ct7k9 0 o 12 1i2clw 0 o 13 2i6uq6 0 p 13 28ptj3 0 p 14 27kw23 0 q 14 27tdeq 0 q 15 27tdeq 0 r 15 27kw23 0 r 16 28ptj3 0 s 16 2i6uq6 0 s t 1kmx9v 0 0 t mh2z5 0 0 u 1eqgdn 0 0 17 86i9e 0 1 u 9spp7 0 1 v 6w71s 0 1 17 11kv80 0 2 v 1hnpsc 0 2 18 1fv2w0 0 2 17 b8wvz 0 3 v 918ck 0 3 w 882zd 0 3 18 hv3m2 0 4 w zagox 0 4 x udw21 0 4 18 v71dt 0 5 x h4j53 0 5 19 xvmxk 0 5 18 csmqw 0 6 x gmope 0 6 y dae08 0 6 19 iadgf 0 7 y ea9mn 0 7 1a ea9mn 0 7 19 gmope 0 8 y csmqw 0 8 z dae08 0 8 1a v71dt 0 9 z xvmxk 0 9 1b h4j53 0 9 1a zagox 0 a z hv3m2 0 a 10 udw21 0 a 1b 918ck 0 b 10 b8wvz 0 b 11 882zd 0 b 1b 11kv80 0 c 11 1fv2w0 0 c 1c 1hnpsc 0 c 1b 9spp7 0 d 11 86i9e 0 d 12 6w71s 0 d 1c mh2z5 0 e 12 1kmx9v 0 e 13 1eqgdn 0 e 1c 36qba 1 f 1noyz 1 g 2ila1 1 h 3nuki 1 i 4ftwm 2 j 4ftwm 2 k 3nuki 1 l 2ila1 1 m 1noyz 1 n 36qba 1 o 41snm 2 p 1jd8g 1 q 1jd8g 1 r 41snm 2 s d8v9 3 w3rdu 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,4,15⟩,⟨4,16,15⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,10,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 49 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 49 code = true := by native_decide

theorem sound : ∃ p : FanPacket 49, CompactData.parse code (readFan 49) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block010
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block011","import DiskCovering.N26.Residual.FanTopology\n",2684]
section

namespace DiskCovering.N26.Residual.B14.Block011

/-- window, original cyclic data [2, 1, 1, 2, 1, 2, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 @17,4 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 11 11 1c 1c 10 11 1d 1d 1c 1c @25,4 1d 1d 11 12 1e 1e 1d 1d @2f,4 1e 1e 12 13 14 14 1e 1e 13 14 1f 1f 1e 1e @2t,4 1f 1f 14 15 16 16 1f 1f 15 j 2n 1vludc 0 h v 1s377m 0 h w 1o5ehr 0 i w 1rt4w6 0 i x 24orei 0 j x 23date 0 j y 24qc7a 0 k y 280nff 0 k z 1jzppk 0 l z 1f7zle 0 l 10 1sg09l 0 m 10 1wp4hv 0 m 11 28pmjv 0 n 11 2hwz41 0 n 12 1ab5ge 0 o 12 140tlp 0 o 13 1e8nw7 0 p 13 1lzyjf 0 p 14 1qe56m 0 q 14 1j9f4w 0 q 15 149sbh 0 r 15 1ac5q8 0 r 16 2d506t 0 s 16 20lvtb 0 s 17 1yusg4 0 t 17 1z86ss 0 t 18 1zomed 0 u 18 21cdhd 0 u v l0thb 0 0 v c1us0 0 0 w gm1e1 0 0 19 hm5fn 0 1 w vmlqn 0 1 x pbrfl 0 1 19 9tbvy 0 2 x 5cr34 0 2 1a 9fl4q 0 2 19 mkczk 0 3 x rks9b 0 3 y owup7 0 3 1a 2aee6 0 4 y 1nbk1 0 4 1b 1hhvj 0 4 1a qu8an 0 5 y k1let 0 5 z oj7br 0 5 1b d9leu 0 6 z d24ur 0 6 1c 73oc3 0 6 1b 137vmq 0 7 z l2bnz 0 7 10 w2pfn 0 7 1c 1smr2 0 8 10 2o98c 0 8 11 1ywxf 0 8 1c 16tc3j 0 9 11 w222r 0 9 1d 11agms 0 9 1c 16ogs 0 a 11 zrlh 0 a 12 160xr 0 a 1d 1d8mb8 0 b 12 1dl7hv 0 b 1e vj16w 0 b 1d tsccf 0 c 12 i6wm2 0 c 13 r7jzb 0 c 1e x9bp 0 d 13 14wk6 0 d 14 zc1v 0 d 1e 1ila9l 0 e 14 1ovx6e 0 e 1f 1v3e9p 0 e 1e idbm 0 f 14 g11c 0 f 15 ev32 0 f 1f qb2zc 0 g 15 1op1xu 0 g 16 1kqth8 0 g 1f 2laiv 1 h 379ni 1 i 1hi3c 2 j 2wpa9 2 k 4jmsw 1 l 2oe7h 1 m 7step 2 n 4tknc 1 o 2cht7 1 p g9a5 1 q 3sxs1 1 r 5la6e 2 s 1c80p 1 t 11el 2 u 15n8 3 13qmbg 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,11,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 52 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 52 code = true := by native_decide

theorem sound : ∃ p : FanPacket 52, CompactData.parse code (readFan 52) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block011
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block012","import DiskCovering.N26.Residual.FanTopology\n",2527]
section

namespace DiskCovering.N26.Residual.B14.Block012

/-- window, original cyclic data [0, 2, 2, 1, 2, 0, 2]. -/
def code : CompactData.Payload := ⟨489, "e f g g h h i i j j k k l l m m n n o o p p q q r r s s f e t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 t 19 t 18 18 17 17 t t u u 18 18 t u v v 18 18 u v 19 19 18 18 @1d,4 19 19 v w x x 19 19 w x 1a 1a 19 19 @1r,4 1a 1a x y 1b 1b 1a 1a @21,4 1b 1b y z 10 10 1b 1b z 10 1c 1c 1b 1b 10 10 1d 1d 1c 1c @2l,4 1d 1d 10 11 12 12 1d 1d 11 l 2h 1bs8p7 0 f t 14jn2t 0 f u 1gdy51 0 g u 1ohmfc 0 g v 1lrj0w 0 h v 1dtc39 0 h w 12m0ur 0 i w 18hna5 0 i x 2k01dn 0 j x 29itw3 0 j y 1zgo8f 0 k y 1uzsyd 0 k z 1n7vef 0 l z 1xdcuh 0 l 10 26tkiq 0 m 10 1vpaad 0 m 11 1rdic0 0 n 11 1v4thv 0 n 12 20xr1h 0 o 12 1zmdnw 0 o 13 1zcca6 0 p 13 1zeh8h 0 p 14 1zf625 0 q 14 1zfw7s 0 q 15 1zbvi3 0 r 15 1yus4z 0 r 16 20og3j 0 s 16 2eal25 0 s t zsjbh 0 0 @4,4 18 j01nl 0 0 17 14x5we 0 1 t l5z4g 0 1 u 122tu0 0 1 18 8h0b 0 2 u 9kk5 0 2 v 7wsy 0 2 18 1jgsa6 0 3 v 1wkvzf 0 3 19 1sk08z 0 3 18 d0zj 0 4 v arvs 0 4 w b4ax 0 4 19 j2n34 0 5 w wi9b3 0 5 x tnoyr 0 5 19 1cfagx 0 6 x thlvh 0 6 1a 1cfbi9 0 6 19 hohz 0 7 x mio9 0 7 y lwsd 0 7 1a 13ygla 0 8 y vzsrz 0 8 1b udtzy 0 8 1a 3ehwf 0 9 y 2hizj 0 9 z 2iafi 0 9 1b fjcni 0 a z r2dxh 0 a 10 n0iu0 0 a 1b mjfg2 0 b 10 d3dqj 0 b 1c g8axk 0 b 1b mh146 0 c 10 g6jw3 0 c 1d d2i9j 0 c 1c hypzy 0 d 10 aaywg 0 d 11 fin86 0 d 1d eh022 0 e 11 kr3j3 0 e 12 fzyyl 0 e 1d 3s0et 1 f 1cm2o 1 g 26d64 1 h 55z7z 1 i 7u5f0 2 j 30svz 1 k za0y 1 l 1hi90 2 m 3bnop 1 n 9ptb 1 o 1448t 1 p 124ap 1 q 1dlqt 1 r 60ht9 2 s ka4 3 13d9ed 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 50 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 50 code = true := by native_decide

theorem sound : ∃ p : FanPacket 50, CompactData.parse code (readFan 50) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block012
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block013","import DiskCovering.N26.Residual.FanTopology\n",2690]
section

namespace DiskCovering.N26.Residual.B14.Block013

/-- window, original cyclic data [2, 1, 1, 2, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 @17,4 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 11 11 1c 1c 10 11 1d 1d 1c 1c @25,4 1d 1d 11 12 13 13 1d 1d 12 13 1e 1e 1d 1d @2j,4 1e 1e 13 14 1f 1f 1e 1e @2t,4 1f 1f 14 15 16 16 1f 1f 15 j 2n 1tg3zt 0 h v 1pqgto 0 h w 1o467i 0 i w 1rm417 0 i x 24er78 0 j x 23335w 0 j y 281i4w 0 k y 2haiyz 0 k z 18fnof 0 l z 13bdxl 0 l 10 1ftsb0 0 m 10 1n5b7z 0 m 11 1kjfpr 0 n 11 1d2eub 0 n 12 141fdy 0 o 12 1a9p9i 0 o 13 2gskbj 0 p 13 28t16c 0 p 14 1u3t73 0 q 14 1pvxn8 0 q 15 1g0yu8 0 r 15 1l5l49 0 r 16 24r9zn 0 s 16 1zjzrf 0 s 17 1ymc7i 0 t 17 1yqjtu 0 t 18 1z7ri4 0 u 18 21boz2 0 u v n8kic 0 0 v daqcf 0 0 w ifse8 0 0 19 fhi04 0 1 w r7nmi 0 1 x lm0hs 0 1 19 dsm5k 0 2 x 7pu1n 0 2 1a dag21 0 2 19 jewar 0 3 x ncgpt 0 3 y ktmel 0 3 1a 9jn7x 0 4 y 79n76 0 4 1b 5hdtt 0 4 1a ixbiw 0 5 y bxffx 0 5 z hr5fi 0 5 1b qz7fs 0 6 z qycwh 0 6 1c cdzf1 0 6 1b 1bna17 0 7 z lzhk7 0 7 10 1794fe 0 7 1c 19jaz 0 8 10 1h1t9 0 8 11 15b37 0 8 1c 1f71v4 0 9 11 1tfekq 0 9 1d 1p5t0f 0 9 1c 2imtp 0 a 11 239un 0 a 12 25mcn 0 a 1d hl5fa 0 b 12 txdn8 0 b 13 rftcr 0 b 1d 1bkuu0 0 c 13 tfvhu 0 c 1e 1bzkwm 0 c 1d 2b8vm 0 d 13 2rd4y 0 d 14 2q7l8 0 d 1e 14tn0e 0 e 14 zp1mr 0 e 1f tqwm3 0 e 1e 84n4g 0 f 14 5e0ik 0 f 15 6c5hk 0 f 1f kf7bw 0 g 15 11g3f0 0 g 16 vki9y 0 g 1f 2x7cs 1 h 3ck1f 1 i 15czf 2 j 6hfek 2 k 53lnv 1 l 1macg 1 m 2kbog 1 n 4qvz7 1 o 7zps5 2 p 2io7g 1 q 3ohs7 1 r 1s05b 2 s 1ew3w 1 t 2jt9 2 u 32ek 3 12t6fr 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,11,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 52 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 52 code = true := by native_decide

theorem sound : ∃ p : FanPacket 52, CompactData.parse code (readFan 52) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block013
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block014","import DiskCovering.N26.Residual.FanTopology\n",2529]
section

namespace DiskCovering.N26.Residual.B14.Block014

/-- window, original cyclic data [2, 1, 2, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨489, "e f g g h h i i j j k k l l m m n n o o p p q q r r s s f e t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 t 19 t u u 17 17 t u v v 17 17 u v 18 18 17 17 @17,4 18 18 v w 19 19 18 18 @1h,4 19 19 w x y y 19 19 x y 1a 1a 19 19 @1v,4 1a 1a y z 10 10 1a 1a z 10 1b 1b 1a 1a @29,4 1b 1b 10 11 1c 1c 1b 1b @2j,4 1c 1c 11 12 13 13 1c 1c 12 l 2h 1k0imv 0 f t 1f1d0w 0 f u 1tnt87 0 g u 1xpmqn 0 g v 2a2pnq 0 h v 2kld9w 0 h w 17eu8k 0 i w 11im78 0 i x 1cbyxh 0 j x 1larwt 0 j y 1larwt 0 k y 1cbyxh 0 k z 11im78 0 l z 17eu8k 0 l 10 2kld9w 0 m 10 2a2pnq 0 m 11 1xpmqn 0 n 11 1tnt87 0 n 12 1f1d0w 0 o 12 1k0imv 0 o 13 28ola1 0 p 13 22riav 0 p 14 21t61w 0 q 14 220rmb 0 q 15 220rmb 0 r 15 21t61w 0 r 16 22riav 0 s 16 28ola1 0 s t 155jcd 0 0 t mckdt 0 0 u xyidn 0 0 17 yxco 0 1 u 1h6qe 0 1 v 1477z 0 1 17 1842z5 0 2 v vlbgm 0 2 18 13goe9 0 2 17 a5me 0 3 v 8e08 0 3 w 9mvb 0 3 18 1ebnpf 0 4 w 1gijxf 0 4 19 usfib 0 4 18 w4aew 0 5 w ij2ub 0 5 x tf7qh 0 5 19 7d6j 0 6 x 8gfy 0 6 y 79bz 0 6 19 1lrk9f 0 7 y 21cwys 0 7 1a 21cwys 0 7 19 8gfy 0 8 y 7d6j 0 8 z 79bz 0 8 1a ij2ub 0 9 z w4aew 0 9 10 tf7qh 0 9 1a 1ebnpf 0 a 10 usfib 0 a 1b 1gijxf 0 a 1a 8e08 0 b 10 a5me 0 b 11 9mvb 0 b 1b 1842z5 0 c 11 13goe9 0 c 1c vlbgm 0 c 1b 1h6qe 0 d 11 yxco 0 d 12 1477z 0 d 1c mckdt 0 e 12 155jcd 0 e 13 xyidn 0 e 1c 4d97r 1 f 2hxmn 1 g 8j853 2 h 5avh2 1 i 1udyy 1 j 1udyy 1 k 5avh2 1 l 8j853 2 m 2hxmn 1 n 4d97r 1 o 1vsb5 2 p 1pcjs 1 q 1pcjs 1 r 1vsb5 2 s gyu 3 z3ghm 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,7,17⟩,⟨7,18,17⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,10,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 49 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 49 code = true := by native_decide

theorem sound : ∃ p : FanPacket 49, CompactData.parse code (readFan 49) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block014
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block015","import DiskCovering.N26.Residual.FanTopology\n",2611]
section

namespace DiskCovering.N26.Residual.B14.Block015

/-- window, original cyclic data [2, 0, 2, 2, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v w w 18 18 v w 19 19 18 18 w w 1a 1a 19 19 @1d,4 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @1r,4 1b 1b y z 10 10 1b 1b z 10 1c 1c 1b 1b @25,4 1c 1c 10 11 1d 1d 1c 1c @2f,4 1d 1d 11 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 1t0www 0 g u 1p43pu 0 g v 1vgw2l 0 h v 2d9u2s 0 h w 1lx9e6 0 i w 1aumi6 0 i x 1k6rz8 0 j x 1q3pbr 0 j y 1nst8i 0 k y 1im4rh 0 k z 15czni 0 l z 1amaqz 0 l 10 2d5cv6 0 m 10 25rk2y 0 m 11 21yhp1 0 n 11 23jszy 0 n 12 1pcavi 0 o 12 1lidpe 0 o 13 1pq0ym 0 p 13 1tllpt 0 p 14 1xux1o 0 q 14 1w9m8j 0 q 15 1vwvb9 0 r 15 1w02kp 0 r 16 1w0dni 0 s 16 1vyddr 0 s 17 1w5yoy 0 t 17 1x3bb5 0 t u kj5pr 0 0 u g033e 0 0 v gikpp 0 0 18 a2ais 0 1 v gzo7i 0 1 w fxe2h 0 1 18 n6gx4 0 2 w dmczt 0 2 19 hdp4q 0 2 18 vcr5b 0 3 w nz148 0 3 1a fvbvm 0 3 19 12im4x 0 4 w jh2dm 0 4 x 106yvu 0 4 1a 19atb 0 5 x 1f8zt 0 5 y 13rkn 0 5 1a 19g6xr 0 6 y 1hfw7v 0 6 1b 1eol6u 0 6 1a 1ceu0 0 7 y 122ho 0 7 z 1170c 0 7 1b mm8ze 0 8 z 1avp3t 0 8 10 162eto 0 8 1b lxmoh 0 9 10 agt22 0 9 1c li8k2 0 9 1b fpz4l 0 a 10 nzg8z 0 a 11 mywqw 0 a 1c 5m1am 0 b 11 389nr 0 b 1d 454f4 0 b 1c qqo8o 0 c 11 m10uj 0 c 12 oyjdp 0 c 1d bc7wd 0 d 12 aozlq 0 d 1e 6771j 0 d 1d w9jkr 0 e 12 i73zy 0 e 13 qiw8o 0 e 1e c6aod 0 f 13 kzph4 0 f 14 h2q4s 0 f 1e 36uhz 1 g 52648 2 h 13dpb 1 i 2ep92 1 j 2j3vs 1 k 4tod7 1 l 5un4j 2 m 1vruv 2 n 368jt 1 o 2dh0n 1 p 76cl 2 q smxh 1 r rtd0 1 s 6uem 1 t 1tj3 3 179b80 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block015
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block016","import DiskCovering.N26.Residual.FanTopology\n",2607]
section

namespace DiskCovering.N26.Residual.B14.Block016

/-- window, original cyclic data [2, 1, 1, 1, 1, 2, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v w w 18 18 v w 19 19 18 18 @17,4 19 19 w x 1a 1a 19 19 @1h,4 1a 1a x y 1b 1b 1a 1a @1r,4 1b 1b y z 1c 1c 1b 1b @21,4 1c 1c z 10 1d 1d 1c 1c @2b,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 1rafdx 0 g u 1n0pxf 0 g v 1n6n2u 0 h v 1r18d3 0 h w 22u7ht 0 i w 20qcuq 0 i x 20v1p4 0 j x 2032bb 0 j y 209zii 0 k y 213bzq 0 k z 23nxk4 0 l z 2a8exh 0 l 10 1g3fsn 0 m 10 1aenzr 0 m 11 1hpbys 0 n 11 1o4zh9 0 n 12 1pg289 0 o 12 1jneln 0 o 13 1ahj5g 0 p 13 1gor5h 0 p 14 27z3wo 0 q 14 1z8k0b 0 q 15 1xx21z 0 r 15 1y9wi7 0 r 16 1ybzai 0 s 16 1y6qil 0 s 17 1ypwk4 0 t 17 21i7hi 0 t u rqkbn 0 0 u gapfa 0 0 v mfifz 0 0 18 fs5xd 0 1 v ppxul 0 1 w kf7g8 0 1 18 j5i1r 0 2 w bo1em 0 2 19 irmvc 0 2 18 k6dtk 0 3 w o9moc 0 3 x l1qh5 0 3 19 8vqlp 0 4 x 5kwog 0 4 1a 75ysw 0 4 19 nfep4 0 5 x nofm3 0 5 y kecbo 0 5 1a 60wvl 0 6 y 48vwe 0 6 1b 48sfm 0 6 1a nfb2i 0 7 y n4dyw 0 7 z k4j9b 0 7 1b aystz 0 8 z 957en 0 8 1c 67x14 0 8 1b lcvpp 0 9 z fkdd4 0 9 10 j2rjk 0 9 1c sd3th 0 a 10 ssqt5 0 a 1d eukz9 0 a 1c 11b0q9 0 b 10 jrnd3 0 b 11 xe66e 0 b 1d 736y3 0 c 11 8rp2c 0 c 12 71hct 0 c 1d 16vbe9 0 d 12 1dxi6y 0 d 1e 1em9lz 0 d 1d 8guy2 0 e 12 6zed2 0 e 13 6xty2 0 e 1e npzq4 0 f 13 1ep4fr 0 f 14 1aznj3 0 f 1e 2ejte 1 g 2nc33 1 h 19bd4 2 i h44d 1 j f79f 1 k 4ehfn 2 l 3k1f8 1 m 1ra94 1 n 10dmg 1 o 2kd1e 1 p 475xj 2 q rwcv 1 r mf61 1 s 126be 2 t 9g77 3 16m5b5 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block016
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block017","import DiskCovering.N26.Residual.FanTopology\n",2759]
section

namespace DiskCovering.N26.Residual.B14.Block017

/-- window, original cyclic data [0, 2, 2, 1, 2, 1, 2, 1]. -/
def code : CompactData.Payload := ⟨543, "e i j j k k l l m m n n o o p p q q r r s s t t u u v v i e w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 w 1i w 1b 1b 1a 1a w w x x 1b 1b w x y y 1b 1b x y 1c 1c 1b 1b @1d,4 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c @1r,4 1d 1d 10 11 1e 1e 1d 1d @21,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e @2f,4 1f 1f 13 14 1g 1g 1f 1f @2p,4 1g 1g 14 15 16 16 1g 1g 15 16 1h 1h 1g 1g @33,4 1h 1h 16 i 2q 1buy21 0 i w 154bl5 0 i x 1gj9us 0 j x 1obh71 0 j y 1lbx79 0 k y 1dl2gz 0 k z 144lmb 0 l z 1ae8iy 0 l 10 2ioczp 0 m 10 2cjv82 0 m 11 1nlpk9 0 n 11 1hv2t9 0 n 12 1hcans 0 o 12 1mwg99 0 o 13 2bcn3u 0 p 13 29rmkf 0 p 14 1rys0a 0 q 14 1n0a9v 0 q 15 1hrfu4 0 r 15 1ncfq8 0 r 16 281z8a 0 s 16 22tuob 0 s 17 22k5gw 0 t 17 22ce9h 0 t 18 227lsp 0 u 18 21tu8j 0 u 19 23hw6e 0 v 19 2gx8eq 0 v w y4pbi 0 0 @4,4 1b h1m9b 0 0 1a 160su2 0 1 w ki0oj 0 1 x 12dtnc 0 1 1b s6rt 0 2 x vwrf 0 2 y oyer 0 2 1b 1gsjga 0 3 y 1wovpd 0 3 1c 1s3exe 0 3 1b 1hh4j 0 4 y 18f5v 0 4 z 18wf4 0 4 1c h7guq 0 5 z t1azt 0 5 10 q9q84 0 5 1c 1dsfj8 0 6 10 vitzn 0 6 1d 1fc20n 0 6 1c ves3 0 7 10 yuk7 0 7 11 ymbg 0 7 1d 19cioz 0 8 11 17fw6n 0 8 1e vt3k4 0 8 1d dfo1l 0 9 11 8pzyb 0 9 12 arltc 0 9 1e 9ghqm 0 a 12 ekxwb 0 a 13 bodci 0 a 1e 16vztd 0 b 13 udubt 0 b 1f 16mm2x 0 b 1e 1ryy0 0 c 13 1u8k1 0 c 14 1rfpt 0 c 1f 15lxaw 0 d 14 142r5w 0 d 1g ugucd 0 d 1f 8xqot 0 e 14 5x5rx 0 e 15 6vbe9 0 e 1g duicv 0 f 15 n44ta 0 f 16 innxr 0 f 1g uk32w 0 g 16 jlwun 0 g 1h uv6nk 0 g 1g cz3yq 0 h 16 g2na2 0 h 17 edens 0 h 1h 446cw 1 i 1muyv 1 j 2l3r8 1 k 4xf00 1 l 9gbme 2 m 3yxbz 1 n 45tta 1 o 4yie1 2 p 3kbt6 1 q 40l16 1 r 1x7e2 2 s 1dzwe 1 t 1t9k1 1 u 5n360 2 v 2252 3 z1aiq 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, CompactData.parse code (readFan 54) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block017
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block018","import DiskCovering.N26.Residual.FanTopology\n",2524]
section

namespace DiskCovering.N26.Residual.B14.Block018

/-- window, original cyclic data [0, 2, 2, 1, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨489, "e f g g h h i i j j k k l l m m n n o o p p q q r r s s f e t u u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 t 19 t 18 18 17 17 t t u u 18 18 t u v v 18 18 u v 19 19 18 18 @1d,4 19 19 v w x x 19 19 w x 1a 1a 19 19 @1r,4 1a 1a x y 1b 1b 1a 1a @21,4 1b 1b y z 1c 1c 1b 1b @2b,4 1c 1c z 10 1d 1d 1c 1c @2l,4 1d 1d 10 11 12 12 1d 1d 11 l 2h 1e56io 0 f t 16jjil 0 f u 1g9j9n 0 g u 1n0yr0 0 g v 1nr3tm 0 h v 1h6ug1 0 h w 14lj3t 0 i w 19y045 0 i x 2dnftb 0 j x 24pbcv 0 j y 213p17 0 k y 210tod 0 k z 2010ef 0 l z 22fcah 0 l 10 1q6b4d 0 m 10 1mcwi6 0 m 11 1owyej 0 n 11 1sudo1 0 n 12 1z19jz 0 o 12 1x2vyw 0 o 13 1wnr5d 0 p 13 1wra11 0 p 14 1wscox 0 q 14 1wt2to 0 q 15 1wowl6 0 r 15 1w87t3 0 r 16 1xx3zo 0 s 16 29dojf 0 s t zssfx 0 0 @4,4 18 k94cn 0 0 17 zpk2v 0 1 t jmo83 0 1 u x94a8 0 1 18 23yqm 0 2 u 2i1vt 0 2 v 23fca 0 2 18 1d9193 0 3 v 1kyphl 0 3 19 1mly9r 0 3 18 1scqi 0 4 v 1hg06 0 4 w 1eldd 0 4 19 me8ep 0 5 w 1azrr4 0 5 x 16o5ip 0 5 19 o1223 0 6 x bcas7 0 6 1a nz8h4 0 6 19 f0n3g 0 7 x nllnw 0 7 y m4tr2 0 7 1a 462ei 0 8 y 1zp6a 0 8 1b 3gadr 0 8 1a on3xt 0 9 y ofkd6 0 9 z mllz7 0 9 1b 277g0 0 a z 1pe0p 0 a 1c 19es8 0 a 1b r0dta 0 b z lufgk 0 b 10 oahgz 0 b 1c d4qiq 0 c 10 cp0na 0 c 1d 7b6vl 0 c 1c thul6 0 d 10 grpam 0 d 11 o1uw1 0 d 1d d5fb8 0 e 11 mpyt9 0 e 12 ieyrn 0 e 1d 3c2k2 1 f 274p3 1 g 1t9i2 1 h 4reic 1 i 5hp1k 2 j aa8w 1 k wmmc 2 l 34526 1 m 2kt7e 1 n ac16 2 o xrdc 1 p utf2 1 q 15zdy 1 r 55i2y 2 s 3070 3 160fkq 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 50 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 50 code = true := by native_decide

theorem sound : ∃ p : FanPacket 50, CompactData.parse code (readFan 50) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block018
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block019","import DiskCovering.N26.Residual.FanTopology\n",2839]
section

namespace DiskCovering.N26.Residual.B14.Block019

/-- window, original cyclic data [2, 1, 1, 2, 1, 1, 2, 2]. -/
def code : CompactData.Payload := ⟨561, "e j k k l l m m n n o o p p q q r r s s t t u u v v w w j e x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a x 1l x y y 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b @17,4 1c 1c z 10 1d 1d 1c 1c @1h,4 1d 1d 10 11 1e 1e 1d 1d @1r,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e @25,4 1f 1f 13 14 1g 1g 1f 1f @2f,4 1g 1g 14 15 1h 1h 1g 1g @2p,4 1h 1h 15 16 17 17 1h 1h 16 17 1i 1i 1h 1h @33,4 1i 1i 17 18 19 19 1i 1i 18 h 2t 1sm6a0 0 j x 1ojolg 0 j y 1n2kej 0 k y 1qz7rq 0 k z 23lobn 0 l z 22b9jh 0 l 10 219ufh 0 m 10 21u7w8 0 m 11 1sge44 0 n 11 1ogc0m 0 n 12 1opov2 0 o 12 1smcxx 0 o 13 21yzjw 0 p 13 21huo9 0 p 14 261j7s 0 q 14 2cngvj 0 q 15 1dey22 0 r 15 17t0mn 0 r 16 1ipq11 0 s 16 1p0dff 0 s 17 1pugop 0 t 17 1k7onh 0 t 18 188tsl 0 u 18 1ekta4 0 u 19 28s301 0 v 19 1z0ngi 0 v 1a 1y14hy 0 w 1a 20qjjk 0 w x p6yhw 0 0 x etdaz 0 0 y k8ohf 0 0 1b gtf44 0 1 y s3ldq 0 1 z mg0j4 0 1 1b gaim9 0 2 z 9jwev 0 2 1c fmged 0 2 1b l9nsa 0 3 z pdef4 0 3 10 msqcx 0 3 1c 8haz6 0 4 10 61u6j 0 4 1d 62zx8 0 4 1c q8rm9 0 5 10 lvhb0 0 5 11 n63c5 0 5 1d fwvky 0 6 11 fh7t8 0 6 1e 9krx5 0 6 1d obak6 0 7 11 eis53 0 7 12 ipjgk 0 7 1e e3kh7 0 8 12 ndz2f 0 8 13 hwjz6 0 8 1e gmpq8 0 9 13 a89s3 0 9 1f g6o9t 0 9 1e kze3d 0 a 13 orlzp 0 a 14 ltsim 0 a 1f cfjkj 0 b 14 9f1ze 0 b 1g 7yecl 0 b 1f kqf94 0 c 14 evk8n 0 c 15 j84pq 0 c 1g r1fn5 0 d 15 r0tov 0 d 1h dy7j2 0 d 1g 15uhkc 0 e 15 lsy0n 0 e 16 11l754 0 e 1h 3e2in 0 f 16 46gqm 0 f 17 3bi2v 0 f 1h 1aj3zq 0 g 17 1hblyk 0 g 1i 1hxhdy 0 g 1h 4h8dr 0 h 17 3pcr8 0 h 18 3o25w 0 h 1i p1h5s 0 i 18 1hcgix 0 i 19 1dnklc 0 i 1i 2dxl1 1 j 2ru6w 1 k 1xcfi 2 l 19hlb 2 m 32u3g 1 n 33h1l 1 o 17o7i 2 p 5nwff 2 q 44h2r 1 r 1rxn5 1 s 14xuz 1 t 304mw 1 u 4hjj5 2 v g4fb 2 w 4yf6 3 1698yj 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, CompactData.parse code (readFan 55) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block019
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block020","import DiskCovering.N26.Residual.FanTopology\n",2847]
section

namespace DiskCovering.N26.Residual.B14.Block020

/-- window, original cyclic data [2, 1, 2, 1, 2, 0, 2, 2]. -/
def code : CompactData.Payload := ⟨561, "e j k k l l m m n n o o p p q q r r s s t t u u v v w w j e x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a x 1l x y y 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b @17,4 1c 1c z 10 1d 1d 1c 1c @1h,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d @1v,4 1e 1e 12 13 1f 1f 1e 1e @25,4 1f 1f 13 14 15 15 1f 1f 14 15 1g 1g 1f 1f 15 15 1h 1h 1g 1g @2p,4 1h 1h 15 16 17 17 1h 1h 16 17 1i 1i 1h 1h @33,4 1i 1i 17 18 19 19 1i 1i 18 h 2t 1n9sl1 0 j x 1i79yl 0 j y 1pzxdc 0 k y 1u91h9 0 k z 274y8p 0 l z 27rohe 0 l 10 1qxrky 0 m 10 1lwgnh 0 m 11 1iuphl 0 n 11 1o28hf 0 n 12 287js3 0 o 12 25j8c6 0 o 13 1xbz18 0 p 13 1sxvqw 0 p 14 1xf12m 0 q 14 2dsbvx 0 q 15 1nkmfe 0 r 15 1dbrll 0 r 16 1ljrlb 0 s 16 1rjgrv 0 s 17 1qe765 0 t 17 1ljukn 0 t 18 18xvmi 0 u 18 1f06ve 0 u 19 2aho8e 0 v 19 20ngja 0 v 1a 202tmp 0 w 1a 25amqu 0 w x 10go1j 0 0 x k2xda 0 0 y unop8 0 0 1b 80hg3 0 1 y c654v 0 1 z 9jjed 0 1 1b zqfci 0 2 z qbebr 0 2 1c x5p9o 0 2 1b 7xmus 0 3 z 7pgzx 0 3 10 7r8pg 0 3 1c 10fzs6 0 4 10 yxl4c 0 4 1d qc4ex 0 4 1c emzvw 0 5 10 9hnhf 0 5 11 bir1e 0 5 1d e53oe 0 6 11 n87al 0 6 12 isaig 0 6 1d tzj9p 0 7 12 jnchy 0 7 1e t7wj7 0 7 1d clh27 0 8 12 ehpca 0 8 13 dlsue 0 8 1e mq0nw 0 9 13 j3j0t 0 9 1f i33iy 0 9 1e hwpar 0 a 13 dov60 0 a 14 dddtq 0 a 1f 9wx3d 0 b 14 gh5ai 0 b 15 ehx1q 0 b 1f lenec 0 c 15 d0xe7 0 c 1g gi59t 0 c 1f v5zli 0 d 15 onkzq 0 d 1h fhxcn 0 d 1g 11gw7j 0 e 15 ivpzw 0 e 16 y89ju 0 e 1h 36g8d 0 f 16 3ooki 0 f 17 2r3ov 0 f 1h 17tsyq 0 g 17 1fyvbx 0 g 1i 1domqx 0 g 1h 3w9ug 0 h 17 33e3x 0 h 18 31pdb 0 h 1i olpxf 0 i 18 1h6fcx 0 i 19 1ckdc4 0 i 1i 34tld 1 j 28wkq 1 k 3xou0 2 l 34mo7 1 m 3j7kx 1 n 3f6fs 2 o 2wrne 1 p 448v0 2 q 188ho 1 r 27eup 1 s 1pq4l 1 t 3cc4z 1 u 49fte 2 v 1pjxa 2 w 4rmv 3 146nz8 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, CompactData.parse code (readFan 55) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block020
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block021","import DiskCovering.N26.Residual.FanTopology\n",2614]
section

namespace DiskCovering.N26.Residual.B14.Block021

/-- window, original cyclic data [2, 1, 2, 1, 0, 2, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v w w 18 18 v w 19 19 18 18 @17,4 19 19 w x 1a 1a 19 19 @1h,4 1a 1a x y z z 1a 1a y z 1b 1b 1a 1a @1v,4 1b 1b z 10 1c 1c 1b 1b 10 10 1d 1d 1c 1c @2b,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 1op07r 0 g u 1k1g5z 0 g v 1nyhwx 0 h v 1sbj25 0 h w 23gbl7 0 i w 22rwai 0 i x 1s7oua 0 j x 1np3iu 0 j y 1jtzae 0 k y 1np1ht 0 k z 2al5vv 0 l z 2i50v0 0 l 10 1m72hn 0 m 10 1e6r9q 0 m 11 1k2qgu 0 n 11 1pv4lf 0 n 12 1ooley 0 o 12 1k3aao 0 o 13 1bqxdx 0 p 13 1hnhjs 0 p 14 28nvkv 0 q 14 20guac 0 q 15 1z8kum 0 r 15 1zjxhb 0 r 16 1zl6sm 0 s 16 1zei8c 0 s 17 2050qc 0 t 17 24bxbi 0 t u y4iq5 0 0 u iyd83 0 0 v sgan4 0 0 18 ck4ab 0 1 v it4wb 0 1 w ep3j7 0 1 18 t29oa 0 2 w mnroe 0 2 19 sbmwa 0 2 18 eq4nn 0 3 w elsql 0 3 x dym08 0 3 19 s6vf9 0 4 x rzgp7 0 4 1a mitw6 0 4 19 gob18 0 5 x b24jq 0 5 y cattd 0 5 1a grf0a 0 6 y t8543 0 6 z mx1bl 0 6 1a jtlwq 0 7 z afxsx 0 7 1b if8vi 0 7 1a e9aa9 0 8 z h68oi 0 8 10 glcro 0 8 1b e5c1l 0 9 10 a3vb4 0 9 1c 8gj59 0 9 1b tml52 0 a 10 lw1pn 0 a 1d e7r41 0 a 1c 10ediv 0 b 10 i3wph 0 b 11 w2nop 0 b 1d 6xbny 0 c 11 88ggu 0 c 12 5xox9 0 c 1d 11uxal 0 d 12 1ayx2a 0 d 1e 1928kc 0 d 1d 9opk9 0 e 12 7pzgv 0 e 13 7najj 0 e 1e mvuzz 0 f 13 1dbzkg 0 f 14 18z0ax 0 f 1e 2ng1w 1 g 24gdc 1 h 2uzrf 2 i 2t1j4 1 j 3vlmo 1 k 7vsti 2 l 24xzx 1 m 2blpw 1 n 1ufpy 1 o 2pkry 1 p 3s7ma 2 q y7tt 1 r usme 1 s 1nvze 2 t 9od7 3 14p8gj 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block021
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block022","import DiskCovering.N26.Residual.FanTopology\n",2682]
section

namespace DiskCovering.N26.Residual.B14.Block022

/-- window, original cyclic data [1, 2, 1, 1, 0, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w 1a 1a 19 19 @13,4 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 1d 1d 1c 1c 10 10 1e 1e 1d 1d @27,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1wle0e 0 h v 1zqfq5 0 h w 1sg743 0 i w 1mo9k7 0 i x 1g3196 0 j x 1l9wga 0 j y 21fv2l 0 k y 1xlm7y 0 k z 21fupq 0 l z 26vdrw 0 l 10 1qverh 0 m 10 1jd9lp 0 m 11 1n0wm7 0 n 11 1s835i 0 n 12 22rxs0 0 o 12 24cxch 0 o 13 1rbgfm 0 p 13 1mgj6f 0 p 14 1fk0xs 0 q 14 1l8sv5 0 q 15 1ynhc3 0 r 15 1u8gap 0 r 16 1tbw01 0 s 16 1tkqzo 0 s 17 1tndpf 0 t 17 1to3h4 0 t 18 1tisid 0 u 18 1syv5f 0 u v gyl0m 0 0 v ff28v 0 0 w gw1ym 0 0 19 ysu35 0 1 w wh7ib 0 1 1a oetcx 0 1 19 bmt20 0 2 w 7iuq8 0 2 x 9m36c 0 2 1a her94 0 3 x svrga 0 3 y odtf5 0 3 1a l0gwa 0 4 y d2wgt 0 4 1b kpv2k 0 4 1a jmcr1 0 5 y p683i 0 5 z ni60q 0 5 1b 7jaef 0 6 z 5bx95 0 6 1c 68kjg 0 6 1b k5cb9 0 7 z jq46e 0 7 10 kuuzt 0 7 1c 9ae99 0 8 10 7vlde 0 8 1d 5talw 0 8 1c ut4cu 0 9 10 koup7 0 9 1e j06gv 0 9 1d m706v 0 a 10 daxum 0 a 11 ij9hm 0 a 1e 74fvt 0 b 11 acvr7 0 b 12 83asm 0 b 1e yb8u6 0 c 12 pgm08 0 c 1f uityz 0 c 1e 9dbic 0 d 12 98ubo 0 d 13 9u0ds 0 d 1f 11p7ck 0 e 13 xn8p7 0 e 1g q0jla 0 e 1f d5z2z 0 f 13 8lh9v 0 f 14 b3hxr 0 f 1g jpedk 0 g 14 xzffw 0 g 15 tupmf 0 g 1g 1l0xv 2 h 25g3q 1 i 3n9s7 1 j 1oqqp 2 k 3e5wm 2 l 2j9ed 1 m 39f6e 1 n 3ke14 2 o 21h2n 1 p 2stfc 1 q 21h35 2 r kcqc 1 s dsli 1 t qyy1 1 u 2uzq 3 1an4w4 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block022
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block023","import DiskCovering.N26.Residual.FanTopology\n",2844]
section

namespace DiskCovering.N26.Residual.B14.Block023

/-- window, original cyclic data [2, 0, 2, 2, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨561, "e j k k l l m m n n o o p p q q r r s s t t u u v v w w j e x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a x 1l x y y 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b z z 1d 1d 1c 1c @1d,4 1d 1d z 10 11 11 1d 1d 10 11 1e 1e 1d 1d @1r,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e @25,4 1f 1f 13 14 1g 1g 1f 1f @2f,4 1g 1g 14 15 16 16 1g 1g 15 16 1h 1h 1g 1g @2t,4 1h 1h 16 17 1i 1i 1h 1h @33,4 1i 1i 17 18 19 19 1i 1i 18 h 2t 1v72k3 0 j x 1rsffe 0 j y 1yixdq 0 k y 2e3fan 0 k z 1n29pl 0 l z 1d5fsz 0 l 10 1l2qgs 0 m 10 1scrfr 0 m 11 1m7iob 0 n 11 1fnyp3 0 n 12 19wwxd 0 o 12 1g8e9l 0 o 13 2ebdiq 0 p 13 2a8oe1 0 p 14 1ox2d9 0 q 14 1jpoya 0 q 15 1iugwc 0 r 15 1o3wi2 0 r 16 28qqfj 0 s 16 26wvi5 0 s 17 1uceyd 0 t 17 1qc69s 0 t 18 1k8bgi 0 u 18 1otbnx 0 u 19 27wf9x 0 v 19 234kuf 0 v 1a 22o6us 0 w 1a 24j62s 0 w x nwrt3 0 0 x hf0vf 0 0 y hkmrc 0 0 1b am5j6 0 1 y hj66g 0 1 z f130a 0 1 1b kkiku 0 2 z cpjnd 0 2 1c gfgnl 0 2 1b viftw 0 3 z q1zbn 0 3 1d f1igg 0 3 1c 1318t1 0 4 z jh2u7 0 4 10 zj8ei 0 4 1d 4691e 0 5 10 4nhsm 0 5 11 3hkx9 0 5 1d 1971jm 0 6 11 1m4s3n 0 6 1e 1gostq 0 6 1d 8lw4n 0 7 11 6rgjq 0 7 12 74q4i 0 7 1e gqq91 0 8 12 rxt0v 0 8 13 ot6io 0 8 1e 17p8kl 0 9 13 txom9 0 9 1f 19aykp 0 9 1e 5jn35 0 a 13 61blw 0 a 14 5wath 0 a 1f 12dgg6 0 b 14 11mw1c 0 b 1g tm0wf 0 b 1f i1xyd 0 c 14 bu0fa 0 c 15 e77ke 0 c 1g d8f0p 0 d 15 kxf1w 0 d 16 gpdme 0 d 1g yoq9h 0 e 16 pkm4u 0 e 1h zc2uv 0 e 1g 9jkxx 0 f 16 a36mt 0 f 17 9d1l0 0 f 1h vulos 0 g 17 uumn7 0 g 1i p79az 0 g 1h f2qls 0 h 17 a48l3 0 h 18 bc2ja 0 h 1i jo37s 0 i 18 10l6ec 0 i 19 u3n8w 0 i 1i 370uv 1 j 4flps 2 k 18jrh 1 l 1ah3n 1 m 2icxe 1 n 3n1to 1 o 7nx5r 2 p 35gp1 1 q 3a2ub 1 r 45yld 2 s 2bf7r 1 t 321fe 1 u 1oib8 2 v 3q13 1 w 7atd 3 11c4j8 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, CompactData.parse code (readFan 55) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block023
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block024","import DiskCovering.N26.Residual.FanTopology\n",2840]
section

namespace DiskCovering.N26.Residual.B14.Block024

/-- window, original cyclic data [1, 2, 1, 2, 1, 1, 2, 2]. -/
def code : CompactData.Payload := ⟨561, "e j k k l l m m n n o o p p q q r r s s t t u u v v w w j e x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a x 1l x y y 1b 1b x y 1c 1c 1b 1b @13,4 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c @1h,4 1d 1d 10 11 1e 1e 1d 1d @1r,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e @25,4 1f 1f 13 14 1g 1g 1f 1f @2f,4 1g 1g 14 15 1h 1h 1g 1g @2p,4 1h 1h 15 16 17 17 1h 1h 16 17 1i 1i 1h 1h @33,4 1i 1i 17 18 19 19 1i 1i 18 h 2t 20azhj 0 j x 25t6bf 0 j y 1lqq39 0 k y 1fpdlp 0 k z 1kef85 0 l z 1pmlew 0 l 10 27nq88 0 m 10 25shji 0 m 11 1uzqjj 0 n 11 1quhe7 0 n 12 1dkqht 0 o 12 1i6lh7 0 o 13 27kywx 0 p 13 245ehh 0 p 14 27anb2 0 q 14 2fsu2b 0 q 15 18bkd4 0 r 15 13dvnc 0 r 16 1gya8s 0 s 16 1mnosv 0 s 17 1nupvj 0 t 17 1imna2 0 t 18 143hig 0 u 18 1a1d7p 0 u 19 2avywm 0 v 19 1z7t1v 0 v 1a 1xjcl5 0 w 1a 1xuy9v 0 w x fu5j8 0 0 x cyq0g 0 0 y ex7uk 0 0 1b x75nc 0 1 y wjbw6 0 1 1c lnmp1 0 1 1b lzf75 0 2 y dlah2 0 2 z ia0we 0 2 1c 68kq7 0 3 z 9ct9p 0 3 10 7hrw0 0 3 1c 16yym9 0 4 10 ukzvp 0 4 1d 14lorq 0 4 1c 1xokw 0 5 10 201g6 0 5 11 1ynas 0 5 1d 15bgmv 0 6 11 11vfhz 0 6 1e ultms 0 6 1d 24yoc 0 7 11 1f5t9 0 7 12 1lh2p 0 7 1e kqmws 0 8 12 11zvs9 0 8 13 v39tq 0 8 1e ez1kg 0 9 13 89upg 0 9 1f eq7h2 0 9 1e hkbnp 0 a 13 n12kf 0 a 14 l3sl3 0 a 1f 8guqn 0 b 14 636nd 0 b 1g 53vsu 0 b 1f k8unx 0 c 14 cuqav 0 c 15 j2no0 0 c 1g nzw8f 0 d 15 nwpxq 0 d 1h b7hr3 0 d 1g 1c3yos 0 e 15 m9koi 0 e 16 172vvn 0 e 1h dn9k 0 f 16 gt1y 0 f 17 cmtq 0 f 1h 1bjhrx 0 g 17 1lkx7p 0 g 1i 1lyouu 0 g 1h h27y 0 h 17 e61w 0 h 18 dd8k 0 h 1i p93lc 0 i 18 1lxzsh 0 i 19 1hrtjr 0 i 1i 2bqq4 2 j 3uxri 1 k 3lhxg 1 l 3cucs 2 m 308a2 1 n 4wnkd 1 o 2q6ps 2 p 62i0k 2 q 5ct0m 1 r 2jmhd 1 s 1uraf 1 t 42phd 1 u 4xp68 2 v 1m8zj 1 w syr 3 132mdf 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, CompactData.parse code (readFan 55) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block024
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block025","import DiskCovering.N26.Residual.FanTopology\n",2684]
section

namespace DiskCovering.N26.Residual.B14.Block025

/-- window, original cyclic data [1, 1, 0, 2, 2, 1, 2, 1]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w 1a 1a 19 19 @13,4 1a 1a w x 1b 1b 1a 1a x x 1c 1c 1b 1b @1j,4 1c 1c x y z z 1c 1c y z 1d 1d 1c 1c @1x,4 1d 1d z 10 11 11 1d 1d 10 11 1e 1e 1d 1d @2b,4 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 14 14 1f 1f 13 14 1g 1g 1f 1f @2z,4 1g 1g 14 j 2n 1v6ug1 0 h v 1wex5v 0 h w 26uj7d 0 i w 2h9xty 0 i x 1kgf12 0 j x 1chp7t 0 j y 1j9uym 0 k y 1qbhi7 0 k z 1l8v4s 0 l z 1ez26w 0 l 10 1al7hb 0 m 10 1gze3i 0 m 11 2ap9n1 0 n 11 26xwd2 0 n 12 1oyzvo 0 o 12 1jsova 0 o 13 1j33gl 0 p 13 1oo2y2 0 p 14 22xzno 0 q 14 1ypduw 0 q 15 1zr2b3 0 r 15 1zfl3i 0 r 16 1zdcmn 0 s 16 1zdnhw 0 s 17 1zed8j 0 t 17 1zgkdf 0 t 18 1z553d 0 u 18 1xo575 0 u v e7zfe 0 0 v l0s7y 0 0 w fbsy7 0 0 19 djn8c 0 1 w 85g52 0 1 1a brx6g 0 1 19 gbch0 0 2 w hu47p 0 2 x h8x24 0 2 1a cq3f5 0 3 x 9lqiz 0 3 1b 7erkn 0 3 1a uyqiy 0 4 x n5r9g 0 4 1c eqnys 0 4 1b 11yn9a 0 5 x irpzg 0 5 y xxlbj 0 5 1c 63f7c 0 6 y 6zkyu 0 6 z 56vja 0 6 1c 15q12z 0 7 z 1hbdnv 0 7 1d 1cl713 0 7 1c b44t1 0 8 z 8quvm 0 8 10 9dffk 0 8 1d gplmt 0 9 10 rxv0d 0 9 11 p45f2 0 9 1d 14sksq 0 a 11 rsut7 0 a 1e 15ozqy 0 a 1d 8x8rm 0 b 11 9rnbl 0 b 12 9ltu8 0 b 1e ysmw8 0 c 12 xem7d 0 c 1f r46mj 0 c 1e jcg37 0 d 12 cvr2k 0 d 13 fd2tz 0 d 1f e93q9 0 e 13 mp7rx 0 e 14 ihfop 0 e 1f tp42r 0 f 14 lgj6m 0 f 1g u8irl 0 f 1f h3g4t 0 g 14 jg9m7 0 g 15 hlol3 0 g 1g 2bat3 1 h 6bb7v 2 i 2b3my 1 j 1kymh 1 k 2gblm 1 l 36uk7 1 m 6xsnd 2 n 2tru8 1 o 2q4mm 1 p 1ulh9 2 q lh2i 1 r se8r 1 s qfnn 1 t 1nod5 1 u 9l9e 3 14n9cy 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,17,16⟩,⟨2,3,17⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block025
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block026","import DiskCovering.N26.Residual.FanTopology\n",2680]
section

namespace DiskCovering.N26.Residual.B14.Block026

/-- window, original cyclic data [1, 2, 1, 1, 2, 1, 0, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w 1a 1a 19 19 @13,4 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 1d 1d 1c 1c @21,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d @2f,4 1e 1e 12 13 1f 1f 1e 1e 13 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1vp0sr 0 h v 1xzono 0 h w 1vbmif 0 i w 1psie1 0 i x 1esrs8 0 j x 1jx7i8 0 j y 23jqsu 0 k y 212o7y 0 k z 1yl0c3 0 l z 1yul4x 0 l 10 1pyx5a 0 m 10 1lmzrp 0 m 11 1m2mj9 0 n 11 1prhqn 0 n 12 22i8qg 0 o 12 27i5ln 0 o 13 1v0ic8 0 p 13 1n4mbk 0 p 14 1myb6m 0 q 14 1rs8ti 0 q 15 1tgqbu 0 r 15 1sl9ao 0 r 16 1sd5i1 0 s 16 1sfdi4 0 s 17 1sggc4 0 t 17 1si61k 0 t 18 1sb0ev 0 u 18 1rkejr 0 u v gvhgu 0 0 v fvng5 0 0 w h3vf6 0 0 19 zaozg 0 1 w w6lcg 0 1 1a ozygz 0 1 19 74m3g 0 2 w 4nb36 0 2 x 5tjv1 0 2 1a l5bxk 0 3 x 10bgbd 0 3 y uu9mm 0 3 1a egkk0 0 4 y 8bs6z 0 4 1b dh4n9 0 4 1a mbnv7 0 5 y s113o 0 5 z rskzf 0 5 1b 5b4y2 0 6 z 3oe1u 0 6 1c 3psgt 0 6 1b thoir 0 7 z ndmcy 0 7 10 s1j9c 0 7 1c erlnq 0 8 10 e3r56 0 8 1d 8fi3h 0 8 1c osfpy 0 9 10 e2zw0 0 9 11 k9sc9 0 9 1d d7hfy 0 a 11 mhjuj 0 a 12 i3bg9 0 a 1d hbyi2 0 b 12 a9xrn 0 b 1e futnq 0 b 1d hexzq 0 c 12 kv3kn 0 c 13 l6t1j 0 c 1e dhjcm 0 d 13 a3yby 0 d 1f 7tam6 0 d 1e rajtn 0 e 13 gubrt 0 e 1g h1fxb 0 e 1f mdmrp 0 f 13 ddpoy 0 f 14 jcq8q 0 f 1g cokiy 0 g 14 jf6ih 0 g 15 g2qaq 0 g 1g 16qid 2 h 1nu3b 1 i 3t2nx 1 j 3fm49 2 k 1l5tf 2 l 37c1i 1 m 3jsj2 1 n 4lvw1 2 o x19x 1 p 2nvmc 1 q b8tx 2 r 9tv6 1 s 775r 1 t ob8t 1 u 1nxs 3 1ch2j0 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block026
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block027","import DiskCovering.N26.Residual.FanTopology\n",2678]
section

namespace DiskCovering.N26.Residual.B14.Block027

/-- window, original cyclic data [1, 2, 1, 0, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w 1a 1a 19 19 @13,4 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b z z 1d 1d 1c 1c @1x,4 1d 1d z 10 1e 1e 1d 1d @27,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1vpzhq 0 h v 1yp3p2 0 h w 1qc987 0 i w 1kuhnk 0 i x 1htugb 0 j x 1m3fye 0 j y 23jgra 0 k y 23fay5 0 k z 23a3u7 0 l z 239lm5 0 l 10 1mbyj0 0 m 10 1i3do2 0 m 11 1kk6mc 0 n 11 1pmhta 0 n 12 22bh9j 0 o 12 22u3a8 0 o 13 1q8gc0 0 p 13 1lh6pi 0 p 14 1ib8og 0 q 14 1ne36w 0 q 15 1zg8fi 0 r 15 1vnnud 0 r 16 1uwo2t 0 s 16 1v3mvv 0 s 17 1v5kdf 0 t 17 1v57hw 0 t 18 1v4phb 0 u 18 1v2297 0 u v jdgyz 0 0 v i1d43 0 0 w imso0 0 0 19 tk1cs 0 1 w sz9yj 0 1 1a mtad1 0 1 19 hv0t2 0 2 w bqhwo 0 2 x edwhg 0 2 1a g60dl 0 3 x qrqz3 0 3 y m08gi 0 3 1a lroai 0 4 y decfp 0 4 1b lmogd 0 4 1a fapr4 0 5 y inuqo 0 5 z gt1tm 0 5 1b fx5qr 0 6 z bsa80 0 6 1c 9oa9r 0 6 1b fxpmn 0 7 z 9oo6y 0 7 1d bskji 0 7 1c ir616 0 8 z fcyrx 0 8 10 guk3c 0 8 1d lpyvq 0 9 10 lm9sz 0 9 1e devt7 0 9 1d q3xif 0 a 10 fpju4 0 a 11 lbr6v 0 a 1e c0og6 0 b 11 ig8cv 0 b 12 eq7mi 0 b 1e u4eo7 0 c 12 mkf1r 0 c 1f sfv89 0 c 1e egvmh 0 d 12 enrfx 0 d 13 ewv6v 0 d 1f ulfrk 0 e 13 scknx 0 e 1g mn6zl 0 e 1f jue99 0 f 13 d4p6f 0 f 14 gc8r9 0 f 1g ihdfq 0 g 14 w46aa 0 g 15 rln2e 0 g 1g 1e34k 2 h 2anf6 1 i 3ldp4 1 j 3134o 2 k 2x3hn 2 l 3m6gl 1 m 2ncyr 1 n 3v0ww 2 o 1zvx5 1 p 2dbh6 1 q 1q8ki 2 r jaza 1 s ei4v 1 t gj62 1 u 91gx 3 19ja1v 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block027
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block028","import DiskCovering.N26.Residual.FanTopology\n",2764]
section

namespace DiskCovering.N26.Residual.B14.Block028

/-- window, original cyclic data [1, 1, 1, 2, 1, 2, 2, 1]. -/
def code : CompactData.Payload := ⟨543, "e i j j k k l l m m n n o o p p q q r r s s t t u u v v i e w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 w 1i w x x 1a 1a w x 1b 1b 1a 1a @13,4 1b 1b x y 1c 1c 1b 1b @1d,4 1c 1c y z 1d 1d 1c 1c @1n,4 1d 1d z 10 11 11 1d 1d 10 11 1e 1e 1d 1d @21,4 1e 1e 11 12 1f 1f 1e 1e @2b,4 1f 1f 12 13 14 14 1f 1f 13 14 1g 1g 1f 1f @2p,4 1g 1g 14 15 16 16 1g 1g 15 16 1h 1h 1g 1g @33,4 1h 1h 16 i 2q 1wg5cj 0 i w 1ykk55 0 i x 21bzwb 0 j x 21jlo6 0 j y 2451u4 0 k y 27c7lp 0 k z 1kff9d 0 l z 1fn41a 0 l 10 1r70lf 0 m 10 1viy6b 0 m 11 28eo7a 0 n 11 2hwqw4 0 n 12 19kjxb 0 o 12 13a896 0 o 13 1ddspq 0 p 13 1lxzvf 0 p 14 1nla11 0 q 14 1ey3ig 0 q 15 13vqr2 0 r 15 1agguj 0 r 16 2fzpcb 0 s 16 23p1yq 0 s 17 1yn0ug 0 t 17 1yvptx 0 t 18 1yymaz 0 u 18 1z18cn 0 u 19 1ym5w8 0 v 19 1wxu4f 0 v w ce3tf 0 0 w lq4hi 0 0 x h1z2i 0 0 1a 9b9z0 0 1 x 53unr 0 1 1b 8st6b 0 1 1a ns0pw 0 2 x res2t 0 2 y oblps 0 2 1b 3e6vp 0 3 y 2jmkl 0 3 1c 266os 0 3 1b pw9q6 0 4 y jg4lo 0 4 z nn1yx 0 4 1c ewt53 0 5 z enofb 0 5 1d 80p1e 0 5 1c 10s9kv 0 6 z jxb6o 0 6 10 u30hk 0 6 1d 2zbej 0 7 10 4fray 0 7 11 3af0r 0 7 1d 15rrl1 0 8 11 vclpq 0 8 1e 10e985 0 8 1d 1sn8j 0 9 11 1hq39 0 9 12 1ruja 0 9 1e 1d6k2m 0 a 12 1dlssr 0 a 1f uypi5 0 a 1e utpi8 0 b 12 ij5iy 0 b 13 siis0 0 b 1f 16beq 0 c 13 1dt1g 0 c 14 17sxt 0 c 1f 1kei6i 0 d 14 1tzdgj 0 d 1g 1wbh3n 0 d 1f 110uw 0 e 14 wids 0 e 15 von7 0 e 1g k5zn9 0 f 15 10gn6r 0 f 16 xthdo 0 f 1g 15tphg 0 g 16 nws3z 0 g 1h 15t418 0 g 1g a4ybh 0 h 16 eysqb 0 h 17 eg5gl 0 h 1h 1yjci 1 i 5rzx 2 j 2qeon 2 k 4gahr 1 l 2tfe3 1 m 82i25 2 n 4rd4f 1 o 1u3ge 1 p 1btce 1 q 4bk1d 1 r 6bpmi 2 s 17y9l 1 t zspx 1 u 254if 1 v 1yau 3 13p9mr 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, CompactData.parse code (readFan 54) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block028
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block029","import DiskCovering.N26.Residual.FanTopology\n",2761]
section

namespace DiskCovering.N26.Residual.B14.Block029

/-- window, original cyclic data [2, 1, 0, 2, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨543, "e i j j k k l l m m n n o o p p q q r r s s t t u u v v i e w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 w 1i w x x 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @17,4 1b 1b y z 1c 1c 1b 1b z z 1d 1d 1c 1c @1n,4 1d 1d z 10 11 11 1d 1d 10 11 1e 1e 1d 1d @21,4 1e 1e 11 12 1f 1f 1e 1e @2b,4 1f 1f 12 13 14 14 1f 1f 13 14 1g 1g 1f 1f @2p,4 1g 1g 14 15 1h 1h 1g 1g @2z,4 1h 1h 15 16 17 17 1h 1h 16 i 2q 1saakx 0 i w 1o1utt 0 i x 1iqzqx 0 j x 1mbpep 0 j y 26c901 0 k y 2adyrl 0 k z 1s74ak 0 l z 1k05y9 0 l 10 1qi3pe 0 m 10 1venjb 0 m 11 2250yc 0 n 11 25rj8t 0 n 12 1lozzy 0 o 12 1fstkq 0 o 13 1fqxgt 0 p 13 1lhh2f 0 p 14 27vlvj 0 q 14 26livj 0 q 15 1r8c05 0 r 15 1mg9x0 0 r 16 1elphg 0 s 16 1kezho 0 s 17 1yayqg 0 t 17 1tqx9a 0 t 18 1sspy6 0 u 18 1syvsw 0 u 19 1tcwcl 0 v 19 1uops6 0 v w k562l 0 0 w bl3qp 0 0 x grkty 0 0 1a izm07 0 1 x xajb3 0 1 y rpt23 0 1 1a cru9m 0 2 y 71i4f 0 2 1b bbti5 0 2 1a ht14b 0 3 y kzd62 0 3 z lumpo 0 3 1b b0qgy 0 4 z 8e6t6 0 4 1c 5dteq 0 4 1b p45ba 0 5 z dxy26 0 5 1d fv5uo 0 5 1c qcrhz 0 6 z f8h8o 0 6 10 m6kaq 0 6 1d 4hjoo 0 7 10 69l6b 0 7 11 4pxqj 0 7 1d yfyg2 0 8 11 qg712 0 8 1e sxcv2 0 8 1d 8ar6n 0 9 11 7idnw 0 9 12 8h27v 0 9 1e 13vxly 0 a 12 10wdtm 0 a 1f r0tas 0 a 1e gplhn 0 b 12 au1ls 0 b 13 e6nz9 0 b 1f auq4w 0 c 13 gn4cl 0 c 14 e2zg7 0 c 1f 15k815 0 d 14 s2530 0 d 1g 117c3h 0 d 1f 51d0f 0 e 14 5acz2 0 e 15 5ont7 0 e 1g 15fpov 0 f 15 za80b 0 f 1h sa6w0 0 f 1g b78m1 0 g 15 7d4fr 0 g 16 9f7bx 0 g 1h k0336 0 h 16 yfcpv 0 h 17 ub4xa 0 h 1h 26j4m 1 i 3l5x4 1 j 5vjv4 2 k 278lq 1 l 32edc 1 m 3t3hf 2 n 3gm2p 1 o 3k6nu 1 p 5jne2 2 q 26k1w 1 r 2zcqf 1 s 21p6d 2 t oucb 1 u bl6u 2 v 1pv4 3 1al4uj 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, CompactData.parse code (readFan 54) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block029
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block030","import DiskCovering.N26.Residual.FanTopology\n",2762]
section

namespace DiskCovering.N26.Residual.B14.Block030

/-- window, original cyclic data [2, 0, 1, 2, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨543, "e i j j k k l l m m n n o o p p q q r r s s t t u u v v i e w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 w 1i w x x 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a y y 1c 1c 1b 1b @1d,4 1c 1c y z 1d 1d 1c 1c @1n,4 1d 1d z 10 11 11 1d 1d 10 11 1e 1e 1d 1d @21,4 1e 1e 11 12 1f 1f 1e 1e @2b,4 1f 1f 12 13 14 14 1f 1f 13 14 1g 1g 1f 1f @2p,4 1g 1g 14 15 1h 1h 1g 1g @2z,4 1h 1h 15 16 17 17 1h 1h 16 i 2q 1szgfy 0 i w 1ollnx 0 i x 1ngs1o 0 j x 1uvno6 0 j y 29yff2 0 k y 27kjh1 0 k z 1idvgf 0 l z 1dwims 0 l 10 1nu51y 0 m 10 1sjo33 0 m 11 23dew0 0 n 11 25vjwj 0 n 12 1m4q11 0 o 12 1g9s5z 0 o 13 1f5mwt 0 p 13 1kxc3f 0 p 14 27ma2o 0 q 14 265wl5 0 q 15 1qxve3 0 r 15 1m79lt 0 r 16 1f8q64 0 s 16 1kwiti 0 s 17 1ybitv 0 t 17 1txw9f 0 t 18 1t1h4d 0 u 18 1t8m4v 0 u 19 1tgr8a 0 v 19 1u23ez 0 v w hbpgl 0 0 w bcih4 0 0 x dtwmb 0 0 1a e1you 0 1 x o29wd 0 1 y kcwrl 0 1 1a nblgx 0 2 y engag 0 2 1b daeto 0 2 1a cwfa9 0 3 y 6noxq 0 3 1c 9fnq7 0 3 1b jozkj 0 4 y fog6x 0 4 z k1q6g 0 4 1c gil8f 0 5 z f3t1k 0 5 1d 8ycbe 0 5 1c yzjj5 0 6 z jiomo 0 6 10 t6ix7 0 6 1d 4qilj 0 7 10 7571j 0 7 11 5l4bt 0 7 1d 12o0rd 0 8 11 sg9r3 0 8 1e xx373 0 8 1d 6lzvp 0 9 11 69xxw 0 9 12 6w6t5 0 9 1e 1599aj 0 a 12 11y08o 0 a 1f smomw 0 a 1e fcqap 0 b 12 a2o1h 0 b 13 cywqu 0 b 1f bsii4 0 c 13 i8769 0 c 14 fgl2x 0 c 1f 142pb3 0 d 14 r0hzu 0 d 1g 109mvj 0 d 1f 67c8z 0 e 14 6jft9 0 e 15 6zdcn 0 e 1g 13ffxj 0 f 15 xtatc 0 f 1h r4xae 0 f 1g cl9l4 0 g 15 896x5 0 g 16 ajmoh 0 g 1h jgqo8 0 h 16 xp4vc 0 h 17 tiwx6 0 h 1h 2wbq8 1 i 1dr47 1 j 628gc 2 k 4klnx 1 l 2pit7 1 m 4dqnc 2 n 3diir 1 o 3lzz3 1 p 5iepr 2 q 28l6c 1 r 2y102 1 s 1w65q 2 t pywb 1 u 5b4l 1 v 2ukw 3 1a1oft 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, CompactData.parse code (readFan 54) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block030
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block031","import DiskCovering.N26.Residual.FanTopology\n",2836]
section

namespace DiskCovering.N26.Residual.B14.Block031

/-- window, original cyclic data [2, 1, 1, 2, 2, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨561, "e j k k l l m m n n o o p p q q r r s s t t u u v v w w j e x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a x 1l x y y 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b @17,4 1c 1c z 10 1d 1d 1c 1c @1h,4 1d 1d 10 11 1e 1e 1d 1d @1r,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e @25,4 1f 1f 13 14 15 15 1f 1f 14 15 1g 1g 1f 1f @2j,4 1g 1g 15 16 1h 1h 1g 1g @2t,4 1h 1h 16 17 1i 1i 1h 1h @33,4 1i 1i 17 18 19 19 1i 1i 18 h 2t 1rjtnq 0 j x 1nh9xl 0 j y 1n5zfe 0 k y 1qvfbi 0 k z 23dtfv 0 l z 22597o 0 l 10 25eyjv 0 m 10 2c00ej 0 m 11 1dj66j 0 n 11 17y5np 0 n 12 1h817l 0 o 12 1nlc5k 0 o 13 1nlc5k 0 p 13 1h817l 0 p 14 17y5np 0 q 14 1dj66j 0 q 15 2c00ej 0 r 15 25eyjv 0 r 16 22597o 0 s 16 23dtfv 0 s 17 1qvfbi 0 t 17 1n5zfe 0 t 18 1nh9xl 0 u 18 1rjtnq 0 u 19 21dx8j 0 v 19 1ynita 0 v 1a 1ynita 0 w 1a 21dx8j 0 w x qok5q 0 0 x fkvwv 0 0 y leqpb 0 0 1b fru3p 0 1 y pv45t 0 1 z kdub2 0 1 1b i63ix 0 2 z b2iob 0 2 1c hltfj 0 2 1b jbhz5 0 3 z mmofe 0 3 10 jx69a 0 3 1c dzj73 0 4 10 al879 0 4 1d 921ps 0 4 1c ji6nx 0 5 10 e2ae8 0 5 11 hr8ll 0 5 1d sl0c4 0 6 11 swiqk 0 6 1e eqbya 0 6 1d 13wgqf 0 7 11 kodlf 0 7 12 zyaxi 0 7 1e 4orqd 0 8 12 5ozeq 0 8 13 4jaje 0 8 1e 18rc9p 0 9 13 1i0xzt 0 9 1f 1i0xzt 0 9 1e 5ozeq 0 a 13 4orqd 0 a 14 4jaje 0 a 1f kodlf 0 b 14 13wgqf 0 b 15 zyaxi 0 b 1f sl0c4 0 c 15 eqbya 0 c 1g swiqk 0 c 1f e2ae8 0 d 15 ji6nx 0 d 16 hr8ll 0 d 1g dzj73 0 e 16 921ps 0 e 1h al879 0 e 1g mmofe 0 f 16 jbhz5 0 f 17 jx69a 0 f 1h i63ix 0 g 17 hltfj 0 g 1i b2iob 0 g 1h pv45t 0 h 17 fru3p 0 h 18 kdub2 0 h 1i fkvwv 0 i 18 qok5q 0 i 19 leqpb 0 i 1i 2llja 1 j 2wb8c 1 k 1lk66 2 l 5bazo 2 m 4235c 1 n 1xm02 1 o 1xm02 1 p 4235c 1 q 5bazo 2 r 1lk66 2 s 2wb8c 1 t 2llja 1 u mjn1 2 v mjn1 2 w 6ldy 3 150umo 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, CompactData.parse code (readFan 55) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block031
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block032","import DiskCovering.N26.Residual.FanTopology\n",2910]
section

namespace DiskCovering.N26.Residual.B14.Block032

/-- window, original cyclic data [2, 0, 2, 1, 1, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨579, "e k l l m m n n o o p p q q r r s s t t u u v v w w x x k e y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b y 1o y z z 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c 10 10 1e 1e 1d 1d @1d,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @1r,4 1f 1f 12 13 1g 1g 1f 1f @21,4 1g 1g 13 14 1h 1h 1g 1g @2b,4 1h 1h 14 15 1i 1i 1h 1h @2l,4 1i 1i 15 16 17 17 1i 1i 16 17 1j 1j 1i 1i @2z,4 1j 1j 17 18 1k 1k 1j 1j @39,4 1k 1k 18 19 1a 1a 1k 1k 19 g 2w 1qtgef 0 k y 1m8u2g 0 k z 1o72co 0 l z 1xoix3 0 l 10 22bg5j 0 m 10 1ri926 0 m 11 1nbgwo 0 n 11 1rk00l 0 n 12 1xnr3z 0 o 12 1x0ofb 0 o 13 1z498u 0 p 13 1z6wy0 0 p 14 1ymqhl 0 q 14 20z3a5 0 q 15 1nfzu5 0 r 15 1iloou 0 r 16 1kz0l3 0 s 16 1q47ye 0 s 17 21i08y 0 t 17 22ab2s 0 t 18 1ptxgn 0 u 18 1kt10q 0 u 19 1ihdsa 0 v 19 1nrgn1 0 v 1a 1xfibj 0 w 1a 1typmn 0 w 1b 1tlp7v 0 x 1b 1v5mfz 0 x y mqb1o 0 0 y fqrj0 0 0 z igdy9 0 0 1c egd6w 0 1 z nbhg4 0 1 10 k6u3q 0 1 1c qg0us 0 2 10 gjwv0 0 2 1d iqwnp 0 2 1c nveec 0 3 10 gmvmj 0 3 1e fphfu 0 3 1d ievpn 0 4 10 bmpgf 0 4 11 f9c48 0 4 1e g350e 0 5 11 ncmkv 0 5 12 hw2nw 0 5 1e fcy89 0 6 12 a8im0 0 6 1f eakdj 0 6 1e n7hpb 0 7 12 qox92 0 7 13 o8skf 0 7 1f 8tteo 0 8 13 5pf3v 0 8 1g 6q3b5 0 8 1f o7dra 0 9 13 o6gsb 0 9 14 mtzdg 0 9 1g a16wr 0 a 14 7up71 0 a 1h 656eo 0 a 1g p6q6c 0 b 14 kiexr 0 b 15 n1zxz 0 b 1h kza3i 0 c 15 k7f6y 0 c 1i cluja 0 c 1h r2d7q 0 d 15 gfb5a 0 d 16 mfe8k 0 d 1i co0cx 0 e 16 j4gzt 0 e 17 fegih 0 e 1i t8qky 0 f 17 lqiwi 0 f 1j qvhbq 0 f 1i g4id9 0 g 17 g55bh 0 g 18 gsq0x 0 g 1j u8xrb 0 h 18 rmp9e 0 h 1k lxowe 0 h 1j lfbx4 0 i 18 e7ryq 0 i 19 i3j0d 0 i 1k iaqyt 0 j 19 utbh9 0 j 1a quhlm 0 j 1k 2dwbj 1 k mlfo 2 l 17x4i 2 m 341ie 1 n k3e5 2 o o1tu 2 p 1yw07 2 q 2y3r3 1 r 2c0q5 1 s 41wdl 2 t 1qh9e 1 u 1zwhn 1 v 1q9eh 2 w klhq 2 x 8ifi 3 1caw6l 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, CompactData.parse code (readFan 57) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block032
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block033","import DiskCovering.N26.Residual.FanTopology\n",2905]
section

namespace DiskCovering.N26.Residual.B14.Block033

/-- window, original cyclic data [2, 1, 1, 1, 1, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨579, "e k l l m m n n o o p p q q r r s s t t u u v v w w x x k e y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b y 1o y z z 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c @17,4 1d 1d 10 11 1e 1e 1d 1d @1h,4 1e 1e 11 12 1f 1f 1e 1e @1r,4 1f 1f 12 13 1g 1g 1f 1f @21,4 1g 1g 13 14 1h 1h 1g 1g @2b,4 1h 1h 14 15 1i 1i 1h 1h @2l,4 1i 1i 15 16 17 17 1i 1i 16 17 1j 1j 1i 1i @2z,4 1j 1j 17 18 1k 1k 1j 1j @39,4 1k 1k 18 19 1a 1a 1k 1k 19 g 2w 1pgyg8 0 k y 1kl4ry 0 k z 1kyfto 0 l z 1pd1y2 0 l 10 214pzt 0 m 10 1yx2sq 0 m 11 1x9yug 0 n 11 1wfy7e 0 n 12 1v89dp 0 o 12 1v91e8 0 o 13 1wm5dx 0 p 13 1xihl0 0 p 14 1z2pc6 0 q 14 21f3i8 0 q 15 1nu56l 0 r 15 1itg10 0 r 16 1kjs71 0 s 16 1prmq8 0 s 17 22nr0o 0 t 17 234cm0 0 t 18 1qdxpc 0 u 18 1lfjtl 0 u 19 1iqysv 0 v 19 1o0pe9 0 v 1a 1yb1sm 0 w 1a 1unk6g 0 w 1b 1uihsh 0 x 1b 1xenn4 0 x y rsyjy 0 0 y gn9b6 0 0 z nlw74 0 0 1c fqls2 0 1 z p68xn 0 1 10 l0wbl 0 1 1c mglgc 0 2 10 ed5un 0 2 1d lj2po 0 2 1c jybmq 0 3 10 njei3 0 3 11 lw1uw 0 3 1d c1cai 0 4 11 8khpu 0 4 1e 9vya1 0 4 1d ocyuq 0 5 11 nyw1n 0 5 12 ml395 0 5 1e 8eldi 0 6 12 6up51 0 6 1f 6sp05 0 6 1e oq8j8 0 7 12 orwvk 0 7 13 mpdj4 0 7 1f 8h5iq 0 8 13 6tuui 0 8 1g 6vznr 0 8 1f nx6ai 0 9 13 o8sdp 0 9 14 mjzfj 0 9 1g cipod 0 a 14 acbh2 0 a 1h 8rovf 0 a 1g neo6x 0 b 14 jd81e 0 b 15 lp4rg 0 b 1h niffl 0 c 15 muu6l 0 c 1i ezw1n 0 c 1h pd66h 0 d 15 fk5zv 0 d 16 l0lkp 0 d 1i ct33i 0 e 16 jiye2 0 e 17 fu0db 0 e 1i u65z6 0 f 17 m6sr7 0 f 1j rwxd8 0 f 1i f4m31 0 g 17 f9z04 0 g 18 ftqxo 0 g 1j upfjk 0 h 18 rzv9c 0 h 1k m9vxu 0 h 1j koux3 0 i 18 doiok 0 i 19 hcgi5 0 i 1k ibopd 0 j 19 v649j 0 j 1a r253b 0 j 1k 216cx 1 k 2a6y9 1 l 1zy87 2 m 6ugx 1 n y7n9 1 o 3gxy 1 p 26vdi 2 q 2w1kk 1 r 2g97b 1 s 482yi 2 t 1s5tw 1 u 22tbg 1 v 1pcgb 2 w 193ps 2 x 8hl7 3 1bhd5r 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, CompactData.parse code (readFan 57) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block033
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block034","import DiskCovering.N26.Residual.FanTopology\n",2610]
section

namespace DiskCovering.N26.Residual.B14.Block034

/-- window, original cyclic data [2, 1, 0, 2, 1, 2, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v w w 18 18 v w 19 19 18 18 @17,4 19 19 w x 1a 1a 19 19 x x 1b 1b 1a 1a @1n,4 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b @21,4 1c 1c z 10 1d 1d 1c 1c @2b,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 1sapyo 0 g u 1obik7 0 g v 1o6l7f 0 h v 1rayta 0 h w 27v75d 0 i w 2bzs03 0 i x 1v44rg 0 j x 1o1dp2 0 j y 1owglx 0 k y 1td8wk 0 k z 23msqb 0 l z 295nru 0 l 10 1ijcaa 0 m 10 1c56r6 0 m 11 1fvgk9 0 n 11 1moxy6 0 n 12 1qd49g 0 o 12 1jwufo 0 o 13 1bxxq7 0 p 13 1htw1y 0 p 14 2aeu7a 0 q 14 21pimq 0 q 15 20h2ow 0 r 15 20s8ba 0 r 16 20tzj3 0 s 16 20phe2 0 s 17 217gi6 0 t 17 23ypc9 0 t u rtgnr 0 0 u g8b2k 0 0 v lode7 0 0 18 fzjm4 0 1 v pyoip 0 1 w jng3f 0 1 18 ic5iq 0 2 w agm7m 0 2 19 hjq62 0 2 18 g0hpv 0 3 w ixhn7 0 3 x gp2hg 0 3 19 enn9d 0 4 x ank6o 0 4 1a 8lxlv 0 4 19 ns0oq 0 5 x grvnz 0 5 1b d7pa2 0 5 1a ptjxv 0 6 x ep2t3 0 6 y kbcpn 0 6 1b c7hql 0 7 y gutf4 0 7 z bia0w 0 7 1b r31kg 0 8 z o2ysc 0 8 1c qaidz 0 8 1b dz57n 0 9 z cci91 0 9 10 ctpfh 0 9 1c 11vn0i 0 a 10 13uew8 0 a 1d pyhas 0 a 1c t3j6x 0 b 10 h4t6q 0 b 11 pzt1i 0 b 1d a8x45 0 c 11 cv0s4 0 c 12 aq8fx 0 c 1d 15yn5n 0 d 12 1dn1dg 0 d 1e 1gbxsd 0 d 1d aab6x 0 e 12 8my20 0 e 13 87lk8 0 e 1e n8pzf 0 f 13 1fij36 0 f 14 1b9t87 0 f 1e 2lfbh 1 g 3650d 1 h 4pdc7 2 i 1na8k 1 j 2ynfg 1 k 59lus 2 l 2snml 1 m 1tpw6 1 n lcv7 1 o 2i6vy 1 p 42zvs 2 q wtmb 1 r rw2v 1 s ww5y 2 t c9kb 3 141juf 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block034
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block035","import DiskCovering.N26.Residual.FanTopology\n",2681]
section

namespace DiskCovering.N26.Residual.B14.Block035

/-- window, original cyclic data [2, 1, 1, 1, 0, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 @17,4 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 1d 1d 1c 1c 10 10 1e 1e 1d 1d @27,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1p3bxr 0 h v 1kbn4r 0 h w 1l1f4t 0 i w 1pbmih 0 i x 20sfsy 0 j x 1yhw3t 0 j y 1xg6jd 0 k y 1vynsp 0 k z 206mc4 0 l z 25ye6j 0 l 10 1s7q3i 0 m 10 1lcyt7 0 m 11 1lprzf 0 n 11 1qpwff 0 n 12 1zxsg0 0 o 12 21ag3f 0 o 13 1q4ykd 0 p 13 1l883o 0 p 14 1j3fz2 0 q 14 1o47up 0 q 15 1z8en4 0 r 15 1vo76v 0 r 16 1uzuq6 0 s 16 1v6mq6 0 s 17 1v6wyz 0 t 17 1v1089 0 t 18 1vlyek 0 u 18 1ykcop 0 u v t2c74 0 0 v hdkuf 0 0 w ofyy0 0 0 19 fw0s6 0 1 w ovz8q 0 1 x kg5vu 0 1 19 mvl8s 0 2 x f6f8y 0 2 1a m82ja 0 2 19 jrbft 0 3 x mwrvc 0 3 y krljd 0 3 1a dhnaa 0 4 y 9lopt 0 4 1b b87x2 0 4 1a mssxv 0 5 y mqnwd 0 5 z k3dpb 0 5 1b 9rml3 0 6 z 7j27z 0 6 1c 7mh69 0 6 1b ia2h4 0 7 z io6eg 0 7 10 h7dn7 0 7 1c el06y 0 8 10 bzlw6 0 8 1d 8yf3n 0 8 1c q3u6s 0 9 10 iy7ww 0 9 1e ge3e6 0 9 1d ntn59 0 a 10 eivhf 0 a 11 j5lp2 0 a 1e d8vme 0 b 11 j5y71 0 b 12 ehdh6 0 b 1e pxk75 0 c 12 kytlb 0 c 1f olvua 0 c 1e ht4q8 0 d 12 hoafm 0 d 13 hswgc 0 d 1f sm506 0 e 13 r2662 0 e 1g ll0x4 0 e 1f m31zc 0 f 13 eryor 0 f 14 i9vb9 0 f 1g ijvio 0 g 14 vnm3i 0 g 15 r7715 0 g 1g 22cxs 1 h 29ad5 1 i 1qloo 2 j s6or 1 k 2imdb 2 l 1r2nn 1 m 2pvsg 1 n 39i48 2 o 1q48t 1 p 2107l 1 q 1shgm 2 r b9en 1 s alb3 1 t 1gygw 2 u bz43 3 1alebj 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block035
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block036","import DiskCovering.N26.Residual.FanTopology\n",2679]
section

namespace DiskCovering.N26.Residual.B14.Block036

/-- window, original cyclic data [1, 2, 1, 1, 2, 0, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w 1a 1a 19 19 @13,4 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 1d 1d 1c 1c @21,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d 12 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1uscp8 0 h v 1wx4sr 0 h w 1vdwab 0 i w 1pxim2 0 i x 1dg1ao 0 j x 1inc6d 0 j y 222kht 0 k y 1zkfse 0 k z 1vtpfv 0 l z 1vi8f7 0 l 10 1ow8m3 0 m 10 1kbhc0 0 m 11 1qe1co 0 n 11 1xnoaq 0 n 12 24h1qb 0 o 12 239nh7 0 o 13 1m3zok 0 p 13 1i8y49 0 p 14 1kxjp2 0 q 14 1pldyu 0 q 15 1tpq8c 0 r 15 1rtajs 0 r 16 1rde8o 0 s 16 1rhp2g 0 s 17 1rjbnd 0 t 17 1rkt0p 0 t 18 1rdto7 0 u 18 1qo0jw 0 u v gbofq 0 0 v f69jq 0 0 w gfovo 0 0 19 106zlj 0 1 w wycbg 0 1 1a oqssm 0 1 19 4iozq 0 2 w 2xdab 0 2 x 3ppgm 0 2 1a lp4if 0 3 x 10n59o 0 3 y v6w2k 0 3 1a drqqm 0 4 y 88qpg 0 4 1b cvm4e 0 4 1a mi9dj 0 5 y s32w6 0 5 z s2xe3 0 5 1b 4diwh 0 6 z 35dnp 0 6 1c 37vv2 0 6 1b uj002 0 7 z ohir7 0 7 10 sw563 0 7 1c bvyxs 0 8 10 blrpg 0 8 1d 7o90v 0 8 1c ofyhp 0 9 10 f6nab 0 9 11 jfooe 0 9 1d 6zn9c 0 a 11 bulzq 0 a 12 9q0k0 0 a 1d rtlqk 0 b 12 h7y6j 0 b 1e hnbtp 0 b 1d cygn8 0 c 12 7v6e1 0 c 1f 9rk8c 0 c 1e k8x9x 0 d 12 gyrbv 0 d 13 kmuvj 0 d 1f i0peq 0 e 13 gh5x1 0 e 1g ap855 0 e 1f sj5bh 0 f 13 gs86q 0 f 14 o5vex 0 f 1g d7fus 0 g 14 mzpze 0 g 15 joraq 0 g 1g t3ce 2 h 1ssyt 1 i 43fnr 1 j 3646y 2 k n9ld 2 l 440jx 1 m 1hunl 1 n 46epl 2 o 3cqvq 1 p 2c7rh 1 q k7u6 2 r mamr 1 s icac 1 t z40w 1 u ni7 3 1baqcs 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block036
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block037","import DiskCovering.N26.Residual.FanTopology\n",2674]
section

namespace DiskCovering.N26.Residual.B14.Block037

/-- window, original cyclic data [2, 1, 1, 1, 1, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 @17,4 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 1d 1d 1c 1c @21,4 1d 1d 10 11 1e 1e 1d 1d @2b,4 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1qmwdz 0 h v 1lr23k 0 h w 1m51t9 0 i w 1qq0a3 0 i x 22fi5v 0 j x 20cksr 0 j y 1wkcsc 0 k y 1w45tr 0 k z 1slimn 0 l z 1sm5gb 0 l 10 1sm5gb 0 m 10 1slimn 0 m 11 1w45tr 0 n 11 1wkcsc 0 n 12 20cksr 0 o 12 22fi5v 0 o 13 1qq0a3 0 p 13 1m51t9 0 p 14 1lr23k 0 q 14 1qmwdz 0 q 15 1y1re5 0 r 15 1vfe2b 0 r 16 1uv3iq 0 s 16 1v0vjb 0 s 17 1v0vjb 0 t 17 1uv3iq 0 t 18 1vfe2b 0 u 18 1y1re5 0 u v qu437 0 0 v fs0xb 0 0 w mtn94 0 0 19 ezu1u 0 1 w oxlda 0 1 x l02g6 0 1 19 ltplj 0 2 x dewep 0 2 1a kqaxt 0 2 19 ki71c 0 3 x oow6j 0 3 y nn3l8 0 3 1a 96f1z 0 4 y 6xcvg 0 4 1b 7r795 0 4 1a rn7le 0 5 y qbuym 0 5 z qeulc 0 5 1b 5urbd 0 6 z 5k1xb 0 6 1c 59r7w 0 6 1b tfw30 0 7 z sajzn 0 7 10 ruq9f 0 7 1c 5wqlw 0 8 10 5uydi 0 8 1d 5uydi 0 8 1c sajzn 0 9 10 tfw30 0 9 11 ruq9f 0 9 1d 5urbd 0 a 11 59r7w 0 a 1e 5k1xb 0 a 1d qbuym 0 b 11 rn7le 0 b 12 qeulc 0 b 1e 96f1z 0 c 12 7r795 0 c 1f 6xcvg 0 c 1e oow6j 0 d 12 ki71c 0 d 13 nn3l8 0 d 1f ltplj 0 e 13 kqaxt 0 e 1g dewep 0 e 1f oxlda 0 f 13 ezu1u 0 f 14 l02g6 0 f 1g fs0xb 0 g 14 qu437 0 g 15 mtn94 0 g 1g 24v9x 1 h 2a17e 1 i 2c4qj 2 j 231c 1 k 14tw1 1 l 14tw1 1 m 231c 1 n 2c4qj 2 o 2a17e 1 p 24v9x 1 q 1bidk 2 r 9bzs 1 s 9bzs 1 t 1bidk 2 u 32id 3 1b3jdm 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block037
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block038","import DiskCovering.N26.Residual.FanTopology\n",2765]
section

namespace DiskCovering.N26.Residual.B14.Block038

/-- window, original cyclic data [2, 0, 2, 1, 2, 0, 2, 2]. -/
def code : CompactData.Payload := ⟨543, "e i j j k k l l m m n n o o p p q q r r s s t t u u v v i e w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 w 1i w x x 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a y y 1c 1c 1b 1b @1d,4 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c @1r,4 1d 1d 10 11 1e 1e 1d 1d @21,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e 13 13 1g 1g 1f 1f @2l,4 1g 1g 13 14 15 15 1g 1g 14 15 1h 1h 1g 1g @2z,4 1h 1h 15 16 17 17 1h 1h 16 i 2q 1t9iv5 0 i w 1p8a2c 0 i x 1s46jk 0 j x 21fa0v 0 j y 222hae 0 k y 1s7uq4 0 k z 1q425u 0 l z 1unwwd 0 l 10 21i5jk 0 m 10 21iyxl 0 m 11 1v9y4n 0 n 11 1qp5ue 0 n 12 1v9c8p 0 o 12 29svr2 0 o 13 1qpysl 0 p 13 1gag0l 0 p 14 1ku5t5 0 q 14 1r1ibp 0 q 15 1pzloq 0 r 15 1kw3nq 0 r 16 1cib9a 0 s 16 1ikjvi 0 s 17 27pk1l 0 t 17 1zubik 0 t 18 1ylyc6 0 u 18 1yu8xw 0 u 19 1za2i8 0 v 19 2121nf 0 v w o3rwv 0 0 w g8yzc 0 0 x iiwp9 0 0 1a dmbhr 0 1 x m6my4 0 1 y ianlb 0 1 1a nyq7z 0 2 y euxaw 0 2 1b hmyfp 0 2 1a nlzx3 0 3 y hd1y6 0 3 1c eqtap 0 3 1b kyssp 0 4 y ctzrv 0 4 z gz78m 0 4 1c eas6g 0 5 z k9z3m 0 5 10 evrcr 0 5 1c kyk0z 0 6 10 g4t7z 0 6 1d jqsdb 0 6 1c k65vt 0 7 10 km8wt 0 7 11 jbud6 0 7 1d k2ijn 0 8 11 ibiyx 0 8 1e fsgw1 0 8 1d lcv6k 0 9 11 ftodh 0 9 12 fuqx4 0 9 1e bng44 0 a 12 imu3y 0 a 13 ftjoy 0 a 1e mbwo7 0 b 13 eay0v 0 b 1f h5a6w 0 b 1e vqa7s 0 c 13 paia4 0 c 1g glr5s 0 c 1f xgqdw 0 d 13 hxsoh 0 d 14 ubgp9 0 d 1g 806e2 0 e 14 9ermv 0 e 15 79474 0 e 1g 13kg03 0 f 15 1adecd 0 f 1h 18l2bq 0 f 1g a65qs 0 g 15 829eh 0 g 16 888te 0 g 1h n8n8y 0 h 16 1c41mt 0 h 17 17z6kj 0 h 1h 2o6sz 1 i qhcn 2 j ks33 2 k 2p9kd 1 l 1r8ol 2 m 2kjhk 1 n 3hsp0 2 o br84 1 p 1swg8 1 q 1c33j 1 r 2f9xo 1 s 3uwjn 2 t pwxs 1 u luyp 2 v 9kp6 3 16omoi 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, CompactData.parse code (readFan 54) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block038
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block039","import DiskCovering.N26.Residual.FanTopology\n",3135]
section

namespace DiskCovering.N26.Residual.B14.Block039

/-- window, original cyclic data [1, 2, 1, 2, 1, 1, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨633, "e n o o p p q q r r s s t t u u v v w w x x y y z z 10 10 n e 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b 1c 1c 1d 1d 1e 1e 11 1x 11 12 12 1f 1f 11 12 1g 1g 1f 1f @13,4 1g 1g 12 13 14 14 1g 1g 13 14 1h 1h 1g 1g @1h,4 1h 1h 14 15 1i 1i 1h 1h @1r,4 1i 1i 15 16 17 17 1i 1i 16 17 1j 1j 1i 1i @25,4 1j 1j 17 18 1k 1k 1j 1j @2f,4 1k 1k 18 19 1l 1l 1k 1k @2p,4 1l 1l 19 1a 1m 1m 1l 1l @2z,4 1m 1m 1a 1b 1c 1c 1m 1m 1b 1c 1n 1n 1m 1m @3d,4 1n 1n 1c 1d 1o 1o 1n 1n @3n,4 1o 1o 1d 1e 11 11 1o 1o 1e d 35 258vbo 0 n 11 26a3w1 0 n 12 1nkxj9 0 o 12 1h2cjb 0 o 13 1hfjhy 0 p 13 1n7uvm 0 p 14 25nqqk 0 q 14 23wgrk 0 q 15 1s41q0 0 r 15 1n8jzm 0 r 16 1f0dz4 0 s 16 1k5zcm 0 s 17 2260mn 0 t 17 1yrutd 0 t 18 1yc35o 0 u 18 1yc1ux 0 u 19 1yrv8c 0 v 19 225yrz 0 v 1a 1k6ybt 0 w 1a 1f1llr 0 w 1b 1n75ak 0 x 1b 1s1jm8 0 x 1c 23i4bj 0 y 1c 24mz0y 0 y 1d 1qndvd 0 z 1d 1lrx11 0 z 1e 1czin0 0 10 1e 1hgqhm 0 10 11 cozck 0 0 11 bnzcx 0 0 12 dzjhz 0 0 1f 12knc2 0 1 12 xrv83 0 1 1g pjby7 0 1 1f i3bz6 0 2 12 bn0ep 0 2 13 fhu6g 0 2 1g as5pt 0 3 13 g6hbe 0 3 14 dmpat 0 3 1g 1334c8 0 4 14 r7oqo 0 4 1h z4xqs 0 4 1g 7j8g0 0 5 14 7rlh3 0 5 15 897cr 0 5 1h 123o1o 0 6 15 x7131 0 6 1i r60eh 0 6 1h 9b7ak 0 7 15 653i3 0 7 16 7gyp3 0 7 1i ipxnj 0 8 16 wnqi4 0 8 17 rmomt 0 8 1i hgvse 0 9 17 a14rt 0 9 1j gwucl 0 9 1i l4y31 0 a 17 rq866 0 a 18 qahzt 0 a 1j 3mkol 0 b 18 26qcq 0 b 1k 2xb7z 0 b 1j qcuky 0 c 18 qcufu 0 c 19 psfqr 0 c 1k 3mjc7 0 d 19 2xa2l 0 d 1l 26oxp 0 d 1k rq301 0 e 19 l4z4b 0 e 1a qad2j 0 e 1l hh3sm 0 f 1a gx0b5 0 f 1m a12ss 0 f 1l wmy8p 0 g 1a ipa53 0 g 1b rm7he 0 g 1m 689ne 0 h 1b 9ge14 0 h 1c 7lagv 0 h 1m 11l18b 0 i 1c qsj3k 0 i 1n x21w7 0 i 1m 84wy0 0 j 1c 7z9j6 0 j 1d 8lu9t 0 j 1n 13xqif 0 k 1d zmcbk 0 k 1o r35o4 0 k 1n bq47w 0 l 1d 7g6j8 0 l 1e 9w8t3 0 l 1o ks3y0 0 m 1e 101bti 0 m 11 vakqg 0 m 1o 5xkx7 2 n 2v2qm 1 o 384ay 1 p 4hnbd 2 q 2l3f6 1 r 3ufw2 1 s 2ayfv 2 t 88m0 2 u 2awie 2 v 3u11r 1 w 2lld0 1 x 4155x 2 y 22nir 1 z 3x0fv 1 10 2qr6 3 1b6j93 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 61 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 61 code = true := by native_decide

theorem sound : ∃ p : FanPacket 61, CompactData.parse code (readFan 61) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block039
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block040","import DiskCovering.N26.Residual.FanTopology\n",2616]
section

namespace DiskCovering.N26.Residual.B14.Block040

/-- window, original cyclic data [2, 0, 2, 2, 0, 2, 2]. -/
def code : CompactData.Payload := ⟨507, "e g h h i i j j k k l l m m n n o o p p q q r r s s t t g e u v v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 u 1c u v v 18 18 u v w w 18 18 v w 19 19 18 18 w w 1a 1a 19 19 @1d,4 1a 1a w x y y 1a 1a x y 1b 1b 1a 1a @1r,4 1b 1b y z 10 10 1b 1b z 10 1c 1c 1b 1b 10 10 1d 1d 1c 1c @2b,4 1d 1d 10 11 12 12 1d 1d 11 12 1e 1e 1d 1d @2p,4 1e 1e 12 13 14 14 1e 1e 13 k 2k 1v8o6t 0 g u 1rrp9z 0 g v 1x46ud 0 h v 29m9eo 0 h w 1trw2r 0 i w 1jz8e3 0 i x 1m7xjw 0 j x 1rgv93 0 j y 1s3uua 0 k y 1mtnc3 0 k z 1mdfpr 0 l z 20lg0p 0 l 10 1zey7a 0 m 10 1lhffq 0 m 11 1mio70 0 n 11 1s8gfx 0 n 12 1r54k1 0 o 12 1mds82 0 o 13 1ffeqe 0 p 13 1kubq9 0 p 14 2char2 0 q 14 24sch2 0 q 15 23p4zb 0 r 15 23y2q1 0 r 16 23zjl5 0 s 16 23wf61 0 s 17 249sn2 0 t 17 26cejc 0 t u px90b 0 0 u hvyyg 0 0 v ivvjk 0 0 18 civjh 0 1 v k5q6b 0 1 w gcfjd 0 1 18 l8i2w 0 2 w dfk7k 0 2 19 h1eog 0 2 18 tzwrf 0 3 w owuc2 0 3 1a f9ti2 0 3 19 vsip7 0 4 w go5wp 0 4 x rosl7 0 4 1a ap1tq 0 5 x d2mh2 0 5 y 9cmhb 0 5 1a x5nsa 0 6 y 14qcj4 0 6 1b 15cawy 0 6 1a db5ur 0 7 y bejsg 0 7 z 9pf2j 0 7 1b fx70t 0 8 z tu17k 0 8 10 qyaex 0 8 1b t040s 0 9 10 f3zih 0 9 1c p0d6i 0 9 1b tk3mx 0 a 10 pim3n 0 a 1d f79ed 0 a 1c uqp51 0 b 10 ga40i 0 b 11 rvhqp 0 b 1d awnne 0 c 11 ckm31 0 c 12 98if2 0 c 1d zcgtj 0 d 12 189rbb 0 d 1e 16jkl4 0 d 1d cmm10 0 e 12 9wlzk 0 e 13 9h3gt 0 e 1e mc4jg 0 f 13 1csb9p 0 f 14 179w97 0 f 1e 2vkg2 1 g 2ybdb 2 h 98gh 1 i 2b76f 1 j 26wm6 1 k 2fbtb 2 l 26k9u 2 m 1y371 1 n 1k6g5 1 o 2ju9b 1 p 3ky3b 2 q x1de 1 r smhp 1 s i3ix 2 t cyzc 3 11uib7 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, CompactData.parse code (readFan 51) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block040
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block041","import DiskCovering.N26.Residual.FanTopology\n",2679]
section

namespace DiskCovering.N26.Residual.B14.Block041

/-- window, original cyclic data [2, 0, 0, 2, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 x x 1b 1b 1a 1a x x 1c 1c 1b 1b @1j,4 1c 1c x y z z 1c 1c y z 1d 1d 1c 1c @1x,4 1d 1d z 10 1e 1e 1d 1d @27,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1rcc0u 0 h v 1n73z3 0 h w 1q1asc 0 i w 20pok2 0 i x 1zq51v 0 j x 1owlin 0 j y 1n9uhx 0 k y 1s389i 0 k z 1zkkdq 0 l z 21hay6 0 l 10 1okegf 0 m 10 1j7fkl 0 m 11 1j5ird 0 n 11 1ogwky 0 n 12 22ikrs 0 o 12 221nxw 0 o 13 1qic0e 0 p 13 1lu7t6 0 p 14 1ju6z5 0 q 14 1oljuh 0 q 15 21o6jg 0 r 15 1xwka4 0 r 16 1x8sb1 0 s 16 1xett3 0 s 17 1xfqrp 0 t 17 1xch53 0 t 18 1xobbu 0 u 18 1z9isx 0 u v o2gxn 0 0 v gjofc 0 0 w i8665 0 0 19 dzw4v 0 1 w m56a9 0 1 x i0uzy 0 1 19 lnr24 0 2 x dbv0f 0 2 1a fqn0i 0 2 19 hryur 0 3 x c59xm 0 3 1b c6w1j 0 3 1a m7ed8 0 4 x g9uo3 0 4 1c dfptu 0 4 1b mlu3f 0 5 x dyr5s 0 5 y iaszb 0 5 1c ejxjk 0 6 y jqosw 0 6 z e73kh 0 6 1c o71m1 0 7 z kzzvu 0 7 1d n9gce 0 7 1c iucfj 0 8 z hyobk 0 8 10 hm5wt 0 8 1d sutzd 0 9 10 syrcc 0 9 1e m8nkp 0 9 1d njj7r 0 a 10 fgtu3 0 a 11 j2uc5 0 a 1e fisdy 0 b 11 nm1ti 0 b 12 j4dhp 0 b 1e tb05p 0 c 12 mhpch 0 c 1f t1pfl 0 c 1e h4dxb 0 d 12 hj6ml 0 d 13 gubk5 0 d 1f s4g14 0 e 13 r5ees 0 e 1g m6dh0 0 e 1f mhm7x 0 f 13 fc82i 0 f 14 hywp9 0 f 1g j04ys 0 g 14 wytq3 0 g 15 rtlr4 0 g 1g 2qcph 1 h 1bnvu 2 i xqh2 2 j 2nvod 1 k 30pob 2 l 29xir 1 m 2b80v 1 n 41n4v 2 o 1srsp 1 p 23f12 1 q 1s5xr 2 r g5jz 1 s dwtu 1 t mjs2 2 u d7hk 3 18ac96 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,17,16⟩,⟨2,3,17⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block041
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block042","import DiskCovering.N26.Residual.FanTopology\n",2679]
section

namespace DiskCovering.N26.Residual.B14.Block042

/-- window, original cyclic data [2, 1, 1, 0, 2, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 @17,4 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b z z 1d 1d 1c 1c @1x,4 1d 1d z 10 11 11 1d 1d 10 11 1e 1e 1d 1d @2b,4 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1ovyt0 0 h v 1k26uw 0 h w 1kgp45 0 i w 1ool9n 0 i x 1zwgby 0 j x 1x2u8h 0 j y 219qse 0 k y 25cqgr 0 k z 1ta3ej 0 l z 1mmr5u 0 l 10 1lx1e0 0 m 10 1qamfc 0 m 11 1yhm43 0 n 11 1ynmab 0 n 12 20jecd 0 o 12 21vzhr 0 o 13 1oxj2i 0 p 13 1kmt3b 0 p 14 1kh6my 0 q 14 1p88su 0 q 15 1xje8g 0 r 15 1uvfu5 0 r 16 1uc1kx 0 s 16 1uhjyc 0 s 17 1uhgi3 0 t 17 1ublux 0 t 18 1uw98n 0 u 18 1xqy75 0 u v spo4a 0 0 v h6yyf 0 0 w oaqvt 0 0 19 g548y 0 1 w pctif 0 1 x kzj5o 0 1 19 m8nwh 0 2 x el0lb 0 2 1a ludh1 0 2 19 k1c2u 0 3 x nodfv 0 3 y l36sa 0 3 1a cdeok 0 4 y 8d11h 0 4 1b a2pm0 0 4 1a ixd3p 0 5 y j46pp 0 5 z hz1eq 0 5 1b eip74 0 6 z bvmwe 0 6 1c 8ghoj 0 6 1b ot7du 0 7 z h85sw 0 7 1d g1nju 0 7 1c lmobt 0 8 z dhrlu 0 8 10 gvmcw 0 8 1d dyfg6 0 9 10 l8lar 0 9 11 fzygg 0 9 1d jk39h 0 a 11 dmqrp 0 a 1e ixasf 0 a 1d kpolj 0 b 11 o4rho 0 b 12 lugac 0 b 1e fyer2 0 c 12 blrmx 0 c 1f bnntq 0 c 1e mq87f 0 d 12 jn0zc 0 d 13 l43nx 0 d 1f mbwr2 0 e 13 l44mu 0 e 1g e21ab 0 e 1f pxksr 0 f 13 gcmd4 0 f 14 lesjy 0 f 1g gwhpq 0 g 14 rvgap 0 g 15 nd23y 0 g 1g 20gy5 1 h 2c8da 1 i 17ovs 2 j 2sdsu 2 k 1u0yv 1 l 387un 1 m 1c4s8 2 n 2mtzo 2 o 2bs53 1 p 21pfq 1 q 1ci7h 2 r 8y7o 1 s 96wc 1 t 1gflu 2 u b70j 3 1bbh0j 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block042
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block043","import DiskCovering.N26.Residual.FanTopology\n",2678]
section

namespace DiskCovering.N26.Residual.B14.Block043

/-- window, original cyclic data [2, 1, 1, 0, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 @17,4 1a 1a x y 1b 1b 1a 1a @1h,4 1b 1b y z 1c 1c 1b 1b z z 1d 1d 1c 1c @1x,4 1d 1d z 10 1e 1e 1d 1d @27,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1ot69x 0 h v 1k2ars 0 h w 1l9rse 0 i w 1pirw2 0 i x 1zrqvs 0 j x 1wt0z4 0 j y 1z91bf 0 k y 20zds7 0 k z 20if7k 0 l z 21gmmt 0 l 10 1n0e4h 0 m 10 1imnvi 0 m 11 1jrnw6 0 n 11 1oyz87 0 n 12 220nvy 0 o 12 226hjo 0 o 13 1q6ts3 0 p 13 1lf2oo 0 p 14 1j4zzn 0 q 14 1o2ejw 0 q 15 202pp1 0 r 15 1wdt69 0 r 16 1vopqc 0 s 16 1vvi2w 0 s 17 1vvpl9 0 t 17 1vpgeg 0 t 18 1wceai 0 u 18 1zljbi 0 u v u84vm 0 0 v hp864 0 0 w pgq9e 0 0 19 fdzwk 0 1 w nsy94 0 1 x jed55 0 1 19 ndohq 0 2 x ghde6 0 2 1a nc66p 0 2 19 jmgb5 0 3 x mijx5 0 3 y k1nxl 0 3 1a dbzbr 0 4 y a84ri 0 4 1b bwwn2 0 4 1a ia43e 0 5 y iaex6 0 5 z g0xkm 0 5 1b djuhu 0 6 z bni26 0 6 1c 8lo5i 0 6 1b h9hip 0 7 z byube 0 7 1d dgcco 0 7 1c jjdmy 0 8 z gjmzs 0 8 10 h3g71 0 8 1d na94b 0 9 10 nxw7k 0 9 1e fwf6m 0 9 1d ozldh 0 a 10 fkiza 0 a 11 kbypb 0 a 1e dwlbm 0 b 11 lamoe 0 b 12 h4q22 0 b 1e t0get 0 c 12 m3ail 0 c 1f s1czh 0 c 1e gblz9 0 d 12 gmfc5 0 d 13 gkdtc 0 d 1f svsg8 0 e 13 r9q0i 0 e 1g m0qnt 0 e 1f lpjyd 0 f 13 ejj2a 0 f 14 hq6x6 0 f 1g ikdmt 0 g 14 w3qzw 0 g 15 reiwc 0 g 1g 25te5 1 h 29d71 1 i 10hwa 2 j q30j 2 k 27n4d 2 l 35wd4 1 m 2gh1f 1 n 3xuku 2 o 1uxpu 1 p 25twd 1 q 1r25a 2 r fu1m 1 s fdmp 1 t 1j10p 2 u bwg0 3 19flrv 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block043
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block044","import DiskCovering.N26.Residual.FanTopology\n",2676]
section

namespace DiskCovering.N26.Residual.B14.Block044

/-- window, original cyclic data [2, 0, 2, 0, 2, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 x x 1b 1b 1a 1a @1d,4 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b z z 1d 1d 1c 1c @1x,4 1d 1d z 10 11 11 1d 1d 10 11 1e 1e 1d 1d @2b,4 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1qwvda 0 h v 1magei 0 h w 1npryb 0 i w 1w9ynl 0 i x 247ljb 0 j x 1thqn5 0 j y 1sshjx 0 k y 225wni 0 k z 1ydhnb 0 l z 1pwdat 0 l 10 1n2aav 0 m 10 1rf9a4 0 m 11 1yrdjc 0 n 11 1yusz9 0 n 12 20kjpv 0 o 12 223xzv 0 o 13 1oqc6s 0 p 13 1kczv4 0 p 14 1l7dtu 0 q 14 1pz3vi 0 q 15 1wi4cw 0 r 15 1u6npv 0 r 16 1tpayp 0 s 16 1tu7kd 0 s 17 1tupvm 0 t 17 1trbgx 0 t 18 1u2m2q 0 u 18 1vi0qs 0 u v mw3x7 0 0 v fkviz 0 0 w ii9xz 0 0 19 esjjy 0 1 w nwgi2 0 1 x key2b 0 1 19 qy4e9 0 2 x gwpb8 0 2 1a ippbb 0 2 19 kzazo 0 3 x duse2 0 3 1b eswn1 0 3 1a hj3a5 0 4 x c5d57 0 4 y dzlwx 0 4 1b cw2nt 0 5 y i9pvh 0 5 z ebgeg 0 5 1b l3bqg 0 6 z f2ql2 0 6 1c dsds2 0 6 1b paa26 0 7 z h6c41 0 7 1d gn5pt 0 7 1c jn1ol 0 8 z cd3x2 0 8 10 fsukb 0 8 1d fdve5 0 9 10 mzsw7 0 9 11 hjxhp 0 9 1d grekd 0 a 11 b33a5 0 a 1e fkc9c 0 a 1d mkfs8 0 b 11 putkc 0 b 12 nws7j 0 b 1e cwrpl 0 c 12 9a9qr 0 c 1f 8yic8 0 c 1e od5lu 0 d 12 kndhl 0 d 13 mwk8z 0 d 1f kojwo 0 e 13 jckxt 0 e 1g ceqm1 0 e 1f rmnnt 0 f 13 h3h5d 0 f 14 n42er 0 f 1g g1ir9 0 g 14 q9daj 0 g 15 m3qzk 0 g 1g 2cmjf 1 h 1u9i 2 i zqpq 2 j 62pv 2 k 9uur 1 l 32o4y 1 m 1dv0m 2 n 2qbij 2 o 2c0ri 1 p 1wfx0 1 q 19llo 2 r 4d69 1 s 37jd 1 t s20s 2 u 93to 3 1chc7j 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block044
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block045","import DiskCovering.N26.Residual.FanTopology\n",2673]
section

namespace DiskCovering.N26.Residual.B14.Block045

/-- window, original cyclic data [2, 0, 2, 1, 1, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 x x 1b 1b 1a 1a @1d,4 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 1d 1d 1c 1c @21,4 1d 1d 10 11 1e 1e 1d 1d @2b,4 1e 1e 11 12 1f 1f 1e 1e @2l,4 1f 1f 12 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1r6pyb 0 h v 1mls23 0 h w 1oxm71 0 i w 1ytmjq 0 i x 2213bn 0 j x 1r2apj 0 j y 1nhuuv 0 k y 1rwr6x 0 k z 1xtk6m 0 l z 1x33fg 0 l 10 1xpq6g 0 m 10 1wwu4s 0 m 11 1x21f2 0 n 11 1xtqqh 0 n 12 1yqkmj 0 o 12 2151pb 0 o 13 1p706r 0 p 13 1kqq7z 0 p 14 1km0zy 0 q 14 1pj8we 0 q 15 1x2l18 0 r 15 1ufr5p 0 r 16 1tw22y 0 s 16 1u1mzk 0 s 17 1u2ckr 0 t 17 1tyyik 0 t 18 1ua4ax 0 u 18 1vo2nk 0 u v mvm1t 0 0 v fwd8d 0 0 w ikryu 0 0 19 e6k5u 0 1 w n0stg 0 1 x k1h1v 0 1 19 qjwnn 0 2 x gjdm2 0 2 1a ixyos 0 2 19 onk90 0 3 x hdvo2 0 3 1b fxc4v 0 3 1a jadi2 0 4 x bzqej 0 4 y g6yr4 0 4 1b ffqqw 0 5 y m79bu 0 5 z h3f8n 0 5 1b hhrd8 0 6 z cchu1 0 6 1c gi046 0 6 1b mnqzg 0 7 z pr3a9 0 7 10 nr4fi 0 7 1c ajrte 0 8 10 7ilox 0 8 1d 8ldhl 0 8 1c od5b1 0 9 10 oiijl 0 9 11 muhbx 0 9 1d 8007b 0 a 11 639pz 0 a 1e 64v4m 0 a 1d oc72f 0 b 11 ob2bb 0 b 12 mo6n3 0 b 1e bbm7i 0 c 12 992ck 0 c 1f 7q9dv 0 c 1e o939p 0 d 12 kdrdp 0 d 13 mirzo 0 d 1f m8cgv 0 e 13 l9y8c 0 e 1g e087z 0 e 1f pu5il 0 f 13 g3p6u 0 f 14 lowm6 0 f 1g gm7by 0 g 14 rlovh 0 g 15 nht6l 0 g 1g 2d6mr 1 h xhej 2 i 18c6i 2 j 2z7vv 1 k qscx 2 l 2kdn 1 m 2ln3 1 n 20v72 2 o 286hm 1 p 1xfw8 1 q 1gds7 2 r 4bwk 1 s 2p0g 1 t rn2v 2 u 8zvj 3 1cfgu2 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block045
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block046","import DiskCovering.N26.Residual.FanTopology\n",2680]
section

namespace DiskCovering.N26.Residual.B14.Block046

/-- window, original cyclic data [2, 0, 2, 1, 1, 2, 0, 2]. -/
def code : CompactData.Payload := ⟨525, "e h i i j j k k l l m m n n o o p p q q r r s s t t u u h e v w w x x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 v 1f v w w 19 19 v w x x 19 19 w x 1a 1a 19 19 x x 1b 1b 1a 1a @1d,4 1b 1b x y z z 1b 1b y z 1c 1c 1b 1b @1r,4 1c 1c z 10 1d 1d 1c 1c @21,4 1d 1d 10 11 1e 1e 1d 1d @2b,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e 13 13 1g 1g 1f 1f @2v,4 1g 1g 13 14 15 15 1g 1g 14 j 2n 1r34c6 0 h v 1mhtb0 0 h w 1of9kf 0 i w 1xv8m8 0 i x 230h7n 0 j x 1s58d6 0 j y 1nrv04 0 k y 1s390j 0 k z 1yx33l 0 l z 1z2kg3 0 l 10 1z2kg3 0 m 10 1yx33l 0 m 11 1s390j 0 n 11 1nrv04 0 n 12 1s58d6 0 o 12 230h7n 0 o 13 1xv8m8 0 p 13 1of9kf 0 p 14 1mhtb0 0 q 14 1r34c6 0 q 15 1vnff3 0 r 15 1u8lvj 0 r 16 1txael 0 s 16 1u0ja1 0 s 17 1u0ja1 0 t 17 1txael 0 t 18 1u8lvj 0 u 18 1vnff3 0 u v mzfm8 0 0 v fv18c 0 0 w implr 0 0 19 elj2y 0 1 w nkn9r 0 1 x kcvmz 0 1 19 qo1l8 0 2 x gowfc 0 2 1a ivy3e 0 2 19 nuwpj 0 3 x gl0xd 0 3 1b frkg0 0 3 1a ibbvt 0 4 x bm64p 0 4 y f46qu 0 4 1b gckd6 0 5 y nqocq 0 5 z i510v 0 5 1b fim6r 0 6 z aa4qk 0 6 1c e5ass 0 6 1b n94ti 0 7 z qa9yd 0 7 10 ofwf7 0 7 1c bbjlz 0 8 10 814eh 0 8 1d 814eh 0 8 1c qa9yd 0 9 10 n94ti 0 9 11 ofwf7 0 9 1d fim6r 0 a 11 e5ass 0 a 1e aa4qk 0 a 1d nqocq 0 b 11 gckd6 0 b 12 i510v 0 b 1e bm64p 0 c 12 ibbvt 0 c 13 f46qu 0 c 1e nuwpj 0 d 13 frkg0 0 d 1f gl0xd 0 d 1e qo1l8 0 e 13 ivy3e 0 e 1g gowfc 0 e 1f nkn9r 0 f 13 elj2y 0 f 14 kcvmz 0 f 1g fv18c 0 g 14 mzfm8 0 g 15 implr 0 g 1g 2bms4 1 h niw5 2 i 1cd53 2 j 2zzec 1 k 1des4 2 l 1des4 2 m 2zzec 1 n 1cd53 2 o niw5 2 p 2bms4 1 q sy8j 2 r 20bx 1 s 20bx 1 t sy8j 2 u 9atm 3 1ckupu 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, CompactData.parse code (readFan 53) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block046
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block047","import DiskCovering.N26.Residual.FanTopology\n",2829]
section

namespace DiskCovering.N26.Residual.B14.Block047

/-- window, original cyclic data [1, 1, 1, 1, 2, 1, 2, 0, 2]. -/
def code : CompactData.Payload := ⟨561, "e j k k l l m m n n o o p p q q r r s s t t u u v v w w j e x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a x 1l x y y 1b 1b x y 1c 1c 1b 1b @13,4 1c 1c y z 1d 1d 1c 1c @1d,4 1d 1d z 10 1e 1e 1d 1d @1n,4 1e 1e 10 11 1f 1f 1e 1e @1x,4 1f 1f 11 12 13 13 1f 1f 12 13 1g 1g 1f 1f @2b,4 1g 1g 13 14 1h 1h 1g 1g @2l,4 1h 1h 14 15 16 16 1h 1h 15 16 1i 1i 1h 1h 16 16 1j 1j 1i 1i @35,4 1j 1j 16 17 18 18 1j 1j 17 h 2t 1rv4s1 0 j x 1u4gga 0 j y 1x1itx 0 k y 1w58rq 0 k z 1xd7cp 0 l z 1xlhsh 0 l 10 1y8w7d 0 m 10 20hspr 0 m 11 1nv6ke 0 n 11 1ital5 0 n 12 1ls7yx 0 o 12 1qywdt 0 o 13 20zdpo 0 p 13 200wby 0 p 14 1tq2c3 0 q 14 1olnup 0 q 15 1q8tvb 0 r 15 21vm50 0 r 16 1zl6ra 0 s 16 1oxxe0 0 s 17 1mwxtn 0 t 17 1rigne 0 t 18 1u391n 0 u 18 1t2zua 0 u 19 1svrla 0 v 19 1t2uyy 0 v 1a 1sjn3t 0 w 1a 1qgxte 0 w x ejvt5 0 0 x m6kb2 0 0 y iq3u7 0 0 1b fzw28 0 1 y aa6ui 0 1 1c ewc5t 0 1 1b o3pum 0 2 y rldp9 0 2 z psd2f 0 2 1c 6pfe1 0 3 z 4qc0o 0 3 1d 5ey7z 0 3 1c q24mu 0 4 z q7vse 0 4 10 pglrv 0 4 1d 8475r 0 5 10 6kj1b 0 5 1e 5dz9l 0 5 1d qfpfq 0 6 10 ldhd1 0 6 11 oxluo 0 6 1e kdvcm 0 7 11 jio2r 0 7 1f cenn7 0 7 1e qpa4g 0 8 11 g5dho 0 8 12 maup3 0 8 1f bk7of 0 9 12 hzjnr 0 9 13 eq2m1 0 9 1f sj4az 0 a 13 ju2c1 0 a 1g q5ul0 0 a 1f h4s2p 0 b 13 iahjy 0 b 14 ijguq 0 b 1g oh2v5 0 c 14 kx18n 0 c 1h ir23p 0 c 1g hqgo3 0 d 14 cynol 0 d 15 dz1sv 0 d 1h cj2oi 0 e 15 kcmeo 0 e 16 hql9e 0 e 1h ox0t4 0 f 16 fmsg7 0 f 1i h0ter 0 f 1h q93u3 0 g 16 i22s6 0 g 1j g3kzy 0 g 1i mykvw 0 h 16 dxot0 0 h 17 kg96i 0 h 1j eva88 0 i 17 kzwm9 0 i 18 h8d3o 0 i 1j wg8x 1 j jm36 2 k f1cw 2 l 21ig3 2 m 2z9kp 1 n 2cqp3 1 o 2ufzp 2 p 2isqk 1 q 1a41o 2 r 16rcm 2 s 2g1fs 1 t ib31 2 u oi6 1 v 19fbr 1 w 4vbf 3 1d2yec 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,22,21⟩,⟨9,10,22⟩,⟨10,11,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 56 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 56 code = true := by native_decide

theorem sound : ∃ p : FanPacket 56, CompactData.parse code (readFan 56) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block047
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block048","import DiskCovering.N26.Residual.FanTopology\n",2826]
section

namespace DiskCovering.N26.Residual.B14.Block048

/-- window, original cyclic data [1, 1, 1, 2, 1, 1, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨561, "e j k k l l m m n n o o p p q q r r s s t t u u v v w w j e x y y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a x 1l x y y 1b 1b x y 1c 1c 1b 1b @13,4 1c 1c y z 1d 1d 1c 1c @1d,4 1d 1d z 10 1e 1e 1d 1d @1n,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @21,4 1f 1f 12 13 1g 1g 1f 1f @2b,4 1g 1g 13 14 1h 1h 1g 1g @2l,4 1h 1h 14 15 1i 1i 1h 1h @2v,4 1i 1i 15 16 1j 1j 1i 1i @35,4 1j 1j 16 17 18 18 1j 1j 17 h 2t 1scg8g 0 j x 1uu7rz 0 j y 1zbh04 0 k y 1za07o 0 k z 1zp14m 0 l z 20v2f9 0 l 10 1ot1hp 0 m 10 1k3i1k 0 m 11 1m0ygf 0 n 11 1qprey 0 n 12 1yh0fo 0 o 12 1x7h39 0 o 13 1w4cj1 0 p 13 1vadt9 0 p 14 1vfnkn 0 q 14 1w32em 0 q 15 1yghb8 0 r 15 20xdwf 0 r 16 1p2g8i 0 s 16 1kfy8w 0 s 17 1kaopy 0 t 17 1pct1t 0 t 18 1w26ct 0 u 18 1th2le 0 u 19 1syk5w 0 v 19 1t9yoz 0 v 1a 1so262 0 w 1a 1q9lgz 0 w x d7vla 0 0 x lz864 0 0 y ibl9f 0 0 1b fr3mv 0 1 y 96r7y 0 1 1c ecpol 0 1 1b nmogh 0 2 y qzu84 0 2 z puuy7 0 2 1c 93avr 0 3 z 6oj7b 0 3 1d 67ezv 0 3 1c qty1l 0 4 z lr377 0 4 10 pkfam 0 4 1d ipido 0 5 10 hp3w5 0 5 1e b1lz4 0 5 1d q6ss0 0 6 10 fjy0h 0 6 11 llm9i 0 6 1e clesv 0 7 11 kfwg5 0 7 12 gmip7 0 7 1e m22lg 0 8 12 ece2q 0 8 1f lasl2 0 8 1e labha 0 9 12 psoxk 0 9 13 ocn49 0 9 1f 9ug12 0 a 13 769qy 0 a 1g 8h248 0 a 1f q9kja 0 b 13 qldn6 0 b 14 pq3dh 0 b 1g 5q5uw 0 c 14 4oms3 0 c 1h 4qy7q 0 c 1g qccws 0 d 14 qcyr9 0 d 15 piw7g 0 d 1h 9g6qk 0 e 15 80dmr 0 e 1i 6ry9v 0 e 1h oyrjh 0 f 15 klqgd 0 f 16 nw19w 0 f 1i mfu5d 0 g 16 ld54b 0 g 1j dzeu3 0 g 1i pfy6y 0 h 16 fk3q0 0 h 17 lp4sl 0 h 1j g24tc 0 i 17 qzj3q 0 i 18 n9qg7 0 i 1j 1085m 1 j 1irr2 2 k 2a7mz 2 l 304t4 1 m 2oa1o 1 n 1epvd 2 o 4q91 1 p 7l5y 1 q 27akh 2 r 2994r 1 s 1zr9x 1 t 1ed1c 2 u 1hzv 1 v 1ghk8 1 w 4mtd 3 1d2h57 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,22,21⟩,⟨9,10,22⟩,⟨10,11,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 56 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 56 code = true := by native_decide

theorem sound : ∃ p : FanPacket 56, CompactData.parse code (readFan 56) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block048
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block049","import DiskCovering.N26.Residual.FanTopology\n",2916]
section

namespace DiskCovering.N26.Residual.B14.Block049

/-- window, original cyclic data [2, 1, 2, 0, 2, 0, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨579, "e k l l m m n n o o p p q q r r s s t t u u v v w w x x k e y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b y 1o y z z 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c @17,4 1d 1d 10 11 1e 1e 1d 1d @1h,4 1e 1e 11 12 13 13 1e 1e 12 13 1f 1f 1e 1e 13 13 1g 1g 1f 1f @21,4 1g 1g 13 14 15 15 1g 1g 14 15 1h 1h 1g 1g 15 15 1i 1i 1h 1h @2l,4 1i 1i 15 16 17 17 1i 1i 16 17 1j 1j 1i 1i @2z,4 1j 1j 17 18 1k 1k 1j 1j @39,4 1k 1k 18 19 1a 1a 1k 1k 19 g 2w 1og7ke 0 k y 1jcwq9 0 k z 1lg2ah 0 l z 1qcizk 0 l 10 21zrcq 0 m 10 20hp0z 0 m 11 1sc9w7 0 n 11 1ndtub 0 n 12 1ntnid 0 o 12 1wgk4f 0 o 13 240pn3 0 p 13 1tv3i7 0 p 14 1tv3i7 0 q 14 240pn3 0 q 15 1wgk4f 0 r 15 1ntnid 0 r 16 1ndtub 0 s 16 1sc9w7 0 s 17 20hp0z 0 t 17 21zrcq 0 t 18 1qcizk 0 u 18 1lg2ah 0 u 19 1jcwq9 0 v 19 1og7ke 0 v 1a 1yiqsh 0 w 1a 1v0i78 0 w 1b 1v0i78 0 x 1b 1yiqsh 0 x y umunt 0 0 y i5oln 0 0 z qc9ad 0 0 1c eizlp 0 1 z m2cep 0 1 10 ieoek 0 1 1c scvva 0 2 10 ke9s6 0 2 1d qdar5 0 2 1c hhjmn 0 3 10 i0zpu 0 3 11 i1blg 0 3 1d p13eq 0 4 11 mnjuc 0 4 1e jkzzt 0 4 1d iqywm 0 5 11 d9dzj 0 5 12 e9uur 0 5 1e dxfxw 0 6 12 mo6pl 0 6 13 ipeu4 0 6 1e q9i5r 0 7 13 gk7rq 0 7 1f ibcvo 0 7 1e kfblq 0 8 13 djczw 0 8 1g ei5nz 0 8 1f hs8re 0 9 13 ch37n 0 9 14 dzau1 0 9 1g ch37n 0 a 14 hs8re 0 a 15 dzau1 0 a 1g kfblq 0 b 15 ei5nz 0 b 1h djczw 0 b 1g q9i5r 0 c 15 ibcvo 0 c 1i gk7rq 0 c 1h mo6pl 0 d 15 dxfxw 0 d 16 ipeu4 0 d 1i d9dzj 0 e 16 iqywm 0 e 17 e9uur 0 e 1i p13eq 0 f 17 jkzzt 0 f 1j mnjuc 0 f 1i i0zpu 0 g 17 hhjmn 0 g 18 i1blg 0 g 1j scvva 0 h 18 qdar5 0 h 1k ke9s6 0 h 1j m2cep 0 i 18 eizlp 0 i 19 ieoek 0 i 1k i5oln 0 j 19 umunt 0 j 1a qc9ad 0 j 1k 21jnc 1 k 1sazy 1 l 39e8k 2 m 2m1oj 1 n hsfj 1 o p4lz 2 p p4lz 2 q hsfj 1 r 2m1oj 1 s 39e8k 2 t 1sazy 1 u 21jnc 1 v 1kz1e 2 w 1kz1e 2 x 8wxe 3 1b2obk 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, CompactData.parse code (readFan 57) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block049
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block050","import DiskCovering.N26.Residual.FanTopology\n",2910]
section

namespace DiskCovering.N26.Residual.B14.Block050

/-- window, original cyclic data [2, 1, 1, 1, 2, 0, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨579, "e k l l m m n n o o p p q q r r s s t t u u v v w w x x k e y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b y 1o y z z 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c @17,4 1d 1d 10 11 1e 1e 1d 1d @1h,4 1e 1e 11 12 1f 1f 1e 1e @1r,4 1f 1f 12 13 1g 1g 1f 1f @21,4 1g 1g 13 14 15 15 1g 1g 14 15 1h 1h 1g 1g 15 15 1i 1i 1h 1h @2l,4 1i 1i 15 16 17 17 1i 1i 16 17 1j 1j 1i 1i @2z,4 1j 1j 17 18 1k 1k 1j 1j @39,4 1k 1k 18 19 1a 1a 1k 1k 19 g 2w 1prnmb 0 k y 1kyl12 0 k z 1k6bmz 0 l z 1oimu5 0 l 10 20xrm9 0 m 10 1ykp9m 0 m 11 1yx77n 0 n 11 1yxsvw 0 n 12 1wxvml 0 o 12 1xnb8w 0 o 13 1rdgj6 0 p 13 1n2y9q 0 p 14 1r05gy 0 q 14 21epq3 0 q 15 1y6qp9 0 r 15 1ocp8g 0 r 16 1n0sl9 0 s 16 1s29ep 0 s 17 2081d1 0 t 17 21szlf 0 t 18 1pqius 0 u 18 1kq9vm 0 u 19 1izkks 0 v 19 1o6tkx 0 v 1a 1wzji2 0 w 1a 1tq3xs 0 w 1b 1tkvzu 0 x 1b 1w1xom 0 x y q6xge 0 0 y g0kyg 0 0 z m62ex 0 0 1c gyn5w 0 1 z relo8 0 1 10 n1eyc 0 1 1c kb8ty 0 2 10 c69dt 0 2 1d jabe9 0 2 1c kxgtu 0 3 10 p5x8u 0 3 11 n5yx4 0 3 1d 9sbkl 0 4 11 636xx 0 4 1e 7lfpq 0 4 1d oazyc 0 5 11 o9444 0 5 12 mx1lr 0 5 1e 906gf 0 6 12 6wthj 0 6 1f 5ttas 0 6 1e qol4p 0 7 12 n5i2k 0 7 13 ob04e 0 7 1f fssjf 0 8 13 eqmry 0 8 1g aj844 0 8 1f ncltn 0 9 13 g08wx 0 9 14 hza4x 0 9 1g btzlt 0 a 14 ipn8t 0 a 15 fhhtj 0 a 1g oe4r5 0 b 15 g2s5o 0 b 1h h2o0o 0 b 1g q0yfc 0 c 15 ietrz 0 c 1i gmgj2 0 c 1h ln6r1 0 d 15 dh958 0 d 16 i8u12 0 d 1i dvqca 0 e 16 jfepv 0 e 17 f2yj6 0 e 1i omv0z 0 f 17 j02dw 0 f 1j lqrhy 0 f 1i ih440 0 g 17 hran5 0 g 18 ir3mw 0 g 1j sclrl 0 h 18 q1p27 0 h 1k jy52m 0 h 1j mmtqm 0 i 18 etaue 0 i 19 j5uiq 0 i 1k hw0di 0 j 19 tt2lv 0 j 1a purfl 0 j 1k 1w8cl 1 k 2d3ll 1 l 1xf1g 2 m mdz8 2 n mm3u 2 o 32ob2 1 p yuv8 2 q bhp2 2 r 2jn48 1 s 3ghfz 2 t 1rfbh 1 u 1y48b 1 v 1lfd8 2 w 14jyf 2 x 8i4u 3 1cm4a4 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, CompactData.parse code (readFan 57) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block050
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block051","import DiskCovering.N26.Residual.FanTopology\n",2912]
section

namespace DiskCovering.N26.Residual.B14.Block051

/-- window, original cyclic data [2, 0, 2, 1, 2, 1, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨579, "e k l l m m n n o o p p q q r r s s t t u u v v w w x x k e y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b y 1o y z z 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c 10 10 1e 1e 1d 1d @1d,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @1r,4 1f 1f 12 13 1g 1g 1f 1f @21,4 1g 1g 13 14 15 15 1g 1g 14 15 1h 1h 1g 1g @2f,4 1h 1h 15 16 1i 1i 1h 1h @2p,4 1i 1i 16 17 1j 1j 1i 1i @2z,4 1j 1j 17 18 1k 1k 1j 1j @39,4 1k 1k 18 19 1a 1a 1k 1k 19 g 2w 1qqz5l 0 k y 1m8382 0 k z 1ojdxu 0 l z 1yx40f 0 l 10 20fw87 0 m 10 1payjg 0 m 11 1ne40e 0 n 11 1sh1sd 0 n 12 1z6uha 0 o 12 1zzovr 0 o 13 1qbkcj 0 p 13 1l5yuf 0 p 14 1j2tp2 0 q 14 1nu8m2 0 q 15 20i2vh 0 r 15 1yaoj6 0 r 16 1z3pu1 0 s 16 1z0x2j 0 s 17 1yip8w 0 t 17 20w2zv 0 t 18 1oemck 0 u 18 1k3i7t 0 u 19 1kys34 0 v 19 1pq1v3 0 v 1a 1w13fl 0 w 1a 1to7ra 0 w 1b 1th91h 0 x 1b 1uw0kt 0 x y mhs5v 0 0 y futwj 0 0 z i8swz 0 0 1c eb2k5 0 1 z n347p 0 1 10 k6lmz 0 1 1c q5go4 0 2 10 gbxmv 0 2 1d ik0bn 0 2 1c p4uj2 0 3 10 hpuhk 0 3 1e g09qf 0 3 1d l6660 0 4 10 d7kqx 0 4 11 i34pr 0 4 1e e5uuz 0 5 11 jet9t 0 5 12 f259t 0 5 1e nxqud 0 6 12 itci8 0 6 1f l4qqu 0 6 1e jcsoh 0 7 12 igcn5 0 7 13 jbetg 0 7 1f r14ut 0 8 13 p7fx3 0 8 1g jpq5s 0 8 1f jwijh 0 9 13 d1occ 0 9 14 g28nc 0 9 1g gagkf 0 a 14 qohfy 0 a 15 m0hjm 0 a 1g ked01 0 b 15 camic 0 b 1h jktm9 0 b 1g kv816 0 c 15 ph7sw 0 c 16 nanj7 0 c 1h 9qhqz 0 d 16 5xw2y 0 d 1i 7lb13 0 d 1h o4ypz 0 e 16 o74vx 0 e 17 mr0h9 0 e 1i 9im78 0 f 17 7chlx 0 f 1j 5u33n 0 f 1i p8n2l 0 g 17 kyh7u 0 g 18 n64l1 0 g 1j k021n 0 h 18 izjgp 0 h 1k bwaxl 0 h 1j rjbxd 0 i 18 h04j8 0 i 19 n3va0 0 i 1k fx3zp 0 j 19 q1ax7 0 j 1a lzfi1 0 j 1k 2f35h 1 k 15fcx 2 l 1515c 2 m 2h44o 1 n 2rt3b 2 o 2acj9 1 p 2wh5j 1 q 1sx8j 2 r mhdi 2 s 1vfij 2 t 2eu6b 1 u 1xopb 1 v 153z4 2 w jwa3 2 x 8jls 3 1ceqy7 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, CompactData.parse code (readFan 57) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block051
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block052","import DiskCovering.N26.Residual.FanTopology\n",2912]
section

namespace DiskCovering.N26.Residual.B14.Block052

/-- window, original cyclic data [2, 1, 1, 2, 0, 2, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨579, "e k l l m m n n o o p p q q r r s s t t u u v v w w x x k e y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b y 1o y z z 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c @17,4 1d 1d 10 11 1e 1e 1d 1d @1h,4 1e 1e 11 12 1f 1f 1e 1e @1r,4 1f 1f 12 13 14 14 1f 1f 13 14 1g 1g 1f 1f 14 14 1h 1h 1g 1g @2b,4 1h 1h 14 15 16 16 1h 1h 15 16 1i 1i 1h 1h @2p,4 1i 1i 16 17 1j 1j 1i 1i @2z,4 1j 1j 17 18 1k 1k 1j 1j @39,4 1k 1k 18 19 1a 1a 1k 1k 19 g 2w 1pkvsu 0 k y 1kqvis 0 k z 1jr0vi 0 l z 1o6hp9 0 l 10 21jh4i 0 m 10 1zxejb 0 m 11 1yav4x 0 n 11 1y8a6q 0 n 12 1r11t8 0 o 12 1mnmhu 0 o 13 1q6q93 0 p 13 1zqunh 0 p 14 1zqunh 0 q 14 1q6q93 0 q 15 1mnmhu 0 r 15 1r11t8 0 r 16 1y8a6q 0 s 16 1yav4x 0 s 17 1zxejb 0 t 17 21jh4i 0 t 18 1o6hp9 0 u 18 1jr0vi 0 u 19 1kqvis 0 v 19 1pkvsu 0 v 1a 1v9i46 0 w 1a 1sy8nn 0 w 1b 1sy8nn 0 x 1b 1v9i46 0 x y pqejs 0 0 y furl6 0 0 z ltvig 0 0 1c h5ya5 0 1 z rqgk4 0 1 10 nfakp 0 1 1c ko3u4 0 2 10 cbels 0 2 1d j8l85 0 2 1c knjft 0 3 10 oey3o 0 3 11 n4yyh 0 3 1d cpd6n 0 4 11 8pjkg 0 4 1e 944du 0 4 1d pujvl 0 5 11 mq7lr 0 5 12 o6dwx 0 5 1e gar0g 0 6 12 ex1h4 0 6 1f apw0s 0 6 1e ndc1w 0 7 12 fuiun 0 7 13 i26ag 0 7 1f c0l4y 0 8 13 iwqxa 0 8 14 fik59 0 8 1f osqon 0 9 14 gg3up 0 9 1g h61hk 0 9 1f osqon 0 a 14 h61hk 0 a 1h gg3up 0 a 1g iwqxa 0 b 14 c0l4y 0 b 15 fik59 0 b 1h fuiun 0 c 15 ndc1w 0 c 16 i26ag 0 c 1h gar0g 0 d 16 apw0s 0 d 1i ex1h4 0 d 1h mq7lr 0 e 16 pujvl 0 e 17 o6dwx 0 e 1i cpd6n 0 f 17 944du 0 f 1j 8pjkg 0 f 1i oey3o 0 g 17 knjft 0 g 18 n4yyh 0 g 1j ko3u4 0 h 18 j8l85 0 h 1k cbels 0 h 1j rqgk4 0 i 18 h5ya5 0 i 19 nfakp 0 i 1k furl6 0 j 19 pqejs 0 j 1a ltvig 0 j 1k 1vda9 1 k 2cdwb 1 l 2pz8q 2 m 1d91w 2 n 32b20 1 o fdmz 2 p fdmz 2 q 32b20 1 r 1d91w 2 s 2pz8q 2 t 2cdwb 1 u 1vda9 1 v 148vf 2 w 148vf 2 x 8ilc 3 1d9bpw 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, CompactData.parse code (readFan 57) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block052
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block053","import DiskCovering.N26.Residual.FanTopology\n",2917]
section

namespace DiskCovering.N26.Residual.B14.Block053

/-- window, original cyclic data [2, 0, 2, 1, 2, 0, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨579, "e k l l m m n n o o p p q q r r s s t t u u v v w w x x k e y z z 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b y 1o y z z 1c 1c y z 10 10 1c 1c z 10 1d 1d 1c 1c 10 10 1e 1e 1d 1d @1d,4 1e 1e 10 11 12 12 1e 1e 11 12 1f 1f 1e 1e @1r,4 1f 1f 12 13 1g 1g 1f 1f @21,4 1g 1g 13 14 15 15 1g 1g 14 15 1h 1h 1g 1g 15 15 1i 1i 1h 1h @2l,4 1i 1i 15 16 17 17 1i 1i 16 17 1j 1j 1i 1i @2z,4 1j 1j 17 18 1k 1k 1j 1j @39,4 1k 1k 18 19 1a 1a 1k 1k 19 g 2w 1ruuyf 0 k y 1na26z 0 k z 1ovynd 0 l z 1ysjxm 0 l 10 23da0k 0 m 10 1s4k5a 0 m 11 1orz7b 0 n 11 1ttjxq 0 n 12 1yuzo3 0 o 12 1yx353 0 o 13 1tm23w 0 p 13 1ojzep 0 p 14 1rk5uz 0 q 14 2266ls 0 q 15 1zprwg 0 r 15 1phkis 0 r 16 1of4zz 0 s 16 1tg4hb 0 s 17 214hd3 0 t 17 22wn46 0 t 18 1qbyil 0 u 18 1lccnx 0 u 19 1j6ryd 0 v 19 1ogniy 0 v 1a 1xbwgt 0 w 1a 1u38lt 0 w 1b 1tp3hv 0 x 1b 1v07p7 0 x y lgi4w 0 0 y exnyv 0 0 z hhbnh 0 0 1c ecws7 0 1 z nhna0 0 1 10 kkea3 0 1 1c q2fxh 0 2 10 g49os 0 2 1d hyrnz 0 2 1c o70yy 0 3 10 giisp 0 3 1e fgdvx 0 3 1d irax6 0 4 10 bp2kj 0 4 11 g0ipc 0 4 1e ex1za 0 5 11 kw2vc 0 5 12 gbqau 0 5 1e jjbyh 0 6 12 ej193 0 6 1f h7g0b 0 6 1e mmcp9 0 7 12 mi421 0 7 13 mzi12 0 7 1f juc93 0 8 13 hldne 0 8 1g en37n 0 8 1f kv5mk 0 9 13 eqyeg 0 9 14 gc033 0 9 1g bw2qa 0 a 14 j2eab 0 a 15 g6ex0 0 a 1g oosge 0 b 15 fs6gn 0 b 1h gy5uj 0 b 1g phyo8 0 c 15 hkmxi 0 c 1i g2qcy 0 c 1h l4y2v 0 d 15 d0us7 0 d 16 hz20h 0 d 1i cxwsg 0 e 16 i4ct5 0 e 17 e4278 0 e 1i oq9ab 0 f 17 ipqkk 0 f 1j ldkvv 0 f 1i htv91 0 g 17 gy3h7 0 g 18 i73tw 0 g 1j swx03 0 h 18 qbgrh 0 h 1k jqw6s 0 h 1j luc8x 0 i 18 e2hkl 0 i 19 ij1d0 0 i 1k hqayx 0 j 19 tpha5 0 j 1a proil 0 j 1k 2dhd4 1 k t3ga 2 l 1ezwf 2 m 2ibec 1 n 1xl6f 2 o 2ilwu 1 p 10otu 2 q gsfu 2 r 2kio2 1 s 3hd3c 2 t 1tgrd 1 u 21c4y 1 v 1nzw7 2 w hbe4 2 x 50qd 3 1cjigf 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, CompactData.parse code (readFan 57) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block053
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block054","import DiskCovering.N26.Residual.FanTopology\n",3213]
section

namespace DiskCovering.N26.Residual.B14.Block054

/-- window, original cyclic data [4, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨651, "e o p p q q r r s s t t u u v v w w x x y y z z 10 10 11 11 o e 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b 1c 1c 1d 1d 1e 1e 1f 1f 12 20 12 13 13 1g 1g 12 13 1h 1h 1g 1g @13,4 1h 1h 13 14 1i 1i 1h 1h @1d,4 1i 1i 14 15 16 16 1i 1i 15 16 1j 1j 1i 1i @1r,4 1j 1j 16 17 1k 1k 1j 1j @21,4 1k 1k 17 18 1l 1l 1k 1k @2b,4 1l 1l 18 19 1a 1a 1l 1l 19 1a 1m 1m 1l 1l @2p,4 1m 1m 1a 1b 1n 1n 1m 1m @2z,4 1n 1n 1b 1c 1d 1d 1n 1n 1c 1d 1o 1o 1n 1n @3d,4 1o 1o 1d 1e 1p 1p 1o 1o @3n,4 1p 1p 1e 1f 12 12 1p 1p 1f 12 1g 1g 1p 1p 12 c 38 22utxz 0 o 12 20a548 0 o 13 1xuc6m 0 p 13 1xswim 0 p 14 1qy6sl 0 q 14 1mvbbl 0 q 15 1mvbbl 0 r 15 1qy6sl 0 r 16 1xswim 0 s 16 1xuc6m 0 s 17 20a548 0 t 17 22utxz 0 t 18 1ivvsh 0 u 18 1dmk4h 0 u 19 1o9xa9 0 v 19 1t3phq 0 v 1a 23d12a 0 w 1a 2679sf 0 w 1b 1l2oh7 0 x 1b 1ezwui 0 x 1c 1ezwui 0 y 1c 1l2oh7 0 y 1d 2679sf 0 z 1d 23d12a 0 z 1e 1t3phq 0 10 1e 1o9xa9 0 10 1f 1dmk4h 0 11 1f 1ivvsh 0 11 12 m9s95 0 0 12 smznx 0 0 13 sd7an 0 0 1g 49eqj 0 1 13 2srff 0 1 1h 30s33 0 1 1g u49vf 0 2 13 otjzi 0 2 14 t0pgc 0 2 1h c53uy 0 3 14 bbslo 0 3 1i 6vrwe 0 3 1h ou2nb 0 4 14 eb323 0 4 15 k6uu7 0 4 1i eb323 0 5 15 ou2nb 0 5 16 k6uu7 0 5 1i c53uy 0 6 16 6vrwe 0 6 1j bbslo 0 6 1i otjzi 0 7 16 u49vf 0 7 17 t0pgc 0 7 1j 49eqj 0 8 17 30s33 0 8 1k 2srff 0 8 1j smznx 0 9 17 m9s95 0 9 18 sd7an 0 9 1k ert7b 0 a 18 dtdoj 0 a 1l 893c5 0 a 1k 10c7n8 0 b 18 kolcw 0 b 19 v2uu3 0 b 1l 4bn08 0 c 19 6h17s 0 c 1a 57ayk 0 c 1l 149i4t 0 d 1a spvqj 0 d 1m xwca9 0 d 1l 6kxht 0 e 1a 6662b 0 e 1b 71bqh 0 e 1m 166hsm 0 f 1b 11tpry 0 f 1n sq1s2 0 f 1m gq8fg 0 g 1b b1r7y 0 g 1c eh48h 0 g 1n b1r7y 0 h 1c gq8fg 0 h 1d eh48h 0 h 1n 166hsm 0 i 1d sq1s2 0 i 1o 11tpry 0 i 1n 6662b 0 j 1d 6kxht 0 j 1e 71bqh 0 j 1o 149i4t 0 k 1e xwca9 0 k 1p spvqj 0 k 1o 6h17s 0 l 1e 4bn08 0 l 1f 57ayk 0 l 1p kolcw 0 m 1f 10c7n8 0 m 12 v2uu3 0 m 1p ert7b 0 n 12 893c5 0 n 1g dtdoj 0 n 1p 3fk99 2 o 1cwho 2 p 3068p 1 q 3068p 1 r 1cwho 2 s 3fk99 2 t 3xn3z 1 u 2c7u2 1 v 4vwmq 2 w 3bgbn 1 x 3bgbn 1 y 4vwmq 2 z 2c7u2 1 10 3xn3z 1 11 1nwp 3 1d84am 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩,⟨0,14,23⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 62 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 62 code = true := by native_decide

theorem sound : ∃ p : FanPacket 62, CompactData.parse code (readFan 62) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block054
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block055","import DiskCovering.N26.Residual.FanTopology\n",3191]
section

namespace DiskCovering.N26.Residual.B14.Block055

/-- window, original cyclic data [4, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2]. -/
def code : CompactData.Payload := ⟨651, "e o p p q q r r s s t t u u v v w w x x y y z z 10 10 11 11 o e 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b 1c 1c 1d 1d 1e 1e 1f 1f 12 20 12 13 13 1g 1g 12 13 1h 1h 1g 1g @13,4 1h 1h 13 14 1i 1i 1h 1h @1d,4 1i 1i 14 15 16 16 1i 1i 15 16 1j 1j 1i 1i @1r,4 1j 1j 16 17 1k 1k 1j 1j @21,4 1k 1k 17 18 19 19 1k 1k 18 19 1l 1l 1k 1k @2f,4 1l 1l 19 1a 1m 1m 1l 1l @2p,4 1m 1m 1a 1b 1n 1n 1m 1m @2z,4 1n 1n 1b 1c 1d 1d 1n 1n 1c 1d 1o 1o 1n 1n @3d,4 1o 1o 1d 1e 1p 1p 1o 1o @3n,4 1p 1p 1e 1f 12 12 1p 1p 1f 12 1g 1g 1p 1p 12 c 38 21vh3s 0 o 12 1zhv08 0 o 13 1zhv08 0 p 13 21vh3s 0 p 14 1isovi 0 q 14 1dqtvi 0 q 15 1oeybb 0 r 15 1t98vw 0 r 16 1zpowo 0 s @4,4 17 1t98vw 0 t 17 1oeybb 0 t 18 1dqtvi 0 u 18 1isovi 0 u 19 21vh3s 0 v 19 1zhv08 0 v 1a 1zhv08 0 w 1a 21vh3s 0 w 1b 1isovi 0 x 1b 1dqtvi 0 x 1c 1oeybb 0 y 1c 1t98vw 0 y 1d 1zpowo 0 z @4,4 1e 1t98vw 0 10 1e 1oeybb 0 10 1f 1dqtvi 0 11 1f 1isovi 0 11 12 n3dlb 0 0 12 tf3gv 0 0 13 t80c3 0 0 1g 3b3um 0 1 13 25qnr 0 1 1h 25qnr 0 1 1g tf3gv 0 2 13 n3dlb 0 2 14 t80c3 0 2 1h ciy6v 0 3 14 bm7tw 0 3 1i 6w8sx 0 3 1h 1159yk 0 4 14 l5nvc 0 4 15 vto6z 0 4 1i 4v802 0 5 15 7etpo 0 5 16 60xso 0 5 1i zwewp 0 6 16 paerq 0 6 1j vcz9w 0 6 1i bdqf1 0 7 16 bdqf1 0 7 17 c5jtu 0 7 1j zwewp 0 8 17 vcz9w 0 8 1k paerq 0 8 1j 7etpo 0 9 17 4v802 0 9 18 60xso 0 9 1k l5nvc 0 a 18 1159yk 0 a 19 vto6z 0 a 1k ciy6v 0 b 19 6w8sx 0 b 1l bm7tw 0 b 1k n3dlb 0 c 19 tf3gv 0 c 1a t80c3 0 c 1l 3b3um 0 d 1a 25qnr 0 d 1m 25qnr 0 d 1l tf3gv 0 e 1a n3dlb 0 e 1b t80c3 0 e 1m ciy6v 0 f 1b bm7tw 0 f 1n 6w8sx 0 f 1m 1159yk 0 g 1b l5nvc 0 g 1c vto6z 0 g 1n 4v802 0 h 1c 7etpo 0 h 1d 60xso 0 h 1n zwewp 0 i 1d paerq 0 i 1o vcz9w 0 i 1n bdqf1 0 j 1d bdqf1 0 j 1e c5jtu 0 j 1o zwewp 0 k 1e vcz9w 0 k 1p paerq 0 k 1o 7etpo 0 l 1e 4v802 0 l 1f 60xso 0 l 1p l5nvc 0 m 1f 1159yk 0 m 12 vto6z 0 m 1p ciy6v 0 n 12 6w8sx 0 n 1g bm7tw 0 n 1p 36nj6 2 o 36nj6 2 p 3wii4 1 q 25f3n 1 r 2kih2 2 s 25f3n 1 t 3wii4 1 u 36nj6 2 v 36nj6 2 w 3wii4 1 x 25f3n 1 y 2kih2 2 z 25f3n 1 10 3wii4 1 11 1l79 3 1eabou 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩,⟨0,14,23⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 62 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 62 code = true := by native_decide

theorem sound : ∃ p : FanPacket 62, CompactData.parse code (readFan 62) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block055
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block056","import DiskCovering.N26.Residual.FanTopology\n",3273]
section

namespace DiskCovering.N26.Residual.B14.Block056

/-- window, original cyclic data [4, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨669, "e p q q r r s s t t u u v v w w x x y y z z 10 10 11 11 12 12 p e 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b 1c 1c 1d 1d 1e 1e 1f 1f 1g 1g 13 23 13 14 14 1h 1h 13 14 1i 1i 1h 1h @13,4 1i 1i 14 15 1j 1j 1i 1i @1d,4 1j 1j 15 16 1k 1k 1j 1j @1n,4 1k 1k 16 17 1l 1l 1k 1k @1x,4 1l 1l 17 18 19 19 1l 1l 18 19 1m 1m 1l 1l @2b,4 1m 1m 19 1a 1n 1n 1m 1m @2l,4 1n 1n 1a 1b 1o 1o 1n 1n @2v,4 1o 1o 1b 1c 1d 1d 1o 1o 1c 1d 1p 1p 1o 1o @39,4 1p 1p 1d 1e 1q 1q 1p 1p @3j,4 1q 1q 1e 1f 1r 1r 1q 1q @3t,4 1r 1r 1f 1g 13 13 1r 1r 1g 13 1h 1h 1r 1r 13 b 3b 1vty3g 0 p 13 1ue51w 0 p 14 1vlct2 0 q 14 1uthd2 0 q 15 1uthd2 0 r 15 1vlct2 0 r 16 1ue51w 0 s 16 1vty3g 0 s 17 1mzc05 0 t 17 1iatq3 0 t 18 1i8u4v 0 u 18 1mzon7 0 u 19 1wllp5 0 v 19 1vzxte 0 v 1a 1vxwt7 0 w 1a 1wivbh 0 w 1b 1n3zze 0 x 1b 1idl1f 0 x 1c 1idl1f 0 y 1c 1n3zze 0 y 1d 1wivbh 0 z 1d 1vxwt7 0 z 1e 1vzxte 0 10 1e 1wllp5 0 10 1f 1mzon7 0 11 1f 1i8u4v 0 11 1g 1iatq3 0 12 1g 1mzc05 0 12 13 lvrkf 0 0 13 ovtlh 0 0 14 mkez2 0 0 1h fscsx 0 1 14 amxyd 0 1 1i cmqbp 0 1 1h n8do5 0 2 14 ngnx3 0 2 15 l1lud 0 2 1i dbv63 0 3 15 9mpd0 0 3 1j 9mpd0 0 3 1i ngnx3 0 4 15 n8do5 0 4 16 l1lud 0 4 1j fscsx 0 5 16 cmqbp 0 5 1k amxyd 0 5 1j ovtlh 0 6 16 lvrkf 0 6 17 mkez2 0 6 1k mx4fe 0 7 17 ma2io 0 7 1l fun86 0 7 1k p1dv5 0 8 17 gt08o 0 8 18 khcxx 0 8 1l gxbz6 0 9 18 pca37 0 9 19 ks5v0 0 9 1l n6x45 0 a 19 fym00 0 a 1m m8gio 0 a 1l lrjnt 0 b 19 ohra7 0 b 1a mqia3 0 b 1m ipm3x 0 c 1a dvgk2 0 c 1n dw4gy 0 c 1m ojrkg 0 d 1a lumq4 0 d 1b mrz44 0 d 1n n2fxv 0 e 1b m44gz 0 e 1o fwvqr 0 e 1n p8dxe 0 f 1b gw6sm 0 f 1c kmrwc 0 f 1o gw6sm 0 g 1c p8dxe 0 g 1d kmrwc 0 g 1o n2fxv 0 h 1d fwvqr 0 h 1p m44gz 0 h 1o lumq4 0 i 1d ojrkg 0 i 1e mrz44 0 i 1p ipm3x 0 j 1e dw4gy 0 j 1q dvgk2 0 j 1p ohra7 0 k 1e lrjnt 0 k 1f mqia3 0 k 1q n6x45 0 l 1f m8gio 0 l 1r fym00 0 l 1q pca37 0 m 1f gxbz6 0 m 1g ks5v0 0 m 1r gt08o 0 n 1g p1dv5 0 n 13 khcxx 0 n 1r mx4fe 0 o 13 fun86 0 o 1h ma2io 0 o 1r 190hr 2 p 59gj 2 q 59gj 2 r 190hr 2 s 2edmi 1 t 2d2ad 1 u 20j4r 2 v 1z72b 2 w 2d1fb 1 x 2d1fb 1 y 1z72b 2 z 20j4r 2 10 2d2ad 1 11 2edmi 1 12 b92x 3 1cekic 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,23,22⟩,⟨11,12,23⟩,⟨12,24,23⟩,⟨12,13,24⟩,⟨13,0,24⟩,⟨0,14,24⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 64 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 64 code = true := by native_decide

theorem sound : ∃ p : FanPacket 64, CompactData.parse code (readFan 64) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block056
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block057","import DiskCovering.N26.Residual.FanTopology\n",3273]
section

namespace DiskCovering.N26.Residual.B14.Block057

/-- window, original cyclic data [4, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2]. -/
def code : CompactData.Payload := ⟨669, "e p q q r r s s t t u u v v w w x x y y z z 10 10 11 11 12 12 p e 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b 1c 1c 1d 1d 1e 1e 1f 1f 1g 1g 13 23 13 14 14 1h 1h 13 14 1i 1i 1h 1h @13,4 1i 1i 14 15 1j 1j 1i 1i @1d,4 1j 1j 15 16 1k 1k 1j 1j @1n,4 1k 1k 16 17 18 18 1k 1k 17 18 1l 1l 1k 1k @21,4 1l 1l 18 19 1m 1m 1l 1l @2b,4 1m 1m 19 1a 1n 1n 1m 1m @2l,4 1n 1n 1a 1b 1o 1o 1n 1n @2v,4 1o 1o 1b 1c 1d 1d 1o 1o 1c 1d 1p 1p 1o 1o @39,4 1p 1p 1d 1e 1q 1q 1p 1p @3j,4 1q 1q 1e 1f 1r 1r 1q 1q @3t,4 1r 1r 1f 1g 13 13 1r 1r 1g 13 1h 1h 1r 1r 13 b 3b 1vz3rx 0 p 13 1uogj7 0 p 14 1w8x2x 0 q 14 1w8s0q 0 q 15 1uoqup 0 r 15 1vyy1k 0 r 16 1mxcij 0 s 16 1ibg7o 0 s 17 1ibg7o 0 t 17 1mxcij 0 t 18 1vyy1k 0 u 18 1uoqup 0 u 19 1w8s0q 0 v 19 1w8x2x 0 v 1a 1uogj7 0 w 1a 1vz3rx 0 w 1b 1mxlb5 0 x 1b 1ibpq3 0 x 1c 1icis7 0 y 1c 1n1xex 0 y 1d 1wipcj 0 z 1d 1vyfhm 0 z 1e 1vyfhm 0 10 1e 1wipcj 0 10 1f 1n1xex 0 11 1f 1icis7 0 11 1g 1ibpq3 0 12 1g 1mxlb5 0 12 13 m3sid 0 0 13 p8tt6 0 0 14 mu134 0 0 1h fqtlc 0 1 14 aixux 0 1 1i cbxu6 0 1 1h nmrsp 0 2 14 nmpp8 0 2 15 lsp5z 0 2 1i fr0uy 0 3 15 cc5id 0 3 1j aj03c 0 3 1i p8790 0 4 15 m2w7p 0 4 16 mtl00 0 4 1j mmzag 0 5 16 m02pp 0 5 1k fgwon 0 5 1j pfu0p 0 6 16 h0fq9 0 6 17 krun3 0 6 1k h0fq9 0 7 17 pfu0p 0 7 18 krun3 0 7 1k mmzag 0 8 18 fgwon 0 8 1l m02pp 0 8 1k m2w7p 0 9 18 p8790 0 9 19 mtl00 0 9 1l fr0uy 0 a 19 aj03c 0 a 1m cc5id 0 a 1l nmpp8 0 b 19 nmrsp 0 b 1a lsp5z 0 b 1m fqtlc 0 c 1a cbxu6 0 c 1n aixux 0 c 1m p8tt6 0 d 1a m3sid 0 d 1b mu134 0 d 1n mmqbb 0 e 1b m03rr 0 e 1o fgrl0 0 e 1n pgltg 0 f 1b h1eq5 0 f 1c ks4pa 0 f 1o h103c 0 g 1c pg0v7 0 g 1d kscjy 0 g 1o n43w5 0 h 1d fyg4c 0 h 1p m7u3d 0 h 1o m052a 0 i 1d oqfoh 0 i 1e mxuy8 0 i 1p ioics 0 j 1e dvc6o 0 j 1q dvc6o 0 j 1p oqfoh 0 k 1e m052a 0 k 1f mxuy8 0 k 1q n43w5 0 l 1f m7u3d 0 l 1r fyg4c 0 l 1q pg0v7 0 m 1f h103c 0 m 1g kscjy 0 m 1r h1eq5 0 n 1g pgltg 0 n 13 ks4pa 0 n 1r mmqbb 0 o 13 fgrl0 0 o 1h m03rr 0 o 1r 1ayg2 2 p tt0a 2 q 1ax8w 2 r 2f2zb 1 s 2f2zb 1 t 1ax8w 2 u tt0a 2 v 1ayg2 2 w 2f392 1 x 2cryk 1 y 1z1p6 2 z 1z1p6 2 10 2cryk 1 11 2f392 1 12 ba2o 3 1c0nyb 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,23,22⟩,⟨11,12,23⟩,⟨12,24,23⟩,⟨12,13,24⟩,⟨13,0,24⟩,⟨0,14,24⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 64 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 64 code = true := by native_decide

theorem sound : ∃ p : FanPacket 64, CompactData.parse code (readFan 64) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block057
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block058","import DiskCovering.N26.Residual.FanTopology\n",1788]
section

namespace DiskCovering.N26.Residual.B14.Block058

/-- attachment, original cyclic data [0, 2, 0]. -/
def code : CompactData.Payload := ⟨291, "e 4 5 5 6 6 7 7 8 8 9 9 a a b b c c d d e e f f g g h h 4 e i j j k k l l m m n n o o p p q q r r s s t t u u v v i c i x x w w i i j j x x i j k k x x j k w w x x k w 1k 1vnftw 0 4 i 1lnq5i 0 4 j 1lnq5i 0 5 j 1vnftw 0 5 k 228thk 0 6 k 1x0q84 0 6 l 1w1t8u 0 7 l 1wawib 0 7 m 1wdb8x 0 8 m 1wcql7 0 8 n 1wcluo 0 9 n 1wcn03 0 9 o 1wcncx 0 a o 1wcnap 0 a p 1wcnbp 0 b p 1wcnbv 0 b q 1wcnbv 0 c q 1wcnbp 0 c r 1wcnap 0 d r 1wcncx 0 d s 1wcn03 0 e s 1wcluo 0 e t 1wcql7 0 f t 1wdb8x 0 f u 1wawib 0 g u 1w1t8u 0 g v 1x0q84 0 h v 228thk 0 h i wp4xo 0 0 i 3r669 0 0 x v1ht1 0 0 w 6mlpd 0 1 i 51gzj 0 1 j 35bk7 0 1 x 51gzj 0 2 j 6mlpd 0 2 k 35bk7 0 2 x wp4xo 0 3 k v1ht1 0 3 w 3r669 0 3 x 2kvzq 1 4 2kvzq 1 5 2kslv 2 6 h7nt 1 7 b41u 1 8 bh7i 1 9 bggd 1 a bghm 1 b bghm 1 c bggd 1 d bh7i 1 e b41u 1 f h7nt 1 g 2kslv 2 h bdu9 3 199rpa 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,14,15⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 34 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 34 code = true := by native_decide

theorem sound : ∃ p : FanPacket 34, CompactData.parse code (readFan 34) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block058
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block059","import DiskCovering.N26.Residual.FanTopology\n",1844]
section

namespace DiskCovering.N26.Residual.B14.Block059

/-- attachment, original cyclic data [0, 3, 0]. -/
def code : CompactData.Payload := ⟨309, "e 5 6 6 7 7 8 8 9 9 a a b b c c d d e e f f g g h h i i 5 e j k k l l m m n n o o p p q q r r s s t t u u v v w w j f j y y x x j j k k y y j k l l y y k l m m y y l m x x y y m v 1n 1dpayl 0 5 j 15hoq0 0 5 k 17otyv 0 6 @4,4 l 15hoq0 0 7 l 1dpayl 0 7 m 37r4ua 0 8 m 2wt67b 0 8 n 2w5mqv 0 9 n 2wlml0 0 9 o 2wm7b8 0 a o 2wxit0 0 a p 2wxqyq 0 b p 2x62i5 0 b q 2x68an 0 c q 2xakgc 0 c r 2xamiz 0 d @4,4 s 2xakgc 0 e s 2x68an 0 e t 2x62i5 0 f t 2wxqyq 0 f u 2wxit0 0 g u 2wm7b8 0 g v 2wlml0 0 h v 2w5mqv 0 h w 2wt67b 0 i w 37r4ua 0 i j 1poarp 0 0 j oa77f 0 0 y 17fo63 0 0 x 10xx27 0 1 j fab0b 0 1 k wrlg3 0 1 y a0kfm 0 2 k a0kfm 0 2 l 6hpdj 0 2 y fab0b 0 3 l 10xx27 0 3 m wrlg3 0 3 y 1poarp 0 4 m 17fo63 0 4 x oa77f 0 4 y 42iid 1 5 6dsb3 1 6 42iid 1 7 6x45n 2 8 1d8kj 1 9 17yrx 1 a 15p87 1 b 149v6 1 c 13sl0 1 d 149v6 1 e 15p87 1 f 17yrx 1 g 1d8kj 1 h 6x45n 2 i siuw 3 i15jc 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,14,15⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 35 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 35 code = true := by native_decide

theorem sound : ∃ p : FanPacket 35, CompactData.parse code (readFan 35) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block059
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block060","import DiskCovering.N26.Residual.FanTopology\n",1917]
section

namespace DiskCovering.N26.Residual.B14.Block060

/-- attachment, original cyclic data [0, 1, 1, 0]. -/
def code : CompactData.Payload := ⟨327, "e 6 7 7 8 8 9 9 a a b b c c d d e e f f g g h h i i j j 6 e k l l m m n n o o p p q q r r s s t t u u v v w w x x k i k z z y y k k l l z z k l 10 10 z z @19,4 10 10 l m y y 10 10 m y z z 10 10 y u 1q 1u6jb9 0 6 k 1nleqv 0 6 l 1nleqv 0 7 l 1u6jb9 0 7 m 2ht0go 0 8 m 2dfhx8 0 8 n 2cu7u7 0 9 n 2cxr0i 0 9 o 2cyky1 0 a o 2cygqi 0 a p 2cygn4 0 b p 2cyh17 0 b q 2cyho3 0 c q 2cyhub 0 c r 2cyi6e 0 d r 2cyi8o 0 d s 2cyi8o 0 e s 2cyi6e 0 e t 2cyhub 0 f t 2cyho3 0 f u 2cyh17 0 g u 2cygn4 0 g v 2cygqi 0 h v 2cyky1 0 h w 2cxr0i 0 i w 2cu7u7 0 i x 2dfhx8 0 j x 2ht0go 0 j k zjura 0 0 k 4oxur 0 0 z zltpi 0 0 y i10er 0 1 k hdnwn 0 1 l 4m4n6 0 1 z 4vq4y 0 2 l 4ja9o 0 2 10 4ja9o 0 2 z hdnwn 0 3 l i10er 0 3 m 4m4n6 0 3 10 zjura 0 4 m zltpi 0 4 y 4oxur 0 4 10 4y7eq 0 5 y 4jdoz 0 5 z 4jdoz 0 5 10 2nlc1 1 6 2nlc1 1 7 2osrl 2 8 dlo8 1 9 angy 1 a aqfu 1 b aq1k 1 c apvn 1 d apvn 1 e aq1k 1 f aqfu 1 g angy 1 h dlo8 1 i 2osrl 2 j gu95 3 zgpjv 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,16,15⟩,⟨1,2,16⟩,⟨2,14,16⟩,⟨14,15,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 37 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 37 code = true := by native_decide

theorem sound : ∃ p : FanPacket 37, CompactData.parse code (readFan 37) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block060
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block061","import DiskCovering.N26.Residual.FanTopology\n",1994]
section

namespace DiskCovering.N26.Residual.B14.Block061

/-- attachment, original cyclic data [0, 1, 2, 0]. -/
def code : CompactData.Payload := ⟨345, "e 7 8 8 9 9 a a b b c c d d e e f f g g h h i i j j k k 7 e l m m n n o o p p q q r r s s t t u u v v w w x x y y l l l 10 10 z z l l m m 10 10 l m 11 11 10 10 @19,4 11 11 m n o o 11 11 n o z z 11 11 o z 10 10 11 11 z t 1t 1ninj0 0 7 l 1g1gwr 0 7 m 1a69cf 0 8 m 18jifw 0 8 n 1b3zif 0 9 n 1l2f0b 0 9 o 2yu65t 0 a o 2pcdvv 0 a p 2oned9 0 b p 2ouwcu 0 b q 2ovm6s 0 c q 2oyy3y 0 c r 2oz2ij 0 d r 2p1oaw 0 d s 2p1rmc 0 e s 2p36au 0 e t 2p37il 0 f t 2p38dh 0 f u 2p378s 0 g u 2p1u6f 0 g v 2p1qxf 0 h v 2oz6fw 0 h w 2oz21z 0 i w 2ovqpm 0 i x 2ov21h 0 j x 2onnrs 0 j y 2pcpz5 0 k y 2yk19r 0 k l 1shkoh 0 0 l 78ubj 0 0 10 1qrltp 0 0 z h4j4f 0 1 l ejuqx 0 1 m 8e2mz 0 1 10 b0ajx 0 2 m c1h09 0 2 11 7j84h 0 2 10 jwh4c 0 3 m gll6z 0 3 n ayj1s 0 3 11 d0i5n 0 4 n ikmla 0 4 o bxvew 0 4 11 1wplg7 0 5 o 1rf410 0 5 z d43ex 0 5 11 71eje 0 6 z 83mml 0 6 10 7xt1g 0 6 11 2652g 1 7 65w43 1 8 2qs8u 1 9 5x8bu 2 a z6ao 1 b v2ee 1 c uf2u 1 d tybp 1 e tse6 1 f txxn 1 g uecb 1 h v1j9 1 i yzzf 1 j 5fdtp 2 k rcu1 3 oe7au 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,16,15⟩,⟨1,2,16⟩,⟨2,3,16⟩,⟨3,14,16⟩,⟨14,15,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 38 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 38 code = true := by native_decide

theorem sound : ∃ p : FanPacket 38, CompactData.parse code (readFan 38) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block061
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block062","import DiskCovering.N26.Residual.FanTopology\n",1994]
section

namespace DiskCovering.N26.Residual.B14.Block062

/-- attachment, original cyclic data [0, 2, 1, 0]. -/
def code : CompactData.Payload := ⟨345, "e 7 8 8 9 9 a a b b c c d d e e f f g g h h i i j j k k 7 e l m m n n o o p p q q r r s s t t u u v v w w x x y y l l l 10 10 z z l l m m 10 10 l m n n 10 10 m n 11 11 10 10 @1d,4 11 11 n o z z 11 11 o z 10 10 11 11 z t 1t 1l2f0b 0 7 l 1b3zif 0 7 m 18jifw 0 8 m 1a69cf 0 8 n 1g1gwr 0 9 n 1ninj0 0 9 o 2yk19r 0 a o 2pcpz5 0 a p 2onnrs 0 b p 2ov21h 0 b q 2ovqpm 0 c q 2oz21z 0 c r 2oz6fw 0 d r 2p1qxf 0 d s 2p1u6f 0 e s 2p378s 0 e t 2p38dh 0 f t 2p37il 0 f u 2p36au 0 g u 2p1rmc 0 g v 2p1oaw 0 h v 2oz2ij 0 h w 2oyy3y 0 i w 2ovm6s 0 i x 2ouwcu 0 j x 2oned9 0 j y 2pcdvv 0 k y 2yu65t 0 k l 1wplg7 0 0 l d43ex 0 0 10 1rf410 0 0 z ikmla 0 1 l d0i5n 0 1 m bxvew 0 1 10 gll6z 0 2 m jwh4c 0 2 n ayj1s 0 2 10 b0ajx 0 3 n 7j84h 0 3 11 c1h09 0 3 10 ejuqx 0 4 n h4j4f 0 4 o 8e2mz 0 4 11 1shkoh 0 5 o 1qrltp 0 5 z 78ubj 0 5 11 71eje 0 6 z 7xt1g 0 6 10 83mml 0 6 11 2qs8u 1 7 65w43 1 8 2652g 1 9 5fdtp 2 a yzzf 1 b v1j9 1 c uecb 1 d txxn 1 e tse6 1 f tybp 1 g uf2u 1 h v2ee 1 i z6ao 1 j 5x8bu 2 k rcu1 3 oe7au 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,14,16⟩,⟨14,15,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 38 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 38 code = true := by native_decide

theorem sound : ∃ p : FanPacket 38, CompactData.parse code (readFan 38) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block062
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block063","import DiskCovering.N26.Residual.FanTopology\n",3291]
section

namespace DiskCovering.N26.Residual.B14.Block063

/-- inward, original cyclic data [0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 6]. -/
def code : CompactData.Payload := ⟨669, "e p q q r r s s t t u u v v w w x x y y z z 10 10 11 11 12 12 p e 13 14 14 15 15 16 16 17 17 18 18 19 19 1a 1a 1b 1b 1c 1c 1d 1d 1e 1e 1f 1f 1g 1g 13 23 13 1i 1i 1h 1h 13 13 14 14 1i 1i 13 14 15 15 1i 1i 14 15 1j 1j 1i 1i @1d,4 1j 1j 15 16 1k 1k 1j 1j @1n,4 1k 1k 16 17 18 18 1k 1k 17 18 1l 1l 1k 1k @21,4 1l 1l 18 19 1m 1m 1l 1l @2b,4 1m 1m 19 1a 1b 1b 1m 1m 1a 1b 1n 1n 1m 1m @2p,4 1n 1n 1b 1c 1o 1o 1n 1n @2z,4 1o 1o 1c 1d 1e 1e 1o 1o 1d 1e 1p 1p 1o 1o @3d,4 1p 1p 1e 1f 1q 1q 1p 1p @3n,4 1q 1q 1f 1g 13 13 1q 1q 1g 13 1h 1h 1q 1q 13 1n 1o 1o 1r 1r 1n b 3b 1zuucm 0 p 13 1oh410 0 p 14 1qni7l 0 q 14 1vhjno 0 q 15 23y3vz 0 r 15 27tovx 0 r 16 1j58up 0 s 16 1db4fd 0 s 17 1i0k1o 0 t 17 1nsaud 0 t 18 2814e0 0 u 18 28q84y 0 u 19 1llp5l 0 v 19 1fmm1p 0 v 1a 1cz3md 0 w 1a 1iimr5 0 w 1b 2ae6ia 0 x 1b 2a0kno 0 x 1c 1qfzsq 0 y 1c 1jxsmo 0 y 1d 1dx6y7 0 z 1d 1jt942 0 z 1e 26o99b 0 10 1e 23dwzp 0 10 1f 1vh7g7 0 11 1f 1qm8k2 0 11 1g 1oz7n4 0 12 1g 20ge0c 0 12 13 o8207 0 0 13 gjfmm 0 0 1i epxa8 0 0 1h luonh 0 1 13 d4418 0 1 14 j7g8j 0 1 1i 7tvtn 0 2 14 and7d 0 2 15 8br7s 0 2 1i vr9bz 0 3 15 nqfbu 0 3 1j pa9hf 0 3 1i 963ta 0 4 15 7z7jw 0 4 16 9d0en 0 4 1j 114ovp 0 5 16 y9b3q 0 5 1k o986c 0 5 1j m1xvi 0 6 16 e0u0w 0 6 17 isi42 0 6 1k 6okav 0 7 17 a0q6k 0 7 18 8dcvi 0 7 1k 1bclzv 0 8 18 wp9jd 0 8 1l 15s5kl 0 8 1k 17eyf 0 9 18 16kcv 0 9 19 1b7cw 0 9 1l 1bu6bk 0 a 19 170zos 0 a 1m wljoq 0 a 1l c68mh 0 b 19 80kzc 0 b 1a aajbw 0 b 1m c0510 0 c 1a ied34 0 c 1b fky51 0 c 1m 17gyfc 0 d 1b t5qv0 0 d 1n 13eief 0 d 1m 105ss 0 e 1b 10r4a 0 e 1c 13qdl 0 e 1n 1fmsyt 0 f 1c 1aiafv 0 f 1o 10nnid 0 f 1n 7ezk6 0 g 1c 500ql 0 g 1d 64a2r 0 g 1o e4hwy 0 h 1d ltm51 0 h 1e i9gv0 0 h 1o yxasa 0 i 1e nasxx 0 i 1p w7s7r 0 i 1o 9796v 0 j 1e ag9qs 0 j 1f anh3d 0 j 1p ugo0n 0 k 1f ogrqi 0 k 1q mqv9o 0 k 1p bd591 0 l 1f 8cghg 0 l 1g 8wmur 0 l 1q ctnm0 0 m 1g lbpx9 0 m 13 ir3ne 0 m 1q o4ao8 0 n 13 eojbo 0 n 1h ggo10 0 n 1q es4ur 0 o 1n es4ur 0 o 1o i390z 0 o 1r au6h 2 p 2yrlt 1 q 4g1yt 2 r 417o3 1 s 3b35t 1 t 682nb 2 u 3lqxq 1 v 4af2r 1 w 6r2ju 2 x 2x7e0 1 y 48afn 1 z 41j5l 2 10 2xv6o 1 11 fwvk 2 12 urn 3 19ppl3 4"⟩

def physicalFaces : FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩,⟨0,14,23⟩,⟨20,21,24⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : FanTopology.boundTo 64 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 64 code = true := by native_decide

theorem sound : ∃ p : FanPacket 64, CompactData.parse code (readFan 64) = some p ∧
    AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Residual.B14.Block063
end
