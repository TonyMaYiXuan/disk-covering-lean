module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
public import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
public import DiskCovering.N19.Lower.Hexagon.CentralTrigData
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
meta import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
meta import DiskCovering.N19.Lower.Hexagon.CentralTrigData

@[expose] public section

/-! Deterministic central-range partition subtree with 295 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block107
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (5 / 8), (3 / 4)], ![(1207 / 1600), (3 / 4), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨987, "y 2 a95loijf cre66i9s 0 2f 3k 1 b g 0 367 4xs 1 l w 2 1zdbmqmh 2jvmu3nk 0 65r 9vk 1 15 1s 2 4vck757f 6dp3394w 2 2ir0z9yh 36ujjmkg 2 18zo4ob5 \
1lf9rta8 2 a62ust6n @x,2 2i1 3y8 0 6j1 9vk 0 cvf jr4 2 9trv9zrl @c,2 d8p jr4 1 17 1s 1 n w 0 3jh 4xs 0 6wb @l,2 dlz jr4 0 79l 9vk 2 algl7byh @o,1 2 \
57njpymh @1c,2 5646a3y3 @3,2 23od9ix5 @1r,1 2 r w 2 2o4u0rbt @1l,1 0 c4v jr4 1 29 3k 2 auotug0r @1c,2 p6x 13i8 2 aw87aap5 @6,2 1 2 3 4 5 6 -4e3kr 287 7 8 \
-62hzo 48 -614m3 2m 8 -63wk4 y -62j6j 2t 9 6 -4bd0i -5v 7 a -615zy 4q -5zs0y 1a -61602 2o 6 -4beeh -6d 7 b -5zsth 50 c -477ah 1a -5yeuh 2s -5zstl 4 5 6 \
-4fi57 -9a -66pp7 4o 9 6 -4e65e q -63z4y 5e 6 -4csyx -2p -62lyh 5t 4 5 d 7 8 e @1m,1 -c0 -7saz8 2f f -7sc5z i -7qy6z 1g 8 -7tpjo -k -7sc63 36 7 8 g @f,1 \
-1z -9i3ys 2p f -9i55j m g -7pjmj 1p -9gr6j 34 8 -9jij8 -3z @b,2 3p -9i5qz 1w 9 d 7 a e -5zrfi -8w -7pkf2 2u e -5ydgi -1d -7pl0i 2y a -7qyzi -3 -7qzky 1n \
7 a g @f,1 -4 -9fdem 3a g -7o6g2 -1k -9fe02 3g a -9i6ji -8 -9gski 1z d 7 b e -5ye91 -9u -7o78l 33 e -5x0a1 -1m -7o7u1 38 b -7r0dh 0 -7pmeh 1o 7 b g @f,1 \
1 -9fesl 3n g @f,1 -1u -9e0tl 3n b -9gtd1 -6 -9ffe1 1v 5 d h 8 -7v444 -ee -7tqqj 3i -7v44b 12 h 8 -9kx3o 1a -9jjq3 47 -9mbob 10 9 d -7ts4i -3x -9jl42 6w \
d h -7r0dl -35 -7sey1 5a -9i7xl 1c 3 i 5 -6849n -je 9 -66s9u 6i -65f3d 3d 5 -6axej -b -686uh 7v i 5 d -7xx97 -5t -9nq8r 6h 9 -9me8y 1c -9l12h 2w 5 -9qjdn \
-w -ujt -38f 2 j 4 5 k 7 8 l @4h,1 2rl @2,1 34 f -9gql3 s @4g,1 20 @4g,2 -17 -9i55n 4d 7 8 -b7wyc -2l -b6jkr 4e 8 -b9bis p -b7y57 3x 9 k 7 a @44,1 -7j \
@41,1 1y -9grz6 37 7 -b56ea 1l -b6kyq 3v k 7 b -9e085 -6p @3g,1 1q -9fesp 2s -b57s9 1f 5 k h @19,2 -7x @19,1 46 -9kx3v m -baq3f 1f 9 k -9i6jm 1b -ujm \
-38x -b80x5 3bd 4 5 m 7 8 -cz4ic -6e -cwckb 3m -cz4ij g -eqc2j 1b 9 -enlia 11 -vxl -3bd -rzd 0 j i 5 -bdj8b 3a5 -ujt -3a5 @9,2 @2,2 1 2 n 3 4 o 6 7 \
-48mnk 2hh @2,1 41 7 p c -47830 1a -5x12k 2w c -45u40 -1n -5x1o0 30 p -5zu7g 7 -5yg8g 1e 6 7 q -479gz -8x -47a2f 13 -48o1j 35 7 q c -45uwj 1e -5x2gj 33 c \
-45vhz -1u -5vohj 37 q c @k,1 a @b,1 3h @b,2 -22 -5x31z 3m o 6 -4bfsg -96 h -5zu7k 6a -618s0 5i 6 -4a2lz -94 h q -5yh0z 6v -5yhmf 1j -5zvlj 3v 4 o d 7 p \
e @1y,1 -c2 -7o8mk 3d e @1y,1 -1v -7munk 3i p -7pn70 3 @8,2 1p -7o980 3m 7 p g -7mu24 -3e -9e1m4 3o g @i,1 -20 -9cnn4 3l p -9fg6k -2 -9e27k 1f d 7 q e \
-5vnw3 -am -7mvg3 3o e @2a,1 -26 -7lhh3 3r q e @2a,1 6 @b,1 3k @b,2 -24 -7mw1j 3f 7 q g -7lgvn -2z -9cofn 3b g @l,1 -1q -9bagn 33 q -9e303 2 -9cp13 16 o \
d h -7pn74 -5o -7r1rk 4p -9gur4 17 d h -7oa0n -31 -7pol3 46 -9fhkn 10 3 4 r 6 7 s t -2eoqj -ph -45waj 2w t -2epj3 -1u -44iin 2y s -47auz g -47bnj 16 7 s \
c -44hq3 c u -5uapn 3c -5vpa3 2o c @i,1 -4r u -5ubi7 3g @2,1 2s s c @w,1 -2e @e,1 3q c -45x33 -2b -5vq2n 3o 6 7 v t -2eqbq -e1 -44jba 32 t -2dd5a -22 \
-44kpa 35 @b,3 j -45xvq 3e t -2erpq -29 @b,1 3i 7 v c u -434qu -2z @2,1 2m u w @4,1 z -5sxqe 1x -5ucau w c u x -4364q -57 -436xa m -4364u 24 u x -5sz4a \
11 -5szwu n -5sz4e 21 v c @1h,1 -27 -5vqva 3p c @16,1 -2e -5udou 3o r 6 h -48pfj -9f @2,1 5l h s -5yiez 1k -5x4n3 1k -5yif3 3f 6 h v -47cg6 -9h -47du6 1c \
-48r0u 4d h v -5x5fq 1j c -45z9q 11 -5vs9a 2y -5yk0e f 4 r d 7 s e @3p,2 -ap @2,1 2p -7li9n z e u -5swxr -28 @3p,1 2n u -7k4hr 14 @2,1 29 s e @3s,1 -1y \
@h,1 30 e @3s,1 -1t -7lj27 2y 7 s g -7k3p7 -2j -9bb97 30 g @l,1 -1s -99xhb 2r -9cptr 4 d 7 v e u @3d,1 -8e @2,1 2s u -7iqpy w -7k5ae 28 e @3a,3 -4m \
-5rlce r @3a,1 1v u -7is3y t @2,1 26 v e @40,1 -1v -7ljuu 2w e @3d,1 -1q -7k6oe 2m 7 v g @u,1 -25 -99y9y 2n g @l,1 -1n -99zny 2b -9bcum 5 r d h -7oben \
-31 -103j -38n -103j 0 d h -7myfi 3an -11ou -3an -11ou 0 n 3 i o 6 -4cucw 30a -62ncg 6f 6 -4cvqv -37 -62oqf 5q -66v1z p i -9jnw7 1j -xbr -3bg 3 i r 6 \
-4bikf 363 -61bjz 52 6 -4a5la -2u -11ou -38b -103y 0 @2,2 2 n j 4 o k 7 p -9cn1o 36k @ap,1 1g -9e1m8 2j -b3uls 12 k 7 -9b9vb -2d -ypj -398 -ypj 0 -xbr \
@2,3 j 4 r k -9bb9b 3b9 -103j -3b9 @24,2 @16,4 -xce 0"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block107
