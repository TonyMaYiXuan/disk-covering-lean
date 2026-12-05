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

/-! Deterministic central-range partition subtree with 3258 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block092
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (3 / 8), (803571428571 / 1000000000000)], ![(87 / 128), (1 / 2), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9996, String.intercalate " " [
  "22 1 7 g 2 algl7byh cre66i9s 0 367 4xs 1 d w 2 57njpymh 6dp3394w 0 65r 9vk 1 p 1s 2 5646a3y3 @9,2 2i1 3y8 2 23od9ix5 2jvmu3nk 1 r 1s 0 c4v jr4 1 1h 3k \
1 1j 3k 0 p6x 13i8 2 2lfxi0n5 36ujjmkg 2 ajx7rha3 @19,2 6j1 9vk 0 cvf @l,2 1f 3k 0 d8p jr4 0 56p 7wg 0 pk7 13i8 0 qar @3,2 qo1 @u,2 r w 2 2o4u0rbt @x,2 \
auotug0r @x,1 2 5d1crfzt @1r,1 1 f w 1 t 1s 1 1l 3k 1 1n 3k 1 3b 74 0 otn 13i8 1 39 74 1 v 1s 1 1r 3k 1 1p 3k 1 3d 74 1 3f 74 1 3h 74 1 3j 74 2 1ac4e1nh \
1lf9rta8 2 agugvrxb @1f,2 2msdrdzh @1l,2 5acg8pb5 @1i,2 37 74 1 35 74 0 1fob 270g 2 abgnuajz @2u,2 1g1l @6,2 22llutuh @3l,1 2 aejepzwr @9,2 1gev 270g 0 \
ak1 fsw 0 1h5f @6,2 1hip @i,2 58t2sumr @49,2 1fb1 @9,2 a6r @f,2 ogd @33,2 aw87aap5 @1i,2 5bhzblbf @f,1 2 24r4o7zt @10,1 0 1ekh @o,2 apb0synf @c,2 \
aque8tbt @3,2 25tw2x2h @1c,2 2phaa4o5 @20,2 5fq9a6oh @l,2 63 74 0 1e77 270g 1 73 e8 0 1 2 3 4 5 6 -3t6eo 19d 7 -3ukz0 26 -3t700 m 6 7 8 -3rru4 o -5ize4 \
1s 8 -3rsfk -16 -5hlf4 1s 7 8 -3t6ek -6 @b,1 1t @b,3 -5izzk 1t 5 6 -3rt87 -70 9 -3t7sj 28 -3rttj k 6 9 8 -3qenn r -5hm7n 1t 8 -3qf93 -18 -5g88n 1t 9 8 \
-3rt83 -5 -5j0s3 1u @b,3 -5hmt3 1u 4 5 a @1r,2 -4x -3ulkg m 7 b -24rzg 1o @8,1 1s b -23e0g -16 @b,1 1t a @1r,3 -16 c @1s,2 -5kdyk 16 8 @2f,1 -2c c @1v,1 \
1u @2,1 17 7 8 @r,1 -1c d @f,1 1u e @n,1 17 @5,1 y 8 d @l,1 -3b @2,1 17 d -5kek0 n f -5kejy 18 -5key8 c 5 a 9 b -2208j -8q @2o,1 1s b -220tz -18 -3t8dz \
1t 9 b -23esz -2 -3umcz 1t b -23fef @b,2 1u a 9 8 @l,1 -14 c @2s,2 @2,1 17 8 @3f,1 -2g c @2v,1 1w -5j1dj 17 9 8 d @i,1 -1b @2,1 17 d @i,1 o e @6,1 18 \
@5,1 z 8 d @o,1 -3g @13,1 18 d @o,1 p g -5j1dh 18 -5j1rr b 3 4 h 6 7 i -5hkto -8m -78sdo 1u i @5a,1 -17 -78sz4 1v 7 i j @c,1 -9 @3l,1 16 j @f,1 p @2,1 16 \
i j @i,1 -2d @2,1 16 j @l,1 q @2,1 16 6 7 k @g,1 -2a -77dt8 1x k -77eeo -18 @2,1 1x 7 k @u,2 -a @u,2 j -8zzxo r @2,1 17 k j @g,1 -2f @u,1 17 @5,2 s @2,1 \
17 h 6 9 i @6d,1 -8n -77f77 1w i @6d,1 -1a -77fsn 1w @b,3 -7 j @c,1 1x -78trn 16 i @3l,1 -2g @e,1 1x 6 9 k @c,1 -12 @2,1 1y k @a,1 -1b @2,1 1z 9 k @l,1 \
-9 @b,1 1z @b,4 20 4 h a 7 i @6m,2 -5i @33,2 c -7a6y4 q l @6,1 17 @5,1 z i @6s,2 -3e @6s,2 c @36,2 f -7a7ji 18 -78tdc c 7 i d m @6u,1 -1r @6w,2 @5,2 9 \
@2,1 z d @x,2 -9 @x,2 l @b,2 -7blik z i d f -5izzi -3f -5j0ds c @7a,2 w @7a,1 d d @16,2 d -7a7xs d f l @h,1 v @8,1 10 l @k,1 -n @b,1 11 a 7 k c @4d,1 -3u \
n @17,1 18 @19,2 c @4g,1 -8 o @b,1 18 @5,1 11 k @29,2 -3i f -78sz2 @29,2 d c -900j4 f @2,1 19 7 k d @u,2 -1j @2,1 10 @5,2 9 @5,2 d o @4,1 -9 -91ei4 11 \
@5,2 9 @5,2 k @23,3 -3k @10,2 f n @6,1 x @23,2 n @21,1 -n @b,1 11 d f -900j2 -n -900xc e f o @h,2 @8,1 11 @8,1 -n h a 9 i c @5y,1 -9e @8w,1 18 c @5d,1 q \
@2,1 18 i @9m,2 -2j @2,1 18 c @5h,1 r -78ud3 18 9 i d m @m,1 -1e @9k,2 @5,2 9 @2,1 10 d l @z,1 -a @u,1 10 l @b,2 -7a8c3 11 i d @9t,2 -3k -5hn7b b @5,2 x \
@9y,1 c d g -78ud1 f -78urb c @5,2 y @5,2 a 9 k @1u,2 -2s @1u,2 c @7a,1 t -901bn 19 k @1u,2 -2l @2,1 19 @5,2 s @2,1 1a 9 k d n @m,1 -1i @1o,2 @5,2 9 @2,1 \
12 d @r,1 -9 o @6,1 1a @5,1 13 k d @2o,1 -3q @1i,2 1b @1i,2 d @x,1 g g -901x1 1c -902bb d 2 3 p 5 6 q -3qg1n -ln -3qgu7 i q -3rum3 1r b -1z9a7 i @8,1 1u \
6 q 8 -3p1h7 -10 -5g917 1u 8 -3p29r -1b -5g9tr 1v q 8 @q,1 -4 -5hnln 1v 8 @l,1 @b,2 1w 5 6 r -3qhmu -7b -3p4ge g r b -1za2u 1t @8,1 1u b -1zbgu -1c @b,1 \
1u 6 r 8 -3p32e -y -5ew1y 1v 8 -3npvy -1d -5exfy 1w @b,3 -3 -5game 1x 8 @l,1 -1e -5gc0e 1x p 5 a q b -20n23 -4v @26,1 1u b -20nun -1a -3rven 1u q b \
-221mj -1 -3t96j 1u b -222f3 @b,2 1v a q 8 @l,1 -14 c @27,1 1x @2,1 17 @29,2 -2j c @2a,1 1x -5hoe7 18 q 8 d @i,1 -1b @2,1 18 d @i,1 p e @6,1 19 @5,1 z 8 \
d @o,1 -3k @13,1 19 d @o,1 p s -5hoe5 19 -5hosf b 5 a r b -20ona -94 @30,1 1v @30,2 -1d -3qj0u 1v @b,3 1 -3rw7a 1w b -20q1a -1e -3rxla 1x a r 8 @l,1 -12 \
c @31,2 @2,1 18 8 @o,1 -2m c @34,1 1y @2,1 18 r 8 d @i,1 -19 @2,1 18 d -5hp6u q e @6,1 1a @5,1 10 8 d @o,1 -3p @2,1 19 d @o,1 r -5hqku 19 3 p h 6 q i \
@5p,1 -8a -5eugr 1x i -5ev9b -1c @2,1 1x @b,3 -5 -77gl7 1y i @3f,1 -1d -77hdr 1y 6 q k @a,1 -10 @2,1 1z k @l,1 -1e @2,1 21 @b,3 -8 @2,1 21 k @l,1 -1e \
@2,1 21 h 6 r i @5v,1 -7t @2,1 1y @5u,1 -1f r i @2p,1 1u @8,1 1z i @9,2 @2,1 20 6 r -77i6e -z @6,1 k r k @6k,2 @2,1 23 k @9,1 -1i @2,1 24 p h a q i c \
@24,1 -5g @4z,1 18 c @1k,1 r @2,1 19 i @5p,2 -2m @2,1 18 c @1q,1 s @2,1 19 q i @5p,2 -1e m @3,1 @5p,2 10 d -78v5n -9 l @6,1 1a @5,1 @c6,3 @5s,1 -3p @5s,2 \
1a @5s,2 d @u,1 h s -78vy5 1a -77hrz c a q k @1i,2 -2r @1i,2 @2,1 t @36,2 -1f @2,1 23 q k d @a,1 -7 n @14,1 1b @5,1 12 @8,2 -9 @2,1 1c k @13,2 -2s @2,1 \
1c @5,2 t @2,1 1d h a r i @6g,2 -9i @2,1 19 c @3b,1 @3l,2 1a i @5s,1 -2q -77jke 22 r i d @f,1 -4 m @3,1 1a @2,1 12 d @i,1 -a @2,1 1b i @6d,2 -2s @2,1 1b \
d @o,1 s @2,1 1b a r k @g,1 -2e @2,1 24 k @a,1 -1i @2,1 25 r k @u,2 -6 @2,1 1c @5,2 u @2,1 1d k @u,2 -2w @2,1 1c @2,1 u 1 2 t 4 5 u @t7,3 -fv -3vzjg 1t b \
-24skw -16 -3w04w 1u 7 b -266jw -3 -3xe3w 1u b -2675c @b,2 1v u 7 8 v @t2,1 -1a @o,1 17 v e @6,1 o -5lsj0 y @5,2 a @5,1 z 8 v @u5,1 -3e @2,1 18 v @lv,2 o \
@lv,2 f -5lt4e w e -3t7e8 d @8,1 z 7 8 w @10,1 -2p @2,1 19 w @x,2 n @x,2 e @9,1 b x @6,2 @2,1 n 8 w @13,1 -43 f -3w04u 1a -3w0j4 c w f e -3ulke b @16,1 \
10 e -3ulyo -n -5ltio 10 @b,3 -2 @b,1 z @b,2 -m @b,1 z 5 u 9 b -24tdf -a2 @uj,1 1u @uj,2 -19 -3umyf 1v @b,3 -1 -3w0xf 1v b -24tyv -18 w @c,1 1w @2,1 19 u \
9 8 v @u8,1 -2i @r,1 19 v @ue,2 o -5kfcj z @5,2 a @5,2 8 v @uh,1 -3i @2,1 19 v g -5kfxx p @kj,2 g e -3t8dx y @8,1 z e -3t8s7 -o @b,1 10 9 8 w y @14,1 -2o \
@2,1 z @5,2 b @5,2 w e @4,1 -b z @17,1 10 @2,1 n @8,2 -c x @8,2 -5ltwz n 8 w g -3umyd -48 @13,1 c @5,2 y -3uncn c w @1i,3 d @1i,1 10 @1i,3 -5kgc7 10 @b,3 \
-1 @b,6 11 4 5 10 7 b -27l4c -7x -3ysoc 1v @6o,3 -3xepc 1v 7 b -28zos -1 @b,1 1w b -27lps -17 11 @c,1 1x -3yt9s 1c 10 7 8 12 @7d,1 -2q y @3,1 1a @2,1 z \
12 @5y,2 -c 13 -5n73g 10 @2,1 n @8,3 14 @8,3 o 8 12 @64,2 -46 @64,1 d f -3xepa y @5,2 12 f e @c,1 a @69,4 @5y,2 @69,3 @b,1 -2 -5n7ou 10 e @l,1 -m -5n834 \
@1q,3 11 @1o,2 -2t @2,1 10 y @2a,1 c @5,2 11 e 15 @5,1 -d @2,1 p 15 @1m,1 c -5olnw o e 16 @9,1 -c @b,2 16 17 -5olnu c -5n7ak e @5,2 b -5olv0 f 8 11 @20,2 \
-4q y -3xf3k @1i,2 10 @8,2 -1 @8,3 @2,1 10 11 @20,3 -q @20,4 -n 15 @21,1 11 @2,1 p f e @o,1 -q 16 @f,1 11 @2,1 p @r,2 -1c 16 @h,3 q 5 10 9 b -267xv -ba \
12 @8j,1 1x @2,1 1a b -268jb -2j 12 -3w1iv 1x @2,1 1b 9 b -27mib -1b 11 -3xfhv 1y @2,1 1c @h,2 -2m 11 @f,1 1z -3xg3b 1c @7x,3 12 y @w,1 -2q @7g,1 10 @5,2 \
c @2,1 10 12 e 13 @7q,2 @2,1 o 13 @7q,1 c @2,1 p e 14 @9,1 -d @b,2 14 18 -5ltwx d -5lu43 d @5,2 c @5,2 8 12 g y @85,1 -4q @2,1 10 @88,2 -n @2,1 10 g y \
-3w1it -1 @b,1 11 @b,2 -o @b,2 12 g e @a,1 -o -5luid 11 e @a,1 -p 13 @8b,1 12 @2,1 o @e,3 -q 14 @f,1 12 @2,1 p @h,2 -1e 14 @h,2 -5luwn p 9 @6b,3 @2j,1 \
-3i @2l,2 y @3a,1 d 16 @6,1 11 @2,1 p @6e,3 @5,1 -12 18 -3w0xd p -3w14j e 15 @2g,2 -2 @2g,1 e 18 -5n8hd b @5,2 e 16 @i,2 -q @i,2 @5,2 b @5,2 @b,2 @i,1 -1 \
-5n8oj @n,4 @5,2 8 11 @2x,3 -4u @2,1 11 y -3w1x3 -o @2,1 @b,4 -1 @2,1 12 @b,2 -p @2,1 12 11 g e 15 @2v,2 @2,1 p 15 @2v,1 d @2x,3 15 @2y,2 @2,1 p 15 @2y,1 \
d @2,1 q g e 16 @y,1 -r @2,1 q 16 @n,2 19 -5n92s q -5luph 6 e 16 @o,1 -1l @19,1 q 16 1a -5luwm c -5lv3r 7 @5,2 j @5,2 t 4 h u 7 i v @14z,2 -bt @154,3 \
@hr,1 b 1b @155,2 @2,1 n v l 1c @5,1 -x @2,1 m 1c -7blik d @2,1 n l @i,2 -d @i,2 1b @b,3 o i v f m @jk,1 -45 @2,1 z m @jf,1 -m @jh,2 @b,3 -3 @2,1 10 @b,2 \
-n @2,1 10 v f l @a,1 -n @15q,7 @b,3 -4 -7bm3y 11 l @n,2 -7bmi8 10 7 i w m @k1,2 -2v @k3,2 @5,2 d @5,2 m @ke,2 -c @6,2 @5,2 c 17 -5lsiy o -5lsq4 e w l \
@2v,2 -1c @a,2 n -5ke5o e z 17 -7blii -1 -7blpo f @5,2 9 @5,1 e l x @i,2 -r @s,2 @5,2 a @5,2 x 17 -7d02y @n,2 e @5,2 a -7d0a4 f i w f m @fb,1 -4o @30,4 \
@3b,2 10 @b,3 -3 @2,1 11 m @fm,1 -n x @c,2 @2,1 o w @33,3 -1c z @34,2 @2,1 o @36,2 -1b z @37,1 11 @2,1 o f l x @i,1 -s @2,1 p x @i,1 d @k,3 @10,2 -1b \
@10,2 x @l,1 d @2,1 p u 7 k v n 1c -7a6y4 -4s @5s,2 @5,2 d @2,1 o @5s,3 -e @b,2 @5,2 e @5x,2 v o @i,2 -y @i,2 1c -91ei4 e @2,1 o o 1b @9,1 @n,4 @9,1 f \
@b,2 k v @19k,3 -4b @2,1 11 @19k,2 -o @2,1 12 f n @25,1 -4 @b,4 @68,3 v @19q,3 -o -91f3i 13 o @n,2 -900xc 12 @b,3 -5 @b,5 -91fhs 13 7 k w n @5m,3 -33 \
@5m,6 f @5x,a f n x @7,2 -t @c,3 @5m,1 @c,3 @b,3 @n,5 a @5,2 w o @10,3 -1e -7a758 @1b,8 -92t2i -1 -91ep8 g @5,2 9 @5,1 f o @10,3 -u @i,1 g @n,4 g x @i,2 \
-2 -92t9o @n,4 @5,2 k w f n @6g,2 -4v @5w,2 z @37,1 e @5,1 p n @5t,1 -1c @45,4 @6d,2 @a3,2 o @5,2 @h,4 @6d,2 -1d @6d,2 @5,2 e @5,2 w f o @g,1 -1e @46,7 f \
@u,3 -5 @u,2 x @f,1 f -92tny p o x @i,1 -1d @2,1 p x @l,1 e @2,1 q h u 9 i v m @ru,1 -bo @1e5,2 @5,2 a 1b @6,2 @5,1 o v @1e8,2 -y @1e8,2 l @c,2 a @2,1 n \
1b @9,1 e @2,1 o i v g m -5j1dh -4b @2,1 10 m @to,1 @tq,2 11 @b,3 -3 @2,1 11 @b,5 v g l @a,1 -n -78ud1 11 l -5hn7b -o -78urb 11 @b,3 -3 -7a8xh 12 l @l,1 \
-p -7a9br 12 9 @dn,4 @1z,1 -2v @ub,2 @5,2 d @26,2 m @ue,2 -d @6,2 @5,2 d 18 -5kfch o -5kfjn @dn,4 @a,1 -1d @a,3 -5j0z7 e z @2g,1 0 18 -7a8c1 o -7a8j7 e l \
x @f,2 -s @p,2 @5,2 b @5,2 x 18 -7bmwh -1 @i,2 @5,2 b -7bn3n e i w g m @v3,1 -4t @2,1 11 m @mb,1 @38,5 @9,1 -2 x @3,1 12 @2,1 o @e,2 -1d @1i7,2 @n9,3 w \
@33,3 -1c @33,7 g l x @c,1 -2 @r,2 x @f,1 e @2,1 p l @u,2 -1e @2,1 p x @l,1 e @2,1 p u 9 k v n @2s,1 -4t @2,1 12 @5g,3 a @5g,2 @5l,5 v @1ie,2 -y @1ie,2 o \
1b @1is,2 @c,1 p -91fw3 e k v g n @5a,1 -3s @2,1 12 n @5a,1 -p @2,1 12 g n @1q,1 -3 @b,6 13 v @1iz,2 -n @1iz,2 g o @f,1 z @8,1 14 o @f,1 -q @b,1 14 9 \
@cw,4 @1e,1 -32 @4v,5 @53,3 @1o,2 n x @c,2 -e @4p,5 @5,2 @b,3 0 @b,3 @5,1 @b,2 @cn,4 @s,1 -1f @u,2 z @2j,1 f @2,1 p o x @9,1 -e @l,2 p @l,2 x @c,1 0 18 \
-91fw1 q -91g37 f k w @2r,3 -51 @2,1 13 n @4b,1 -q @2,1 14 g n @4v,2 -4 @4v,2 @5,2 f @5,2 n @4v,2 -1f @4v,2 @2,1 f w g o @d,1 -p @36,1 15 @36,2 -r @36,1 \
15 @b,3 -4 -91ghh 15 o @17,2 @b,2 4 h @n0,3 12 m 13 @mk,1 -8y @115,2 13 @lq,2 d @lv,6 f m 14 17 -5n73e -r @zf,3 @5,1 a @5,2 @b,3 -2 @i,2 @b,4 f 12 l \
@10,3 -1f @10,7 @b,2 @h4,1 -2 @mq,2 @mv,5 l 14 @i,2 -s @10,3 1d @11,1 9 @8,1 j 1e -5lsq3 -4 -5lsx8 8 @h,2 1f @a,1 -a @r,1 j 1e -7d0a3 -3 -7d0h8 7 @b,3 2 \
@b,7 i 12 @np,3 -4z 13 @nq,2 @2,1 o @ns,2 -1b 13 @3,1 11 @2,1 o @30,3 @d,1 -r @113,2 @5,2 d @k,3 14 @g,1 -1c @2,1 p @5,2 d @5,2 12 f l @13,2 -1f @2,1 p \
13 @ny,2 1g -7d0od p -7d0vi 7 l 13 @nz,1 -1k @m,2 13 @o1,2 1h -7bmi7 p -7bmpc 8 @36,3 @r,1 -10 1g -5lt4d p -5ltbi 8 14 @u,2 6 @u,2 @5,2 i @5,1 8 l @1l,2 \
-1l 1h -5ltin p -5ltps 8 14 1h -7d12n 6 @10,1 7 @5,2 i -7d19s 8 7 i 11 m 15 @58,2 -3y @58,2 @5d,5 @b,3 -3 @b,6 g m 16 @7,2 -s @c,3 -5olnu @n,3 @b,3 -2 \
@n,5 1e -5n7aj f -5n7ho 8 11 l 15 @5m,3 -1p @2,1 j @e,2 @5m,3 @b,3 2 @2,1 k @b,3 @p,2 @n,2 1f @a,1 -b @5m,1 k @5m,2 -4 @5m,1 8 @b,3 2 -7eene j 1e -7eeuj \
@5x,2 8 l 16 @10,3 -11 @1b,5 @10,2 @1b,b @n,2 @10,2 -a @10,3 1f @d,1 -3 @13,1 j 1f @g,1 -c @16,1 k @h,3 -h @h,7 k @h,3 -7ef1o k i 11 f m 15 @71,1 -5p \
@73,2 @5,2 c @2,1 q m 15 @5d,1 -1d @18q,2 @5,2 d @5i,5 f m @18w,2 -z @q,2 16 1g -5n7ot d -5n7vy 8 @5,2 i @5,1 7 m @195,2 -1l @195,2 16 1h -5n833 d -5n8a8 \
7 @5,2 j @5,2 @zn,3 15 @7a,2 -1o @7a,1 7 @5,2 i @7f,2 @b,2 @7f,5 1f @c,2 @8,1 k 1f @f,1 -c @b,1 k l 15 @21,2 -25 @21,1 7 @5,2 i @26,2 @b,2 @7o,2 @7j,1 7 \
1h 1f @c,1 j @8,1 k 1f @f,1 -d @b,1 k f l @2i,3 -1k @2i,5 1d @6,2 @2,1 k @e,2 @1l,2 -f @1l,7 @b,2 @l,1 -1 @1w,8 16 1h 1d @1g,1 -27 @2,1 k 1d @1g,1 -c \
@2,1 k @b,2 @3a,1 -2 @b,7 @n,2 @23,2 -e @23,4 -c @23,2 @b,3 -2 @b,1 l @2e,4 l 10 7 k 12 @g9,3 @85,1 -5z @vw,3 1i @ez,2 @dz,4 @8d,3 @h,3 -a @vd,3 1j @wp,2 \
@8u,3 -7blpn -4 -7blws 8 n 14 @u,3 -11 @u,7 @b,3 @f4,8 @n,2 @10,2 @fr,2 @9u,7 @b,2 @n,2 @b,6 12 o 13 @x2,2 -1p @1u,3 1k @x8,2 @2,1 k @8,1 -3 @e,2 @xa,8 h \
o 14 @l,2 @12,1 -v @2f,7 @b,3 @1f,6 @b,2 @n,2 1l @16,1 -a @x,1 k 1e -92t9n -3 -92tgs 8 @b,2 @l,1 1 -947my l @b,2 -4 @b,2 k @y4,3 @gj,2 -59 1g -7bm3x p \
-7bmb2 8 @8,2 6 @2,1 q n @gj,2 -1e @y2,2 @5,2 @y7,2 q f n @gd,3 -t @o,1 @gd,6 @b,2 @z,1 6 @z,2 @b,3 @5,2 n 14 @hg,2 -1m @gg,4 j @5,2 @b,3 7 @b,3 @5,1 \
@b,2 8 12 f o @1u,2 -1p @z7,2 13 @z5,1 @z7,2 q o @1u,2 -1f @1u,2 13 @z5,1 f -92u28 q f o @1o,3 -v @1o,3 @5,1 @1o,3 14 @r,1 7 1g -92tnx r -92tv2 8 o 14 \
@u,1 -1o @1i,2 r @1i,2 14 @x,1 6 @2,1 r 7 k 11 n 15 @6v,3 -40 @6j,8 1i @eu,1 @6j,8 @n,2 @76,l n 16 @10,3 -12 @2,1 k 1e 1i @e,2 @2,1 k 1i @h,1 @gd,2 l \
@h,3 -j @h,4 @hv,2 @gd,2 @h,4 k @z,2 @1c,2 @7e,4 1j @96,2 @z,2 1j @i,4 @h,2 @x,1 -i @z,3 @h,2 @1g,2 l @h,4 l 11 o 15 @84,3 -2d @2d,6 9 @b,3 1 @2,1 l \
@3b,7 @84,2 -a @84,1 k 1e -947u3 @84,2 9 @8f,7 @b,2 -94818 9 o 16 @10,3 -14 @1b,3 1k @2c,3 l 1k @14,1 -d @3b,3 @h,2 -j @h,c @nc,3 @1c,2 -x @1c,4 -3 @1c,1 \
@a2,6 m 1e 1l @2b,2 @e,1 l 1l @35,2 @h,1 l k 11 f n @ig,3 -61 @9d,2 @9i,5 @ir,5 @b,5 9 n @ia,3 -1n @ia,3 @9i,2 @py,2 @b,2 @7v,1 @q9,2 8 @b,5 f n 16 1g 1i \
@w,1 -13 @2,1 l 1i @z,1 -d @2,1 l @b,3 -2 @b,7 @n,2 1j @a,1 @io,2 l 1j @n,5 @b,2 @n,3 @b,5 n 16 1h 1i @1k,1 -29 @hq,2 1i @1n,1 @hq,3 @b,3 @i1,3 @b,5 @n,2 \
1j @a,1 @io,3 1j @a,1 @io,2 l @b,3 @n,3 @b,2 @n,3 11 f o @3o,3 -2d @d6,4 j @3z,4 @bg,1 6 @bg,1 9 @5,2 i @5,2 o @3o,3 -1p @3o,3 @d6,4 @b,2 -92u27 7 -92u9c \
8 @5,2 j @5,1 9 f o 16 @16,2 -14 @4z,3 1k @1c,2 @36,2 1k @36,3 m @h,2 -9488d -f -948fi 8 @5,2 k @5,2 o 16 @50,2 -1q @2d,1 9 1h 1k @56,2 @2o,2 1k @2o,3 m \
@h,2 @1i,1 -f @1n,3 -948mn k @5,2 h 10 9 @122,4 @1uu,2 -cn @1a8,3 @5,1 @1uu,2 d @b,2 -5kfch 0 @b,1 @1xq,3 @1aj,3 m @1y2,3 -r @1vh,3 @n,3 e @b,3 -1 @b,7 \
@128,3 @10,2 -1e @1bj,4 a @5,1 f @b,2 @1bj,2 @1be,2 @1bj,5 l 14 18 1d @1c7,2 @2,1 k 1m -5kfjm -5 -5kfqr 7 @b,2 @17,1 4 @2,1 j @b,5 @n,2 1f @l,1 -8 @x,1 k \
1m -7bn3m -5 -7bnar 7 @b,3 4 @b,7 i 12 g m 13 -5kfxx -55 @2a1,2 @5,2 @28g,2 p m @1zt,2 -1e @2,1 p @5,2 d @5,2 g m 14 @g,1 -q @1wz,2 @5,2 d 19 -5kfxw p \
-5kg51 7 m @202,2 -1l @l,2 @5,2 e 1a -5kgc6 p -5kgjb 7 12 g l @1c,2 -1m @1h,3 -7bnhx e @2,1 q l @1c,2 -1f @1h,3 @1d7,2 -7bnw7 q g l 14 @1a,2 -s @1a,2 \
@5,2 j @5,2 @b,2 -7bnhw 6 -7bnp1 8 @5,2 i @5,2 l 14 @1j,2 -1n @1j,2 @5,2 j @5,2 @b,2 -7bnw6 7 -7bo3b 7 @5,2 j @5,2 9 @12q,4 @5q,2 -3y @5v,6 f @b,2 1n \
@21z,2 @2,1 k 1m -5lu42 -5 -5lub7 7 @b,3 @56,2 @b,6 m @21z,3 -z @a,2 e @l,3 1o @9,1 5 @2,1 j 1m -5n8oi @l,2 8 @k,2 @x,2 -9 @18,9 @l,1 @18,8 @13k,3 @6s,3 \
-1p @p,8 @73,4 @b,4 1d @c,2 @2,1 k @q,2 1f @d,1 -s -7d1gx @76,8 @q,2 @b,3 1f @r,2 @e,1 k 1f @7x,1 -c @h,1 @xo,3 @19,3 -1l @19,3 1d @j,2 @2,1 k @1c,2 -c \
@1c,2 @h,3 -g @h,a -d @2,1 @z,3 @1i,2 -u @1i,1 l @1i,4 -7d1o2 k 1f @i,2 -7d1v7 l @h,3 -h @h,d i 11 g m @25n,2 -5w 19 -5luic @250,2 7 15 @6,2 6 @6,2 @5,2 \
j @5,2 m @25w,2 -1m @253,2 q -5lv3r 6 15 @77,2 7 @7c,3 @25e,2 @5,2 g m 16 @s,2 -y @x,7 @b,3 @18,4 1n @c,2 @2,1 l 1n @9,1 -d @2,1 k m @26k,3 -27 @1c,2 \
@5,2 k @26k,2 @b,3 6 1n @7,2 @1f,1 l 1a 1n @9,1 -1 @h,2 @b,2 -d @2,1 k 11 g l 15 @9y,2 -29 @9y,1 8 19 1d @1g,2 @8,1 k 1d @9,1 -d @2,1 k @h,2 @a4,1 -d \
@a4,1 7 19 1f @al,2 @8,1 l 1f @f,1 -e @b,1 l l @33,3 -28 @33,3 1d @ag,2 @2,1 k 1d @9,1 -d @1u,2 @h,2 @ag,1 -e @al,3 1f @f,2 @8,1 k 1f @h,2 @b,1 l g l 16 \
@1u,3 -1l @2,1 k 1d @3a,3 l @b,3 -1 @b,7 @n,2 1f @a,1 -e @20,1 k @20,2 @2b,2 l @b,3 -1 -7d22c l 1f @l,1 @2b,4 16 @26,3 -29 @26,6 k @b,2 @3y,1 0 @40,2 1d \
@40,2 @2h,2 @n,2 @2c,2 -e @2c,1 l @2c,2 @2n,2 l @b,3 -1 @b,4 @2n,3 10 9 @15w,4 @ih,2 -61 @im,6 @ix,4 @1pg,4 @b,4 n 14 18 1i @8,1 -t @hz,2 @a,1 -5 @8,3 b \
@i7,7 @k,2 @9,1 -8 @r,2 18 1j @h,3 l @h,5 @15b,3 @1q5,2 -1o @1q5,2 @1r6,4 @1q,3 -91fw1 0 @1q8,2 @5,2 b @5,1 g @2k0,3 @i,1 -v @16,3 @22,3 g @b,2 -92ugh -1 \
@i,2 @5,2 @n,3 k 12 g n 13 -7a8xh -57 @id,2 @5,2 @1vp,2 q n @id,2 -1g @2,1 q @5,2 f @5,2 g n 14 @l,1 -t @80,2 q @80,2 14 @o,1 7 @a,1 r n 14 @j,1 -1h \
@7f,2 r @7f,2 @8,2 7 @2,1 r 12 g o @1c,2 -1h @1c,2 13 -91ghh f @2,1 r o @1c,2 -1h @1c,2 -91gvr g @2r,3 @1sq,3 r 14 @k,5 @13,2 -1i @13,2 14 @l,2 @2,1 r 9 \
@13k,4 @4y,3 -41 @4y,6 8 @b,2 @e9,1 3 @4s,6 8 @n,2 @54,2 -9 @n,8 @b,2 @o3,7 8 n 16 @10,3 -12 @fb,3 1i @f9,1 @ha,2 l 1i @h,1 -d @ha,2 @h,3 @fs,4 @h,3 @2,1 \
l 1i @fq,1 @h,2 @gr,3 1j @g,1 -u @1z,7 @b,3 3 @t,3 1j @c,2 @2,1 m 1j @f,1 -e @2,1 m @13e,3 18 1k @t,1 -2e @v,8 @b,2 @35,2 m @35,7 @6s,1 -a -92unn h 18 1l \
@79,2 @8,1 m @8,1 -5 o 16 @r,3 -w @12,9 @1v,1 @3k,2 @b,6 @n,2 @x,2 -9 @x,2 1m -92unm -5 -92uur 8 @b,3 3 @b,7 @g3,3 n @fm,3 -5n @pv,4 j @5,2 @b,3 7 @fx,3 \
@du,2 @b,2 n @fa,3 -1q @7v,1 8 @pv,4 8 @b,3 7 -7a9iv @b,6 g n 16 19 1i @w,1 -12 @gs,2 1i @z,1 @es,4 @b,2 -1 @b,4 @es,2 @js,3 @9,1 -f @1y,3 1j @1o,2 @2,1 \
m 1j @h,4 n 16 1a 1i @1e,1 -2c @eb,2 1i @1h,1 @em,4 @b,2 @em,2 m @b,5 @n,2 @hq,3 8 1a 1j @ho,2 @h,2 @g,2 11 g o 15 @ay,1 -1s @1o,2 s @3b,2 15 @9v,1 8 \
-92v1x s o 15 @9v,1",
  "-1j @b8,3 @32,2 15 @9y,1 8 @2,1 s g o @2f,3 -w @4d,4 l @5,2 @b,2 -92v1w 7 -92v91 8 @5,2 l @5,2 o @1x,3 -1t @4d,4 l @5,2 16 @15,2 1a -92vg6 s -92vnb 9 2 \
t p 5 u q b -23g6z -q4 v -3t96j 1v @2,1 19 b -23gzj -2k v -3t9z3 1w @2,1 19 q b -24urf -18 w -3unqz 1w @2,1 1a @h,2 -2l w @f,1 1x -3uojj 1b u q 8 @x,2 -2i \
y @y,2 @2,1 10 v @3nt,2 -b -5j263 10 @5,2 a @5,2 8 v -3rven -3m s -3t9z1 19 -3rvsv b v s -5j2yl f -5j3cv b s e -3rvel z @8,1 11 e @f,1 -p @b,1 10 q 8 w \
@19,2 -2o @19,2 @5,2 b @5,2 w e @4,1 -b z @1a,1 11 @2,1 n e x @9,1 -c @2,1 o x -5kgqj c @2,1 p 8 w @1l,2 -4e y -3tadb b @19,1 10 s y @9,1 0 @2,1 11 @b,2 \
-q @2,1 11 w @1u,3 -n @1u,6 11 s e @l,1 -1 @b,1 12 @b,2 -q @b,1 12 5 u r b -2237q -ak v -3rw7a 1x -3tarq 19 b -224lq -2n v @3q8,2 @2,1 1a r b -23hs6 -18 w \
@f,1 1y 1p @3,1 1b @2,1 10 b -23j66 -3p w -3tc5q 1z 1q -3tc5m 1b -3tcy6 a u r 8 @13,2 -2r y @3,1 1a @2,1 @4n,3 -3qhmu -a @3qh,2 e @9,1 b @5,1 11 8 v 1q \
-3qj0q -3s -3qjta a 1q -3rxl6 11 -3rydq a v 1q -5hqkq g -5hrda a 1q e @h,1 11 @8,1 11 e @k,1 -q @b,1 11 r 8 w @1c,2 -2n @1c,2 y @21,1 b @2,1 11 w e z @a,1 \
-b @2,1 o z @1g,1 e -5j3ra o e x @9,1 -d @b,2 x @9,1 d @2,1 p 8 w 1q y @1p,1 -4j @1r,2 y @1s,1 -r @2,1 11 @b,3 1 @b,6 12 w 1q e @a,1 -m @20,1 12 @20,2 -r \
@20,1 12 @b,3 0 -5j556 12 e @n,2 -5j5xq 12 p 5 10 @8x,3 -7x 12 @8v,1 1y -3w2bf 1c b -24vjz -2o 12 s -3uojh 1z -3uoxr b @5,2 11 @5,2 q b -269bv -1l 11 1p \
@m,1 1z @2,1 10 @5,2 d @2,1 11 b -26a4f -3r 11 s -3w33x 21 @t,3 @5,1 12 1p -3w3i7 c @2,1 11 @8o,3 12 y @1j,1 -42 @2,1 10 @5,2 c 14 @3,1 11 @2,1 o @3al,3 \
@8h,1 -10 @8j,2 13 1r -5kgqh d -5kh4r d @5,2 c @5,2 e 14 1r -3t96h -q -3t9kr d 1r -3unqx c @5,2 @b,2 @i,1 0 @n,7 8 12 @94,3 -4v @94,4 -p @94,2 s y @31,1 0 \
@33,2 y @2g,1 @b,3 12 @94,3 -o 13 -5khj1 12 @2,1 p e 13 @e,1 -1f @2,1 p 13 @9b,1 d @2,1 p s e 14 @l,1 -p @2,1 p 14 @l,1 d @2,1 q e 14 @l,1 -1g @n,2 14 \
-5khxb e @2,1 p q 8 11 y @45,1 -3i 15 @3c,3 p @8,2 -c 16 @6,1 12 1r -3w2bd p -3uo57 d @3bf,3 @31,2 -1f @8,2 @36,3 @5,2 @b,2 -5lvax @36,4 @5,1 d 1s -5lvp6 \
d -5khbv 7 e 16 @l,2 -x @q,4 d 1s -3uo56 d -3uocb 7 @e,2 1t @p,1 -7 @2,1 k @r,2 -7 -5lvwb 7 @b,3 6 @b,4 -6 @b,1 6 8 @40,4 -57 @2,1 12 @40,2 -q 15 @2y,1 12 \
@5,1 q s y @6m,1 -p 16 @f,2 @2,1 q @h,2 -1g 16 @3,1 13 @h,2 @do,3 15 @3y,1 -1g @g,2 15 1u -5khj0 d -5khq5 7 @5,2 j @5,2 e @16,2 -1n 1v -3tada q -3takf 6 \
15 1v -5khxa 7 -5ki4f 6 @5,2 k @5,2 s e 16 1u -3uojg -w -3uoql 6 @5,2 k @5,1 7 @b,2 -5lw3g 6 @18,3 @5,1 k 1t -5lwal @8,2 l e 16 1v -3uoxq -28 @19,2 @5,2 k \
-3up4v 6 @b,2 @1e,3 7 1v 1t @1f,2 @2,2 1t @9,1 -e @2,1 l 5 10 r b -24wcm -cm 12 @fg,2 20 @fg,2 1p -3upc6 c @2,1 11 b 12 @fm,1 -3s @2,1 1c 12 @fm,2 o 1p \
@fn,2 @2,1 11 1q 1p @9,1 2 @2,1 11 @b,2 -r @2,1 12 r b 11 @16,1 -2m @2,1 1e @d,2 @11,1 n @13,2 1p -3w3wm d @5,1 12 b 11 @16,1 -3v -24xqm 1d @10,3 -3uqq2 o \
@2,1 12 1p -3urim @10,3 @b,3 2 @b,5 @2,1 12 10 r @bz,3 @2d,1 -42 13 @ft,2 @2,1 p y 14 @4,1 -d @6,2 @5,2 d @5,2 @c5,3 @ft,1 -11 1w -3tarm p -3rwsm b 13 1w \
-5j3r6 2 -5j4cm c @5,2 d @5,2 e 14 @i,2 -p @i,1 c @5,2 d -3tbd2 c @b,2 @n,5 -5kibm d 1x -5j4ck d -5j4qu 6 8 12 1q y @3k,1 -56 @gj,3 @2k,1 -q @gu,4 @b,1 1 \
14 @3,1 13 @2,1 p @e,2 -1h 14 @f,1 13 @5,1 p @gp,3 13 @s,1 -1c @2,1 p 13 @gt,1 d @2,1 q e 13 @j,1 -1h @2,1 p 13 @gz,1 e @2,1 p 1q e 14 @l,1 -p @2,1 q 14 \
@l,1 e 1y -5j554 q -5j5je 5 e @19,2 -1n @q,2 14 @q,2 1z -5j5xo q -5j6by 6 r @cq,3 15 @3t,1 -3o @5b,1 q 15 @34,2 c @34,2 @5,2 e @5,2 y 16 @f,1 -p @h,2 16 \
1w -3upc2 @3l,3 @5,2 e -3upxi c @d5,3 @p,2 -1f 1x -3tbd0 c -3tbra 6 1w 20 @9,1 8 @2,1 k @b,2 -8 @b,2 @k,2 1t @48,1 -5 @2,1 k 1x -5kix0 -7 -5kjba 6 @b,3 8 \
@b,4 -8 1t @c,2 @2,1 k e 16 @13,3 -1g @13,6 7 @b,2 @1v,1 @1e,4 20 @c,2 @2,1 k 20 @f,1 -e @2,1 k @t,2 @19,2 -p @19,3 1t @1l,2 @2,1 k @1c,2 -e @1c,2 @h,3 -c \
@h,d 8 @66,4 -5w 15 @66,3 q @66,2 -1i 15 @3,1 @66,2 q 1q y 16 @d,1 -o @9a,1 q @5,2 d 1y -3tc5k q -3tcju 6 y 16 @j,1 -1o @l,2 @5,2 d 1z -3tcy4 r -3tdce 6 \
11 1q e 15 @n,2 -1l @n,2 @5,2 k @5,2 @b,2 @6g,1 8 @6g,1 6 1y 1t -5kjpk k @8,1 l 1t @9,1 -f @2,1 l e 15 1z -3rydo -29 -3ryry 5 @17,2 l 20 @6,1 6 @2,1 k \
@e,2 @6y,1 -c @6y,1 5 1z 1t @6,1 l @2,2 1t @9,1 -f @2,1 l 1q e 16 1y 20 @1m,1 -1g @1o,2 20 @1p,1 -e @2,1 k @b,3 0 @2,1 l @b,2 -f @2,1 l @n,2 @1x,2 -d \
@1z,2 1t -5kk3u -e @2,1 l @b,3 0 @2,1 l @b,2 -f @b,2 e 16 1z 20 @24,1 -2b @26,3 @3e,1 -f @2,1 l @b,3 0 @b,7 @n,2 1t -5kki4 -d @2c,7 @b,3 0 @2,1 l 1t \
-5kkwe @b,3 t p h u q i v m @yf,1 -ch -5hnln 11 @5,2 @zy,2 11 v @4i5,2 -a -78v5n 12 l 1b @6,1 a @2,1 o 1b @9,1 e @2,1 o i v s m -5hoe5 -4g @2,1 11 m \
-5hosf -q @2,1 11 s m @y6,1 -1 @b,6 12 v s l @a,1 -m -78vy5 12 -78wcf -q @8,3 10 @8,1 13 l @i,1 -r @b,1 13 q @3g0,4 @1w,1 -2u @2,1 o @5,2 d @5,2 m x @4,1 \
-d @rb,2 o -5j2kb d @8,2 1 1r -5j261 p @8,1 c w l @o,2 -1c @2,1 p z @2d,1 d -7a9q3 p l x @j,2 -e @r,2 @5,2 c @w,3 1r -7a9q1 1 -7aa4b e @5,2 b @5,2 i w \
@2r,3 -4y @10z,2 m @rk,1 @10z,3 @32,4 x @c,2 @2,1 p @e,2 -1f @e,2 w s l @a,1 -n @2x,4 -q @2x,2 s l @o,2 -2 @o,2 x @f,1 f -7aail p l x @i,1 -1g @su,2 @k,1 \
e u q k v @4m8,2 -43 @59,2 @5,2 a @2,1 13 v o @4me,3 13 o @b,2 -902pn 14 k v @4nk,2 -3y @4nk,2 s n @6,1 11 @2,1 14 n @15,1 -r @b,1 13 v -77hdr -m s -903i5 \
1e @8,1 d q @3f3,4 @z,1 -1x @2,1 @43,3 @6i,2 p n x @47,1 -e @3p,2 p @3p,2 x @c,1 1 @a,1 q w @1o,2 -11 @1o,1 15 o @c,2 b @2,1 q x @9,1 f @2,1 r k w @1u,3 \
-4t @1u,5 @2,1 14 @b,3 -2 @b,6 15 w s o @a,1 -o -77hdp 15 -903wf -s @8,3 13 @2e,1 16 o @i,1 -s @b,1 16 h u r i v m -5hp6u -bl @2,1 12 @5,2 a @5,2 v l \
-5game @4p2,2 12 l @b,2 -78wqu 13 i @14s,3 -3x -5gcsu b 1q m @14q,2 @2,1 13 m -5hrda -s @b,1 13 v 1q -77jka -l -77kcu b 1q l -5gc0a 12 @8,1 13 l @f,1 -s \
@b,1 14 r @92,4 @18,1 -2v @2,1 p @5,2 e @5,2 m @14t,2 -e @14t,2 x @b,2 @of,2 p -5hps6 @8z,4 @a,1 -1c @q,3 @21,1 e @2,1 q l @l,2 -f @4y3,2 x @b,4 i w @29,3 \
-4r @29,5 @2,1 13 @b,3 0 @b,6 14 w 1q l @a,1 -n @2f,1 14 @2f,5 @b,3 -1 -78y4q 15 l @l,1 -t -78yxa 15 u r k v @40,1 -44 n @3,1 1e @2,1 14 @8,2 @4a,2 1f k v \
-77jke -2z @3q,2 1e @10,1 c @8,2 j @2,1 1f r k w n @2b,1 -1k @m,1 15 n @2j,2 b @2j,2 @2,1 f w o @c,1 -b @2,1 17 o @9,1 a @5,2 k w 1q n @14,1 -49 @2,1 15 \
@16,1 -t 1q n @24,1 14 @8,1 16 n @9,1 -u @2,1 16 w @1f,1 -n @1p,2 1i @1p,2 p h 10 q @2iu,4 @dw,2 -7t @15c,7 @b,3 0 @dg,3 @16f,2 @5,2 m @15z,3 -r @n,4 \
@16r,3 @16a,7 1n @c,2 @2,1 k 1s -5kh4q -7 @137,2 @2j0,3 @eh,2 -1m @11,1 e @em,5 @b,2 @em,6 c @5,1 d l 14 1r 1d @1i,2 @l,1 k 1s -5j2ka -7 -5j2rf 7 @b,3 6 \
@1c,7 @n,2 1f @l,1 -6 @x,1 k @x,1 -6 @8,2 @2v,2 @8,2 1s -7aa4a -6 -7aabf 7 i @fj,3 13 @er,1 -5b @2,1 q @5,2 d @5,2 m @17n,2 @et,3 @5,2 e @2,1 q s m @17n,2 \
-r @17n,2 14 @n,2 @13p,2 q @12m,2 m 14 @j,1 -1n @125,2 q @13e,2 @8,2 7 1v -5j3cu r -5j3jz 6 12 s l @1f,2 -1l @1k,3 @gb,1 e @2,1 q l @1f,2 -1h @1f,2 13 \
@ge,2 -7aawv q s l @1f,2 -r 1u -5j2yk q -5j35p 7 14 @o,1 7 1u -7aaik r -7aapp 7 l @1f,2 -1p @1f,2 q @1f,1 7 14 @u,1 8 1v -7aawu q -7ab3z 7 q @2io,4 1r 1o \
@3o,1 -3y @48,4 -6 @48,1 6 @b,2 @180,2 @b,7 @n,2 @67,2 -6 @4v,7 @b,3 @n,8 m 16 @10,3 -y @190,5 @o,3 @1b,3 @b,3 1o @c,2 @2,1 k 1o -5lvwb -e @h,1 l @t,2 \
@16,2 -s @2,1 l 1s 1n @1i,2 @2,1 l 1n @g,1 @i,3 @h,2 @x,1 -f @2,1 @h,c @2jl,3 @7d,3 -29 @27,6 @7o,4 5 @1c,3 1d @v,4 1d @v,4 @t,2 @7m,2 -r -7boah k 1s \
-7booq @7m,3 @b,3 5 @b,1 l 1s 1f @15,2 @e,1 l 1f @t,2 @h,1 l @2o,3 @1c,2 -1l @1c,d @h,3 -f @h,5 -6 @h,7 @z,2 @1i,2 -t @1i,b -7bovv l @h,2 21 @10,3 e @k,1 \
7 @k,b i @sq,3 @1d5,3 -62 @9b,1 6 @5,2 k @5,2 @b,3 8 @b,6 7 m @1d8,3 -1o @1d8,7 @b,3 8 @9s,2 1v 1n @6,1 l @e,2 1n @1c5,2 @b,1 l s m 16 1u 1o @12,1 -1j \
@2,1 l 1o @15,1 -e @2,1 k @b,3 0 @b,7 @n,2 1n @a,1 -d @c,2 1n @n,5 @b,2 @n,3 @b,4 l m 16 1v 1o @1n,1 -2a @1p,2 1o @1du,4 @b,3 0 @b,7 @n,2 @2c,2 -d @2c,5 \
@n,3 @b,2 @n,2 l @b,5 11 s l @3u,3 -2a @c1,2 1u 1d @3v,2 @1v,2 1d @1v,2 @b,1 @h,3 @ca,1 -d @ca,2 1u 1f @co,1 k @8,1 l 1f @f,1 -e @b,1 l l 15 @cj,2 -2b \
@cj,2 1v 1d @6,1 k @2,1 l 1d @9,1 @46,3 @h,2 @cs,1 -e @cs,2 @5,2 l @5,2 s l 16 @1o,3 -10 @1o,5 @3j,2 @b,3 @3u,3 @b,5 @n,2 1f @a,1 -e -7bp30 m 1f @a,1 -f \
@1u,1 m @b,3 -1 @b,5 -7bpa5 m @3u,3 1d @3h,1 -2d @3j,2 1d @66,4 @b,3 @3u,3 @b,3 @4h,4 1f @2l,1 -d @29,2 1f @2n,2 @2c,1 l @b,2 @n,2 @b,7 10 q @2ku,4 @kb,2 \
-62 @kg,6 e @kr,4 -78vjv @b,5 f n 14 @7,2 -u @7,2 1r 1i @d,2 @2,1 l @8,1 -7 @e,3 @lh,5 d @5,2 @2ki,3 @w2,1 -1h @a,2 r @15,1 f 13 @w5,1 1 @w7,2 o @r,3 -g \
@15,3 @1h,4 14 -91ha3 1 1r -91ha1 s -91hob f k 12 s n 13 @vx,1 -5e @jj,2 @5,2 f @2,1 r n @jj,2 -1j @2,1 r @2,1 f s n @jd,2 -2 @2,1 r @5,2 @10l,2 r n @j7,2 \
-1k @2,1 r 14 @l,1 g @5,2 12 @x4,3 -1h @x4,1 17 @x4,2 -t @x4,1 17 s o 14 @c,1 -3 @u,1 @zw,2 g o @r,2 -t @2,1 s @h,1 g q @2ji,4 1r 1i @dp,1 -3a @3p,2 @nq,2 \
-7 @fn,1 8 @b,3 @g4,4 @gf,4 @n,2 @k,1 -7 @3c,3 1j @44,2 @s,4 @h,3 n 16 @u,3 -11 @u,5 @eq,1 7 @15,5 m 1s 1i @c,2 @f7,2 1i @f,1 @f7,2 @kp,3 1j @g,1 @g9,4 \
@16,4 @b,3 6 @t,3 @q,1 -7 @n,1 8 @2j0,3 @20,2 -1s @5c,4 @63,2 f @b,2 @5a,1 1 @5a,2 @5,2 d @5,1 g o 16 1r 1k @j,1 -w @2,1 m @r8,3 1k @17,1 @2q,2 m @1k,4 8 \
@k,2 @r,1 -8 @r,2 @w,5 k 11 s n @cs,3 -5m @cs,3 @5,1 k @5,2 15 @51,1 9 @53,2 n 15 @5q,1 -1l @c7,2 s @c7,2 @8,2 8 @2,1 s s n 16 @r,2 -u @w,3 1i @bh,1 l \
@8,1 m 1i @9,1 @do,2 @ha,3 @9,1 @6,2 @1d,3 l @5,1 8 n 16 @16,2 -1t @di,3 1i @az,2 @2,1 m 1i @9,1 -f @2,1 @h,4 @dz,5 m @5,2 11 s o @29,2 -1s @2,1 t 15 \
@7d,2 -91i2l @b,3 @7d,1 -1m @26,1 t @15c,2 g @2,1 t s o 16 @l,1 -w @n,2 16 @l,1 h @2,1 t o 16 @l,1 -1o @2,1 u 16 -91igv g @2,1 u h 10 r @yw,4 @13l,2 -d8 \
@1sn,6 d @b,3 1 -5hps6 d @b,4 c m @1sn,3 -q @n,3 1o @6,1 e @2,1 k @1sq,2 -8 -5j4qu 7 @h,3 -5 @z,2 1w 1n @u,2 @2,1 l @h,4 6 @z2,3 1w -5hp6q -1l @1c,5 @5,2 \
@b,2 -78wqq 2 -78xc6 d @5,2 d @5,2 l @16,3 -r @1n,3 1d @1n,3 @16,5 @1n,3 -7abb6 -5 @t,3 @5,1 e -7abwm d i 12 1q m @1tq,2 -59 @2,1 p 13 -5hqkq f @2,1 @yn,3 \
-5hrda -1j @2,1 q @5,2 e @2,1 r 1q m @1tq,2 -r @1na,2 r @1na,2 @8,2 8 @1ty,4 @yq,3 -5j5xq -1q @1mv,2 r @1tt,2 14 @u,1 8 @8,5 12 1q l @1i,2 -1l @1i,2 13 \
-78y4q f @2,1 r l @1i,2 -1k @1i,2 13 -78yxa f @2,1 q 1q l 14 @l,1 @1n,4 -5hqyy 6 14 @o,1 9 @q,3 @1c,2 -1l @q,2 14 @q,3 s r @yh,4 1w 1o -5kibm -3s @4z,7 \
@b,3 @1tw,4 1o @1s6,2 @e,1 k 1o @f,1 -e @2,1 k @t,2 @5s,2 -p @69,4 -7 @t,3 @b,2 8 @b,3 1n @c,2 @2,1 l 1n @f,1 -f @2,1 @qf,3 @1c,3 -1i @1c,5 -8 @2,1 l 1o \
@1ti,2 @j,2 @h,3 -d @1t,6 @h,4 -f @2,1 l @z,2 1n @g,1 -q @2,1 l @1i,3 -8 @1i,6 m @h,3 -e @h,4 @z,4 1n @z,2 @1g,2 @yz,3 @7g,3 -29 @7g,7 @b,3 7 @b,3 1d \
@2u,4 1d @2u,4 @t,2 1f @a2,2 @7v,1 l 1x -7abwk -8 -7acau 7 @b,3 8 @b,7 @2i,3 @16,2 -z @16,5 @2i,2 m @16,5 @h,2 21 @g,1 @3i,2 e @5,2 @1t,2 e @n,3 -m @n,6 \
@4m,3 @1i,2 -s @1i,1 m 1x 1f @15,2 @1l,1 m 1f @i,2 @1o,1 m @h,2 @10,2 -e @10,2 @k,1 8 @k,8 -g @k,1 n i 11 1q m @1x2,3 -6a @1x2,3 1o @1x0,2 @2,2 1o @1x2,4 \
@h,3 -d @a1,2 1y 1n @6,1 @1xj,3 1n @9,1 -e @h,2 m @1x5,3 -2c @a2,2 1z 1o @1x5,4 1o @1ut,4 @1xm,5 6 1z 1n @h,4 1n @1xm,5 m 16 @1u,3 -1i @1u,7 @b,2 -5kjpk 1 \
@1xa,2 1o @1xa,2 @b,2 @n,2 @20,2 -d @20,4 @n,2 m @b,3 0 @b,7 m 16 @26,3 -2d @2,1 k @26,2 -e @1wz,3 @b,2 0 @2h,7 @n,2 @2c,2 -c @2c,7 @b,3 1 @b,7 11 1q \
@46,4 -29 @4n,3 1d @6,1 m @1v,2 1d @4n,6 -7acp4 -c -78yiy 6 @5,2 m -7ad3e 6 @40,4 -1s -5hrri 6 1z 1d @40,3 m 1d @1d,2 @b,1 l 15 @dj,1 -c 1z -78yx8 s \
-78zbi 6 1q @3l,3 @1f,2 -z @1h,2 @1f,4 m @b,3 @3l,3 @b,5 @n,2 1f @48,2 @1o,2 1f @a,1 -g @1r,1 m @b,3 0 @b,1 n @b,5 @3l,3 @1x,2 -2g @1x,5 @2,1 m @b,3 @48,2 \
@b,3 -g @b,2 @n,2 1f @a,1 -d @29,1 m 1f @2i,1 -f @2c,1 m @b,3 0 -7adho m 1f @n,2 -7advy n 10 r @z8,4 -78wqu -64 @kj,2 r @jv,2 @8,2 2 @2,1 @wc,3 @c,2 -f \
@k7,5 @5,1 e 14 @h,2 @p,4 @yt,4 @a,1 -1h @r,2 -904au h o @i,2 @1o5,2 s 14 @9,1 g @2,1 t k 12 @1np,3 -57 @2,1 17 n @4p,1 @1np,2 17 1q n @is,2 -2 @2,1 s \
@2,1 g n @ip,2 -v @ip,2 @2,1 g @t,2 o -77jka -p @2,1 18 o @r,1 -v @2,1 19 1q o @s,2 -905oq 19 o @l,1 -w @b,1 1a r @xt,4 @2j,2 -3a @mq,2 1w 1i @6,1 f @da,3 \
@es,3 @2dr,3 @2s,1 @nc,2 e @m,2 f @5,2 n 16 @o,3 -u @o,6 7 @b,3 @fr,2 @b,6 @n,2 @9,1 -6 @1g,1 f 1w 1j @45,2 @2,1 n @h,5 @x5,3 @1i,2 -1r @1i,3 @5,1 @4n,2 f \
15 @3y,1 2 @40,2 o @10,3 -g @1z,5 @15,2 @b,2 -904aq 2 -904w6 f 1w -91iv6 f @5,2 k 11 1q n 15 @3k,1 -5u @4c,2 @5,2 g @2,1 t n @9j,2 -1o @2,1 t @5,2 g @5,2 \
1q n 16 @aj,2 -u @8h,1 7 @ao,4 7 16 @o2,2 -7acp6 t n 16 @aa,2 -1o @aa,2 1z @7v,1 n @5,1 7 16 @x,1 9 @2,1 u 11 @56,3 -1l @56,1 1a @56,3 -906ha 1a 1q o \
@10,2 @1wh,2 u @e,1 h o @r,2 -x @2,1 v @h,1 h"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block092
