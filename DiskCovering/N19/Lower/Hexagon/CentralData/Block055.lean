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

/-! Deterministic central-range partition subtree with 2274 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block055
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (5 / 16), (267857142857 / 500000000000)], ![(3131 / 3200), (3 / 8), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6996, String.intercalate " " [
  "1m 0 4nb 4xs 1 b w 2 76epz5rz cre66i9s 0 93z 9vk 1 l 1s 2 vj5iyvt 1lf9rta8 0 pz sg 1 15 3k 2 1du3gt55 2jvmu3nk 0 zvz 13i8 1 29 74 2 p2l2sft 19xtf1ts 1 \
2b 74 0 1099 13i8 2 6vn3w71b @10,1 2 73bz3gf7 @3,2 71slnlqt @3,2 74vcjb3l @3,1 1 17 3k 1 2d 74 1 2f 74 0 iel jr4 0 10mj 13i8 0 7ed 7wg 2 3oa3va8r \
6dp3394w 2 q5chhih @16,1 2 1sziur43 36ujjmkg 2 78ps4xsj @x,2 wvlsc85 @1x,1 2 7a95ksgx @6,2 7bsj0n5b @3,2 7fmym9u9 @3,2 7e3l6f5v @2i,2 1zlb 270g 1 4h e8 2 \
qoq6u1t @20,2 4j e8 0 1zyl 270g 0 20bv @3,2 20p5 270g 2 7h6c24in @r,2 xjtx0wb @13,2 3qz0e0xf @1i,1 0 em3 fsw 1 n 1s 1 19 3k 1 2h 74 1 2j 74 1 1b 3k 1 2l \
74 1 2n 74 0 1w9 1z4 0 irv jr4 0 11d3 @2l,2 11qd @3,2 j55 @9,2 123n @6,2 12gx @3,2 1 2 3 4 5 6 7 8 9 a -swzkr 179 @2,1 c @5,2 c @2,2 9 a b -svlek o \
-svllp u b -swzz0 -i @5,2 a @6,4 v @b,5 8 9 -sye57 -2v @u,2 o @5,1 c 9 c @g,2 @w,2 @l,4 -sx065 u @b,3 @6,2 @b,6 7 8 d @1r,2 -2w @1w,3 e -uo74q c -uo7bv v \
-uo74r -j d @1o,3 p @1o,7 a b -uo7j0 -i -umt5p v @5,5 8 d @1x,2 -2y @1x,2 c @x,1 d -uplp7 c d @1r,3 p @1r,4 -j @5,1 w c @u,2 -j -uo7q5 @z,3 @5,2 w f 6 7 \
9 a g -svlsu -2b -svlzz u @5,2 -i @5,1 v @b,3 @6,3 @5,4 u 9 c @7,2 -17 @c,7 @b,3 @n,7 v 7 d @10,3 @o,5 -j @1b,4 -umtcu -i -umtjz w @5,2 -j @5,1 v d @10,3 \
-18 @10,7 c @n,4 v @n,4 w 6 7 h 9 -svm74 -2e @2,1 q 9 a -su7tu 5 @2,1 d @5,2 d @2,2 @h,3 -18 @h,3 c @h,4 @5,2 @h,3 7 h d @i,2 -umtr4 r @u,3 4 @z,3 -ulfdu \
e @2,1 d @h,3 -19 @h,3 @z,3 -svmea d -umtya d 5 6 i @7l,3 -7g @2,1 o 9 j @5b,2 11 @77,6 v @b,3 @5m,2 @b,6 @t,3 -2x @t,3 k @t,5 -swzz1 -i @8,3 c @8,2 \
-syejh -i i 8 d @m,1 -23 j @6y,1 o @70,3 @19,3 q @70,7 j @70,a @w,3 -2z @t,1 p d @1c,3 12 @o,2 @27,5 k @o,5 b -upm3g @7t,5 i 9 j @7t,6 -sx0da @5v,3 @b,3 \
@76,4 @b,4 9 k @7,2 @6i,4 @c,2 -sx0kf v @b,3 @n,5 -j @b,1 w i d j @8,2 -19 @d,1 w @d,3 @5,2 j g -uo7xa @71,3 @5,5 d @10,3 @n,6 @10,2 k @i,3 -uo84f @n,4 \
@5,2 6 i @7t,7 @6a,1 @6c,2 q @b,3 -v @b,6 r i @70,3 -w @70,3 @c,2 @6x,1 r @b,5 q @b,5 4 5 l 7 8 m @ds,3 -7k @ds,4 @8,3 d @8,4 m @dp,3 p @dk,1 w @52,3 \
@dp,2 @e0,5 @b,3 -k @5,2 8 m @dv,2 -30 @6v,2 c @3,1 @e0,3 m @dp,3 q @5w,3 @6u,4 @b,3 -i @b,4 -k @5,2 7 8 n @1x,3 -30 @1x,1 w @25,4 -wfeoq d -wfevv w \
-wfeor -k n @1u,3 q @25,5 @v,2 a b -wff30 -j -we0pp w @5,2 -k -wffa5 x 8 n @20,2 -32 @25,3 -wgt97 d @2,1 c n @1u,3 r @25,6 w c @z,3 @u,2 @5,2 -l @5,2 f l \
7 m @ej,3 -2c @ej,6 w @b,3 @71,4 @5,4 m @ej,3 -19 @ej,7 @eu,5 @n,3 -k @5,1 x 7 n @10,3 -18 @d,7 a g -we0wu -j -we13z x @5,2 -k @5,1 w n @10,3 -1a @1n,7 c \
@n,9 x l 7 h m @7c,1 -2f @7p,2 m @f1,2 5 @f1,2 @f5,2 @e,3 -x @e,3 @7q,1 @7s,3 7 h n @a,1 -v -we1b4 r n @l,1 6 -wcmxu r @b,3 -y @b,3 @l,1 6 -we1ia r 5 l i \
8 m @e4,2 -7r @54,2 @5,2 @5b,2 c m @dy,3 @54,8 @e9,5 @79,6 8 m @r,1 -31 @e9,2 m @dy,3 13 @dy,7 @e9,8 @t,2 x i 8 n @1o,2 @6x,3 j @6x,5 @1i,3 s @k,2 @1i,5 \
j @6x,9 y 8 n @w,1 -34 @t,1 p n @1i,3 14 @t,2 -upm3h -k k @l,2 d @q,2 -wgtnh -k f l i m @ea,3 -1f @ea,7 @el,5 x @5,2 @6k,3 m @ea,3 -1a @ea,7 @el,5 @n,4 \
@5,2 i n @10,3 @6x,2 @10,6 j g -wffha @6x,4 @5,1 @6x,3 n @10,3 -1b @10,7 k @n,3 -wffof @n,4 @5,2 l i @7k,7 @6j,2 @f9,3 @7h,a i @76,3 -w @76,6 s h @8,1 -y \
@8,2 x @8,2 o 3 4 p @ro,4 q -su883 -6m r -sstus u -ssu1x f @8,2 -w r -su8f8 v @8,2 @h,3 -w @h,4 g @8,2 -x @h,5 9 c @a,2 -1o @a,3 -su8md @z,3 -x -su8f9 v \
@e,3 -h @6,2 @5,2 -i @5,2 7 d @19,3 -18 @19,2 w @1q,4 @19,6 a q -ulfs3 -w r -ulfz8 v -uk1lx g @8,2 -y -ulfz9 v d @19,3 -19 @19,6 w c @i,2 -i @i,1 w @5,2 \
-j @5,2 6 7 s 9 a t -ssu92 -2j -ssug7 f @5,2 -2 @5,2 @b,3 -1 @6,1 g @b,5 9 a u -ssunc -q -ssuuh f @5,2 -1 @5,2 @b,3 @6,3 @5,5 s 9 c @v,2 -1o @1b,3 -su8ti \
@10,2 g @b,3 @6,3 @b,4 f 9 c @1b,4 g @5,2 -2 @5,2 @b,3 @6,3 @5,5 7 s d @2c,3 @1c,4 @16,4 a t -uk1t2 -1 -uk207 f @5,2 -2 @5,1 g d @2n,5 @11,5 f a u -uk27c \
-1 -uk2eh g @5,2 -2 @5,2 s d @2c,3 -1q @2n,8 -uk1t3 -1 -ulgdj d d @26,3 -a @2h,9 @10,4 -uk27d -2 p @s9,4 @5n,2 -4j @71,7 @b,3 @5y,3 @b,5 9 k q -svmsj -18 \
@n,3 @5,1 @c,3 @b,3 @n,4 @5,4 i d @10,3 -1a @10,6 w j @73,a d @10,3 @n,4 @10,4 k q -umucj @i,2 x @5,5 6 i s 9 j @3n,2 -2k -su90n @3s,4 @5,1 g @b,3 @6,3 \
-su8tj -2 9 j @3v,4 f u -su97s @7c,3 @b,3 @7n,4 @b,4 s 9 k @s,1 -1p @2,1 e @5,2 e @2,1 d 9 k @j,2 -9 @j,2 -su97t -2 k @3,1 e @2,2 i s d j @k,1 -19 @o,2 j \
@5j,1 e @2,2 d @1q,5 g @r,2 j @5d,1 e -ulgrt e s d @1c,2 -1b @1h,3 @q,5 @19,2 -9 @19,2 k @l,2 @2,2 4 p @q0,4 @4c,2 -4k @4h,7 @b,3 @4s,2 x @b,5 m @c7,3 \
-1b @n,4 @59,3 @ci,a @q0,4 @8,2 -19 @10,4 -k @5,2 a q -wcnc3 -i -wcnj9 x @5,2 -k @5,2 n @1b,5 @n,6 c @n,a l 7 s m a @9k,1 -2k @2,1 d @5,2 f @5,2 m a \
@3w,1 -9 @2,1 d @5,2 f @43,2 s m @a7,2 -1b @a7,2 c @3,1 f @41,2 m c @g,1 -a @i,2 @5,2 @n,3 7 s n @16,2 -1a @2,1 e -wb9d3 f n @13,2 4 @g,2 -wb9rd f s n \
@x,1 -y -wcnxj s n @b,1 5 @b,1 t p @n9,4 @2q,2 -4d @3v,7 @9l,7 @8y,4 m @9a,3 @3i,4 @5,1 @3i,3 @b,3 @5g,4 @b,3 y i n @10,3 @o,2 y @o,5 j @41,2 -j @41,1 y \
q -we1wj @46,2 y n @10,3 -1d @n,6 y k @i,2 @n,5 -l @5,2 l i s m @8s,2 -2l @84,4 m @8m,2 5 @81,4 s m @c,1 -x @2,1 s m @9,1 @d,2 s i @3u,3 -w @3u,1 t n \
@c,2 -wcobt t @b,3 -z @b,7 3 4 v @nh,4 w x y -srgh7 -70 -ssv1n 7 @5,2 7 @5,2 z -srgvg 9 -srh2l g w x 10 @a,1 -x @c,2 @2,1 8 @e,2 g @e,2 a w 11 @a,1 -w \
@2,1 e @c,2 h @c,1 f @b,b 9 c w x @b,1 -1p @d,3 -ssvfw @d,2 g @b,3 @1d,2 @b,6 c @10,3 @c,2 f @c,4 @1b,4 @n,5 i @n,2 7 d a w 12 @1c,5 @1p,1 @e,2 f @b,3 \
@p,4 @b,4 a w 13 -uk2ln -w @2,1 e z -uiofg i -uioml f @b,3 -x @b,6 g d c @10,3 -1r @1p,6 @1b,8 @20,4 c @10,3 -y @2,1 f z -uk2zw @10,3 @b,3 -z @b,7 6 7 14 \
9 a 15 -srh9q -36 -srhgv f @5,2 -1 @5,1 g @b,3 @6,3 @5,2 -2 @5,2 9 a 16 -srho0 -s -sq3ap f @5,2 -1 -srhv5 f @b,3 0 @b,1 g @5,2 -2 @b,1 g 14 9 c @v,2 -1q \
@10,7 @b,3 @1b,9 c @1b,3 @v,2 @1b,5 @b,3 0 @6,2 @b,4 g 7 14 d @2c,3 -1p @11,7 a 15 -uiotq -1 -uip0v g @5,5 d @2n,a g a 16 -uip80 -1 -uipf5 g @5,5 14 d \
@2c,3 -1s @1b,4 @2h,3 c @1b,7 -2 @1b,3 @2n,a g c @16,5 -uip81 -1 v @pw,4 @8y,3 -4p @8y,5 -ssvn1 @99,a @b,2 j @8y,9 @n,3 @b,2 -y @b,7 9 k @10,3 -1q @d,6 f \
@1b,8 @o,3 k @10,5 @ak,4 @1b,3 @a,2 -ssvfx x i d j @8s,3 -1a @1u,8 @j,2 @8,2 w @2e,4 @8z,2 -uk2zx x @5,2 -i @5,1 w d k @l,2 -1b @14,1 w @5,2 -i @19,2 k \
@i,5 @5,4 x 6 i 14 9 j @58,2 -2q @9b,3 -ssvu6 @5d,3 @b,3 @80,4 @b,1 @80,4 j @5d,7 @90,3 @b,3 @5j,3 @5,5 14 9 k @v,2 -1r -ssw1b @10,3 -1 @5,2 @b,3 -2 @b,7 \
9 k @1b,6 -ssw8g @10,3 @b,3 @1b,4 @b,1 @1m,3 i 14 d @2c,3 @an,4 @2c,4 j -uiotr -1 -uk3e7 f d @26,3 -c @26,7 j @7p,2 @2,1 f 14 d k -ssvu7 -1c @2,1 e k \
@r,2 @t,3 k -srho1 -c -ssw8h f k @l,2 -uk3sh f 4 v @s8,4 w 17 @4n,1 -4o @fe,7 @4x,2 -z -uiofh x a @6,2 -h @6,1 @58,4 @5,2 m c @7,2 -1c @67,4 -j @5,2 @b,3 \
-h @5v,7 7 n @10,3 -1a @16,2 @o,3 @1b,4 -wba5n @1b,2 x @5,2 @b,3 n @10,3 -1d @1b,6 y c @i,2 -i -wbajx @n,4 @5,1 y l 7 14 m a @48,1 -2s @2,1 e @5,2 g @5,2 \
m a @3f,1 -c @3h,2 @5,2 @by,2 e 14 m c @g,1 -1c @i,2 @5,2 @n,4 c @n,4 @m,2 7 14 n @d,1 -w @2,1 v n @a,1 2 @2,1 v @b,3 -z @2,1 u @b,2 3 @2,1 w v @s5,4 \
@2h,2 -4j @a4,6 x @b,3 @6,3 @48,5 m @a4,3 @4k,8 @af,5 y @5,2 -k @5,2 i n @10,3 -1b @d,7 j @3x,4 y @5,2 -k @5,1 z n @10,3 -1e @n,7 k @4f,4 z @n,5 l i 14 m \
@8s,2 -2t @81,4 m @8j,2 @35,2 @3u,3 14 m @c,1 -z @2,1 u m @87,1 4 @2,1 u i 14 n @a,1 -w -wbay7 @3u,3 4 @45,4 @b,1 -10 @b,1 v n @l,1 3 -wbbch w 2 3 18 5 6 \
19 @21y,3 -i8 @21y,3 1a -syejh 12 @2,1 c @5,2 c @2,1 d 8 9 -szspn -22 @2,1 o 9 @g,3 p 19 @217,3 -1s @222,2 d @o,2 13 @o,2 1a -upm3h c @2,1 d 8 d @r,1 -24 \
-ur09n o d 1b @f,1 14 @h,2 1b @h,4 f 6 19 9 1a @1z9,2 -1f @20k,2 @20p,5 @b,3 @1zk,3 @5,5 9 1b @21c,3 @c,7 @b,3 -k @b,4 @y,2 w 19 d @10,3 -1a @o,7 1a \
@20p,a d @10,3 -19 @n,6 x 1b @1lm,5 @5,5 6 19 h 9 -sx0rk -2e @2,1 @21c,8 @9,1 -v @b,3 -sx0yq 6 @2,1 q 19 h d @a,1 -w -uo8bk @211,3 @1m3,4 @8,1 -w d @i,1 \
w -uo8iq r 5 6 1c 8 @4f,1 -7n @56,2 1r @56,2 @8,2 -1r 9 -szt3x 1s @2,1 p 1c 8 @4u,1 -1u d @f,1 1t @4o,1 p @8,2 -1t d @f,1 1u -ur0nx p f 6 1c 9 1d g \
-syexq -12 @2y,2 -syexr -i @8,3 c @8,3 -j 9 1e @4,1 -c @2,1 d @5,2 c @2,1 e 1c d @l,3 -f @3m,2 @l,2 1d g -upmhq c @3j,2 -upmhr -j @o,3 -d @t,3 @9,1 d \
@2,2 6 1c h @38,1 -1h @3i,2 w @2,1 r @8,2 -w @5,1 x 1c @3c,2 -7 @39,1 w @5,2 -5 @5,1 x 18 5 l 19 @1va,3 -74 @1va,3 @87,2 14 @7s,2 @5,2 d @8c,3 m @38,1 \
-26 @2,1 p m @g,3 q 19 @1ua,3 -1u -wi7tn p n @o,2 15 @t,3 -wgtnh d @2,2 8 n @r,1 -27 @h,3 @g,2 @b,1 q f l 19 m @7d,3 -11 @7d,6 x @b,3 @71,8 m @7d,3 \
@1uf,2 @c,6 @7o,a y 19 n @10,3 @1ts,2 y @5,2 -l @5,2 1a @1tn,4 y @5,2 -l @5,2 n @10,3 -1c @i,2 @4p,1 -k 1b -wffhb d -wgu1r d l 19 @4b,2 -1h @1ts,2 x \
@80,4 -x @4j,2 19 h -wffvk -6 -we1ia y @5,2 -7 -wfg2q y 5 l @7r,3 -78 @49,2 1u @7r,4 -1u m @7p,1 1v @7r,2 1c 8 @3x,1 -1v @3x,2 1v @3x,2 @8,2 -1w n @f,1 \
1w -wi87x q f l 1c m 1d @22,1 -11 @2,1 e @5,2 c @5,2 m @3,1 -d @2,1 q 1c n @c,2 0 @7a,2 @2i,1 e n @7,2 @5,1 q l @73,3 -13 @2f,1 y @78,4 y 1c @2f,4 z \
@2k,5 o 3 18 p @er,4 @1lr,2 -5w -svmzp @1n7,4 @5,1 w @b,3 -j @6,2 @b,5 9 1b @7,2 -19 @c,4 @h,2 x @b,3 @n,5 @b,3 @er,3 @8,2 -1b @8,2 @d,5 1a @1e4,3 -umujp \
@1e9,4 @5,1 x d @10,3 -1a @1b,9 @i,4 @5,5 6 19 s 9 1a -su8tj -2k @1l5,2 @5,2 d @5,2 9 1a -su97t -a @2,1 f @5,2 d @5,2 s 9 -svndz -1a @2,1 r 9 1b @a,1 5 \
@1mx,4 19 s @u,2 @1dj,3 d @r,2 @f,3 @1ml,4 @r,1 -x -umuxz s @12,2 @1dx,2 t p @ec,4 @2e,2 -4a @2j,3 -sx1cz @46,3 @b,3 @2p,3 @b,2 @5,3 9 1e @7,2 @36,2 @c,6 \
@b,3 -k @b,7 @eu,3 @10,2 -1c @d,7 1d @3u,6 -uo8wz @4h,4 @10,3 @54,2 y @15,4 y 1e @i,2 -k @n,6 y 6 1c @3u,3 -2l @3u,3 -svns9 5 @2,1 s @b,3 -w @2,1 s @b,5 \
1c @3o,3 -y @3o,1 t d @c,2 -umvc9 s @3z,7 @b,1 6 @b,2 18 p @e9,4 @2e,2 -4d @68,7 @76,5 @b,6 m @6v,3 -1b @c,4 @2j,2 y @b,3 @6,3 @5,5 @e9,3 @o,4 @d,6 1a \
@1la,3 -we23p @1lf,4 @5,2 n @10,3 -1d @i,1 z @5,2 -l @5,2 1b @n,a l 19 @1ky,3 -2m @2,1 t @1ky,4 t s m @3b,1 @3o,2 @1l9,5 t 19 @1ky,3 -x @1ky,6 u s -we2hz \
-10 @5,1 z p @dx,4 @1q,2 -3o @2i,3 @5p,3 y @b,3 @36,4 @b,3 z m @67,3 @2i,2 @c,6 @b,3 @2o,3 @5,5 @er,3 @36,6 @d,4 1d @31,4 z q -wfggz -l @5,2 n @10,3 -1e \
@i,2 -uo8x1 -l 1e -wfgh1 f @2,1 e l 1c @39,3 -1n @6x,2 m @6k,1 @6x,2 t s @3j,2 @5,1 y 1c @33,2 -5 -we2w9 z @5,2 -6 @5,2 3 18 v @fk,4 w x -su9m3 -6b @2,1 \
@1b1,7 @8,1 -x @1ag,2 1a @6,2 @1ah,2 w @5,5 9 1b @7,2 -1a -sua0d @c,4 @5,1 x @b,3 -j @6,2 @b,5 @fq,3 @8,2 -1c @1bh,2 @10,4 x 1a w -ulh63 @11d,3 @5,2 \
@11z,3 d @10,3 -1c @10,4 @15,2 y 1b @n,3 -ulhkd @n,3 @5,2 y 6 19 14 9 1a @19h,2 -2r @1an,7 1a -ssvu7 -2 @2,1 f 9 1a @1ac,2 -c -sswfl @1as,4 @5,2 1a \
-ssw8h -1 @194,2 14 9 1b @19m,3 f @5,2 f @t,3 1b @g,1 @19m,3 @5,2 f @2,2 19 14 d @1c,2 @o,3 @1a7,3 @13,2 3 @g,2 @1a4,2 14 d @10,2 -y @h,5 @e,1 @129,3 v \
@gh,4 @35,2 -4e @4l,7 @b,3 @4l,8 9 1e @7,2 -1b @c,3 -svo6j @3x,3 @b,3 -k @6,2 @b,5 @gh,3 @d,2 -1d @10,7 1d @4g,5 @5,5 d @10,3 @n,2 @10,6 1e @i,2 -k @i,1 \
z w -umvqj @5,3 6 1c 14 9 1d -suaen -2s @2,1 f @2,1 e 9 1d @35,2 @43,4 14 9 @c,1 -x @2,1 t 9 -suasx 4 @2,1 u @t,2 d @a,1 -y -ulhyn u @3u,5 @b,7 @n,2 \
-ulicx v 18 v @gn,4 @1x,2 -4i @17z,3 @7x,4 @b,3 @19a,4 @2d,2 @5,2 m @7s,3 -1d @37,7 @83,5 @n,4 @2v,2 @gn,3 @o,3 @v,1 z @10,4 z 1a w -wcoq3 @195,3 @5,5 n \
@10,3 -1f @3v,3 @10,4 1b @i,2 -j -wcp4d @n,3 -l @5,1 10 l 19 @19g,3 @19w,2 @19g,3 3 @2,1 v @19r,5 v @19r,5 @n,2 @19g,2 -x @19r,2 -wbbch 4 14 @5,1 -5 @5,1 \
10 v @gk,4 @1n,2 -3s @1s,7 @b,3 @5y,4 @5,4 m @6a,3 -1e @6a,7 @6l,7 @5,1 -l @5,1 10 @gk,3 @o,6 @1b,6 @3l,2 @2y,2 @33,5 n @10,3 @3q,5 @10,3 1e -wcoq5 -k \
-we3al @wy,3 14 m @6k,1 -1u @2,1 @39,5 v 14 @8,1 -z @6r,1 z @h,2 -wcpin -4 @36,1 z @5,2 -5 -wcpwx 10 1 2 1f 4 5 1g 7 8 1h @35z,3 -hz @35z,2 -wgt97 -k a \
-wfeor @2y8,3 1h @35t,3 s -we0pp @34u,6 @364,5 @2y8,7 1h @35z,2 -35 @u,2 @364,4 d 1h @35t,3 s @35t,7 @364,a y 7 8 1i @1u,2 -33 @10,2 @1z,5 1i @1o,3 t \
@1o,1 y @1z,9 @v,2 @5,2 -m @1z,3 1i @1u,2 -37 @u,2 @2,1 e 1i @1l,3 15 @l,4 @1l,3 @b,3 @38u,2 y -wff31 -m f 1g 7 1h @36b,3 -1e @35o,4 -l @5,2 @36m,5 y \
@b,4 y 1h @36b,3 -1c @2ze,7 @36m,5 @15a,4 @5,2 7 1i @10,3 -19 @1b,6 y @1b,8 -m @5,1 z 1i @10,3 -1d @10,7 @b,3 @1h,2 z @b,2 @n,3 1g 7 h 1h -we1b4 -2g \
@2zq,2 1h -wcmxu @377,2 s @b,3 -z @b,3 -we1ia @301,3 7 @302,2 -w 1i @i,1 y @2,1 t @8,2 -11 @e,1 z 5 1g i 8 1h @4h,1 -7d @2,1 q 1h @35b,3 @4j,2 @64,6 @b,3 \
@4j,4 -l @q,3 -29 @35j,2 1h k -wgtnh 16 @1b4,2 @5,2 @1b9,3 i 8 1i @g,1 -28 @18,2 1i j @s,1 16 @2,1 d @5,2 e @2,1 c @h,3 -2a @h,3 @r,1 17 @1br,3 1g i 1h \
@34k,3 -11 @56,7 @34v,5 @46,3 @3v,3 1h @34k,3 -1d @1as,6 z @b,3 @6,3 @n,3 @5,2 i 1i @10,3 -1a @56,7 @b,3 @56,3 -wffhb -m 1i k @4,1 -e @1bi,2 @5,2 e @5,2 \
1g i @4j,2 -1h @1b7,3 @5,1 -8 @4o,2 @b,3 -5 @1bi,4 @b,3 4 5 1j 7 8 1k a -y80t7 -7c @2,1 c @2,1 e 1k a b -y6mn0 17 -y6mu5 y -y6mn1 -m a @3,1 e @2,1 d 8 1k \
@i,1 -2b @2,1 q 1k c @a,1 16 @c,2 @5,2 @h,3 7 8 1l @g,1 -28 @i,2 1l @u,2 18 @2,1 @h,2 f @e,3 -21 @2,1 r 1l @9,1 17 @2,1 s f 1j 7 1k a g -y58gu -12 -y58nz \
z @5,2 -m @5,2 @b,3 -k @6,2 -y58gv -m 1k c @9,2 -f @9,2 -y6n1b -m c @3,1 f @2,1 c 7 1l a @j,1 -a @2,1 d @5,2 f @5,2 1l @f,1 -f @2,1 s 1j 7 h -y58v4 -14 \
-y3uhu y @5,2 -8 -y592a z @b,3 -4 @b,1 10 @5,2 -a @b,1 10 5 1j i @3f,3 -7p @3f,3 -y817h 18 @2,1 r @b,3 -20 @b,7 i @36,3 -1x @3k,3 @a,1 19 @n,3 @8,1 -22 \
@8,2 20 @2,1 @3e,3 i 1k j @23,1 -11 @2,1 d @2,1 e 1k @3,1 -1 @2,1 r i @2i,2 2 @2,1 t @5,2 -2 @2n,3 i @2n,3 @27,2 h -y6nfk -9 @5,2 @b,3 -5 @b,6 11 o 1f 4 \
p @fi,4 @2r0,2 -64 @2qd,3 @5,1 @2qd,3 @2w4,a @fi,3 @7,2 -1d @n,7 @b,3 @2rb,4 @n,4 @fi,3 @8,2 -1a @8,1 z @1b,8 @o,2 @b,6 1i @10,3 -1e @c,7 @1b,5 @b,5 \
@fi,3 s 1h -wb9d3 -2n @2,1 t 1h -wb9rd @2vn,3 s 1h -wcnxj -10 @2,1 u @b,2 4 @2,1 u 7 s 1i @l,1 -w @2,1 u @b,2 s @h,1 -7 @5,1 z p @df,4 @1c,2 -3q @2u3,6 z \
@b,3 @2y,2 z @b,5 1h @2uq,3 @2f,2 @2vd,6 @2v1,a @df,4 @10,2 -1b @10,7 @1b,5 10 @b,2 -m @b,2 1i @10,3 -1f @c,6 10 @b,3 @1y,3 -we1wl -m 1g i @3c,3 -1n \
@3c,3 -wcobt 4 @1a7,3 @3m,2 @1a7,2 i @6,2 -4 @6,1 10 @5,2 -8 @5,2 4 p @c0,4 q -y3uw3 -3m -y3v39 10 @5,2 -m @5,1 z @b,3 -j @6,2 @b,4 10 1k c @7,2 -1g @n,6 \
10 c -y3uw5 -k @2,1 d @c6,3 @5,1 -a @7,2 @2,1 h 1l @3,1 -3 @2,1 u 1j 7 s -y3vhj -1a -y3vvt z @5,2 -7 @5,2 @b,3 -2 @6,1 10 @5,2 -8 @5,1 11 p @au,4 @u,1 \
-3y -y59gl d @5,2 g @5,1 e 1k k @4,1 -g @6,2 @2,1 g i 1l @4,1 2 @2,1 u @5,2 -2 @5,2 1j i @14,2 -19 @19,7 @b,3 -4 @6,2 -y3vhl -8 1f 4 v @aw,4 @28z,2 -5h \
@2do,7 @b,3 @2a2,7 @aw,3 @7,2 -1e @c,7 @2em,5 @2a2,3 -l @5,2 @aw,3 @8,2 -1b @d,7 @1b,5 @b,5 10 1i @10,3 -1h @7,2 @n,5 @b,3 @24,2 @b,5 10 1g 7 14 1h \
-uiotr -2v -wbay7 w 1h @2b9,3 v @b,2 @9,1 -11 @b,2 @xt,1 3 7 @115,2 -1 @xz,3 @5,1 -6 @11a,3 @aq,4 @16,2 -3v @29,7 @b,3 @1m,7 @aq,3 @7,2 -1f @n,7 @2dm,5 \
@n,6 @aq,3 @8,2 -1c @d,4 -m @5,2 j -wba5p -j @2,1 e 1i @u,3 -g @c,2 -wcoq5 -m k @c,1 h @5,1 @qd,3 @2g,2 -1v @2l,4 @13v,2 z @b,3 @2w,2 10 @5,2 -7 @5,1 11 \
4 v @a8,4 @15,2 -3p @15,2 @12,1 -m a @15,2 @2,1 f 1k c @4,1 -i @6,2 -y3wa5 h 7 1l @6,1 3 @6,1 w 1l @3,1 -3 @5,2 1j @49,3 -1g @1d,7 @4k,5 11 -wbay9 -7 v \
@9k,4 @y,1 -32 @16,4 1k @10,4 i @3,1 @1a,2 t 1j @2i,3 -j @u,2 @15,4 12 i -y3x2p -2 @2,1 u 2 1f 18 5 1g 19 8 1h -wi7tn -i1 @25w,2 1h @v3,3 r @b,3 -1x @b,4 \
@ug,3 19 8 1i @22c,2 @2,1 @us,5 r @22m,2 -1z @8,2 1y @v0,4 19 1h @255,3 -10 @ud,2 @t3,1 -l 1a @t8,4 1h @24z,2 -e @24z,2 @22j,2 19 1i @f,2 1 @f,2 @j,2 1i \
@c,1 -1 @2,1 s 1g @251,3 -14 @te,2 @tj,3 @22m,2 @25c,5 @b,5 10 5 1g @24v,3 -7l @2l,2 1x @24v,4 -1x -wi87x 1x @e,3 -18 @6,1 1z @5,2 -19 @5,2 f @r,2 1h \
@1k,1 -a @1m,2 @5,2 @1r,2 r 1c @1x,2 1 @6,2 @2,1 0 @k,2 @1j,2 -c @1j,2 @1o,5 @24r,5 @b,3 -9 @5,1 11 18 5 1j 19 8 -y9fdn -7o @rd,2 1y @qt,2 @8,2 -21 @5,1 \
1z @e,3 -18 @6,1 21 @5,2 -1b @5,2 f @r,2 @r1,2 -9 @qq,2 1k -y81lr -2 @2,1 s 19 @r5,2 @5,1 r @h,2 @qk,2 -b @qp,5 -y6nmq 11 19 -y6nfm -6 @2,1 r 5 1j 1c \
@17,2 -6x -y9frx 20 @5,2 -1a @5,1 21 @b,3 @6,2 22 @5,2 -1c @5,2 f @o,2 @1a,1 -8 @1c,2 @2,1 t @8,2 @11,1 i -y8202 s @2,1 u o 1f 18 p @6o,4 @m0,2 -4d \
@1tr,3 @my,2 @5,2 @1xv,5 @b,6 1h @1xk,3 -1e @c,7 1b @mt,1 -k @2,1 @76,4 @5,1 -d @7,2 @5,2 f @5,2 1i @i,2 -f @6,2 @a,2 1g 19 @mt,2 -19 @n4,2 @1u8,3 @5,2 \
@b,3 @n9,4 @b,1 @n9,2 11 p @6l,3 1d @u,1 -3v @1vl,2 @5,2 @1vq,3 1h @3,1 -f @2,1 t 1c 1i @4,1 1 @6,2 @5,2 0 @5,2 @t,2 @11,2 -19 -we2w9 @16,3 @1vp,2 10 \
@b,3 @6,2 11 @5,2 -7 @5,2 18 p @63,3 @lr,1 -3t @lt,2 @5,2 @ly,3 19 @m8,3 s @h,2 @ls,2 -f @ls,1 12 s -y5a1z -9 @5,2 19 @ly,1 -5 -y5a21 u p 1j 1c -y6o11 \
-31 @2,1 t @2,1 w @8,2 @d,1 f @2,1 t @2,1 x 1f 18 v @5e,4 @1ig,2 -4q @1mb,4 @k8,3 @1mm,5 @hg,2 -l 1h @1m8,3 -g @1j0,2 @9,2 1b @3,1 g @2,1 @58,4 @5,1 -d \
@hw,2 @b,2 1i @3,1 -1 @2,1 @1e,3 @f5,2 -1f @gf,4 @ko,3 @b,3 -3 @fl,4 @b,2 11 v @52,4 @u,1 -3z @1a,2 @13,2 1h -we3al -1 @2,1 v 1c @19,2 1 @2,1 w @1e,6 \
@1k1,3 @1e,2 11 @5,2 -6 -wcpwx 11 @b,3 @1e,3 -wcpip -6 18",
  "v @4w,3 @hf,1 -2v @hm,2 @2,1 -2 19 @3,1 y @2,1 u @e,2 @hb,1 -j @2,1 v @2,1 10 v 1j 1c @d,1 -2a @f,2 -y5aul z 1j @c,1 c @2,1 1w"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block055
