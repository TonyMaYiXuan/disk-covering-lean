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

/-! Deterministic central-range partition subtree with 1853 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block037
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(337 / 320), 0, (428571428571 / 1000000000000)], ![(481 / 400), (1 / 4), (267857142857 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5763, String.intercalate " " [
  "1w 1 1 8 2 32qvpcrf 6dp3394w 0 2s9 2gw 1 1 g 0 5dv 4xs 1 1 w 2 q5chhih 1lf9rta8 0 al3 9vk 1 1 1s 2 5n1a4he9 cre66i9s 2 5zc9natb @3,2 5w9irlgj @3,2 \
luaup7t 19xtf1ts 1 3 1s 0 ayd @l,2 3 w 1 5 1s 1 7 1s 0 5r5 4xs 0 gb e8 0 box 9vk 2 1mg6qdqh 36ujjmkg 2 19j1u0uh 2jvmu3nk 2 68kiaevl @10,1 0 kzj jr4 0 lct \
jr4 2 su90875 @1o,2 4cf 3y8 0 m3d @9,2 6ny8oxnf @1i,2 6kvht8an @3,1 1 1 3k 0 165p 13i8 2 1boknezt @x,1 1 3 3k 2 3dihsbi3 @2u,2 15sf 13i8 1 1 74 1 3 74 2 \
1p5394f5 @1i,1 1 5 74 1 7 74 0 8i7 7wg 0 16w9 @l,2 5 3k 1 7 3k 1 9 74 1 b 74 1 d 74 1 f 74 0 179j 13i8 0 17mt @o,2 9 3k 1 b 3k 1 d 3k 1 f 3k 0 mgn jr4 1 \
3 g 1 5 w 1 9 1s 1 b @3o,3 w 1 d 1s 1 f 1s 1 h 3k 1 j 3k 1 l 3k 1 n 3k 0 1 2 3 4 5 6 7 8 9 -15a6fe gp -15a6mj 37 @5,2 -2k @5,1 3b 8 9 -172sju -1t -172sqz \
3d @5,2 -2p @5,1 3f a 7 8 -13hkp9 a -15a6tp r 8 b -15a6to 1q -15a70t 1q @5,2 -z @5,1 1r 7 8 c -13hl3i -1n -13hlan 1p @5,2 -w @5,1 1q 8 c -15a77y 3 @6,1 \
1r @5,2 -z -15a7f3 1s 6 7 d @1d,2 -dp @1o,1 3c @5,2 -2n @1n,2 @b,3 -1v @6,1 3g 9 -18veoa -2r @5,1 3h a 7 d @1j,2 d @1j,1 1p @5,2 -y @1o,2 @b,3 -2 @6,1 1s \
b -172sy4 -10 @5,2 7 d @1u,2 -1l @1u,2 @1o,2 -x @1t,2 d @6,2 1 @1u,2 @1z,4 1t 5 6 e 8 @1k,2 -ca @1k,1 3j @5,2 -2u -18vevf 3k 8 9 -1ao0sq -1y @6,1 3o @5,2 \
-30 @5,1 3q a e 8 @1k,2 f -172t59 1t @5,2 -12 @5,1 1u 8 b -18vf2k -1 @6,1 1v @5,2 -14 -18vf9p 1w e @3o,3 -1l @1k,2 c -172tce -11 @5,1 1u 8 @6,2 3 -172tjj \
1w @5,2 -14 @5,1 1x 6 e d @1u,2 -er @1j,1 3m @5,2 -2y @1t,2 d @1u,2 -22 -1ao0zv 3r @5,2 -32 @5,1 3s a e d @1u,2 i @1o,3 @5,1 -13 @1z,2 d -18vf2l -2 @2,1 \
r e d @1d,2 e @1o,1 1v @5,2 -12 @1i,1 1v @b,3 1 @1o,2 c -18vfgu -15 @5,1 1y 4 f 6 7 g @5j,2 -jf @3u,1 3e 9 -17474a @7c,2 3g g @21,2 @3u,2 @45,3 -2w @2b,2 \
a 7 g @5j,2 g @5p,2 @5,2 @5j,3 g @21,2 -3 @45,7 7 g @3u,2 -1j @5p,1 @5j,5 1s @b,3 0 @45,4 -10 @45,2 6 7 h @1u,2 -e8 @7d,2 9 -175loq -2t -1747bf 3j h 9 \
-18wt8q -22 @1u,1 3n @5,2 @45,3 a 7 h @1j,2 j @7i,5 @1t,2 @b,3 -5 @1u,2 @5t,2 @45,2 1w 7 h @1o,2 -1i @1o,3 @5,1 @1o,3 h @1u,2 -3 @5t,4 -13 @5,2 f 6 e g \
@5e,2 -cu @1k,1 3p @5,2 -31 @7i,2 @b,3 -24 @5p,1 3t 9 -1cgmx6 -35 @5,1 3v a e g @1k,2 m @7i,7 g @5s,1 -4 -1ao171 r e g @1e,2 h @1j,6 1x g @5p,2 -1 \
-18vfnz 1y @5,2 -16 @5,1 20 6 e h @1i,2 -fa @7c,3 -1apfd6 -33 @1n,2 h @1o,2 -27 @6,1 3w @5,2 -38 -1cgn4b 3x a e h @1i,1 p @7c,2 h @1l,1 1s @1n,3 h @17,2 \
k @71,2 @76,3 @1c,1 1z @b,3 -3 @1i,2 @5,2 -18 @5,1 22 3 i 5 6 j @b1,3 -gc @8x,2 @1f,2 -34 @5,1 3u 8 @6,2 -24 @1l,2 @5,2 -3a @5,1 3z a j 8 @1o,1 m @1l,2 \
@2,1 1x j 8 @17,2 18 @1n,4 @2z,2 1z @b,3 2 @1i,2 c -1ao1la -1a @5,2 6 j d @14,2 -ft @4n,2 @5,2 -37 @19,1 3w d 9 -1e991m -27 @6,1 40 @5,2 -3c @5,1 41 a j \
d @1g,1 q @1k,2 -1cgnbh 1w j d @19,2 1b @2w,4 -17 @5,1 21 d @1f,2 -1 -1ao1sf 23 -1ao1lb -1a 5 6 k 8 @12,2 -bv @12,1 43 @5,2 -3f -1e998r 44 8 9 -1g1v62 \
-2b @6,1 48 @5,2 -3k @5,1 49 a k @1d,1 t -1e99fx 2s k 8 @z,1 1f @2,1 s -1cgnpr 26 6 k @29,3 -e1 @m,1 45 @r,2 -3h @5,1 46 d @6,2 -2d -1g1vd7 4a @5,2 -3n \
@5,1 4c @12,3 x @12,3 @x,1 1i -1e99u7 2y i f 6 j g @3g,2 -j1 @23,1 3y @4u,5 g @1c,2 -2a @2e,7 a j @3i,1 s @13,1 2o j g @37,2 1e @4r,6 23 g @2c,1 -2 @1f,1 \
s 6 j h @v,2 -e8 @4l,6 42 @b,3 -2e @2i,2 @2c,2 -3i @5,1 47 a j @19,1 w @2c,1 2n j h @16,2 1i @4i,3 -1b @15,1 21 f 6 k g @q,2 -bm @49,7 @b,3 -2h @3d,1 4e \
9 -1huhai -3q @5,1 4f a -1g1vkd 10 @3f,2 4d @3f,2 6 k h @l,2 -ej @g,1 4b @43,5 h @r,2 -2k @6,1 4g @5,2 -3t @5,1 4i @w,2 14 k @u,1 4h @w,2 2 3 l 4 5 m 7 8 \
n -11ozdc -kn o -11ozkh 1p @2,1 1e n -13hlhs -29 @8,2 1q @2,1 1d 8 @9,2 -17 p @7,1 1r -13hlox 1f @8,2 -2c p @6,1 1s @8,2 7 8 q o -zwdn6 -3d -11ozrm 1f o \
-zwdub a -11ozyr 1g q o @9,1 -2a @b,4 c @b,2 8 q p @a,1 -18 -13hlw2 1h p @a,1 b @2,1 1i @b,3 -2e @b,1 1g @b,2 d @2,1 1h m 7 d @1m,2 -8q @23,2 @1u,2 1d \
@2b,5 @8,2 1e @h,3 -1a @23,2 1t @2b,3 -15a7m8 -2e @8,2 1u @2b,3 d @20,3 -3c @20,3 @1d,3 @2b,4 -2b @2,1 1e @b,2 e @b,2 d q p @1y,1 -1a @20,4 e -13hm37 1h \
@b,3 -2f @b,3 @9,1 f @2,1 1i 5 m e 8 @1n,2 -6r r @1v,3 1g @8,2 -2f -15a7td 1u @e,3 6 @6,1 1w n -172tqo -12 @5,1 1x e 8 q r @13,1 -1y @2,1 1i r @13,1 d \
@2,1 1j @b,3 -2i @42,2 @b,2 @1r,2 1j 8 q s -15a80i -1a @2,1 1j s @c,2 -15a87n 1l q @8,1 -2m @8,2 1y @8,1 1k m e d @1l,2 -9d @1g,1 1v @5,2 -11 @1q,2 d \
@1r,2 4 -172txt 1y @5,2 -14 @5,1 1z e d @1l,3 -1w @11,1 @1l,3 @31,2 @1w,4 -2j @b,4 h @1c,1 1j d @1l,2 -1e s @7,1 20 @1l,2 q -172u4y -2o @5,1 21 4 5 t 7 8 \
u o v -zwe1g -a1 @2,1 h @5,2 11 w @3,1 g @2,1 r o v x -zwe8l -z -y3sba @5,3 -e -zwefq v @6,3 7 @6,2 @b,5 u o y @s,1 -3n @12,2 @5,2 10 @5,2 o y @j,2 -8 \
@o,6 w @b,3 6 @6,2 @5,2 -f @5,2 8 u p v -11p05w -2k @2,1 h @5,2 12 @5,2 p @v,3 @10,2 @p,5 x v x -11p0d1 @10,2 x @5,2 -f -11p0k6 x u p y @s,1 -3u @u,2 \
@5,2 @z,4 @1o,3 -7 @o,5 @5,2 y @z,3 @u,2 @5,2 -g @5,1 y 7 8 z o v 10 11 -y3sif -5b @2,1 9 @5,2 j @5,2 10 12 @4,1 -j @6,2 @5,2 @b,3 v w @i,2 2 @2,1 8 11 \
-zwemv k @2,1 9 w 12 @4,1 -k @6,2 @5,2 @b,2 8 o v 13 -y3spk -1d -y3swp @5,3 -d @5,2 @6,3 9 @6,1 w @5,2 -e @5,2 z o y 10 14 @1a,1 -3q @1c,2 @5,2 k @5,2 10 \
15 @1z,4 15 @1a,1 j @1h,2 y w 14 @5,1 2 @7,2 @5,2 @c,3 w @i,2 -j @1u,2 @1y,2 o y @1g,2 -14 @1l,7 y 13 -zweu0 8 @b,3 @5,1 @b,2 x 8 z p v 16 @34,2 -2l @z,4 \
16 @31,2 -b @1d,2 @8,2 v 17 @4,1 b @2,1 u @5,2 -c @2,1 t p v @12,2 -14 -zwf15 x @5,2 -f @5,2 @b,3 9 @b,7 z p y 16 @t,1 -3w @v,2 @5,2 @1d,2 s y @16,2 c \
@b,2 @1b,3 -11p0rb u p @2i,3 @1b,5 -e @5,2 @2t,4 @6,1 @5,3 -g @5,2 t 7 d u o 18 @9k,1 -al @9m,2 18 @7q,1 10 @7s,2 o 18 @7s,4 @9r,6 @b,3 @9r,7 x u o 19 \
@x,1 -3q @u,2 19 @z,3 i o 19 @z,4 @o,3 @z,3 19 @8m,2 5 @92,7 d u p @1u,2 -2p @10,2 @5,2 @9r,4 18 @k,2 -6 @af,7 @b,3 @9r,8 u p @1u,2 -3v @u,2 -13hmac 12 p \
@1l,3 b @g,2 @l,5 19 -11p0d2 5 @2,1 i 7 d z o 18 10 1a @85,1 -4d @6d,2 1a @7v,4 10 1b @7v,3 9 @5,2 @b,3 18 w @i,2 1 @70,4 w @5u,3 t o 18 @87,2 -13 @81,6 \
w @b,2 @6,1 7 @5u,7 z o 19 10 1c @u,1 -3t @13,2 @5,2 @1q,4 1d @1q,3 a @2,1 i 19 @1f,2 @8e,2 s @5,2 -a @5,2 o 19 @14,2 -12 @1k,5 @19,2 @b,3 @1k,5 @8e,2 y \
d z p 18 @8a,2 -2q @8f,6 t 18 17 @88,1 b @8a,2 @5,2 @8f,4 @2l,3 -13 @2l,7 @b,3 @8f,7 z z p 19 @16,2 -3z @v,1 s 16 @3,1 -a @2,1 t 19 @1b,4 t @5,2 -b @5,2 \
p @2n,4 @10,4 @2c,3 @b,2 -11p0yg @2n,2 y @5,2 -g -11p15l z 5 t e 8 u r @id,2 -8h @2,1 g @6t,1 14 r @i4,3 @6t,2 @7e,6 v @6r,1 6 @6t,2 u r @i4,2 -31 @o,1 \
@7j,2 13 r y @d,1 c @2,1 h @5,2 15 -13hmhi h 8 u s @g,1 -1r @2,1 1m s v @b,1 c @d,2 @2,1 17 @e,3 -2o -15a8es 1m s @9,1 d @2,1 1n e 8 z r v 1e @3h,3 u 1e \
@4h,3 t v 1f @4,1 d @b,2 @5,2 -d @5,2 r @e7,3 @4s,2 @cw,6 v @3c,2 @ei,2 z @5,2 -h @3h,2 z r y @16,2 -43 @1b,6 u y @16,2 c @6,2 @a,2 r @13,3 -9 @x,5 @5,2 \
@4k,3 8 @13,1 10 @18,5 8 z s v @t,1 -2r @2,1 i -13hmvr 17 s @1u,3 a @m,2 -11p0yh -i v @3,1 19 @2,1 j z s y @l,1 -3a @l,1 @n,2 18 s y @d,1 b @2,1 i \
-13hn2x 19 t e d u r @44,1 -9y @2,1 1k r 18 @4v,1 d @50,2 @47,1 15 @e,3 -2l @2,1 1l r 19 @4j,3 i @2,1 14 d @4x,3 -1d @4x,1 1n @4x,2 e @4x,2 u s @9,1 -2p \
@58,4 f -15a8ly 1o e d z r 18 @3s,2 @58,7 u 18 @3w,3 i r 18 @2x,2 -8 @3e,2 @3j,4 10 18 @2j,1 7 @30,3 r 19 @m,1 -36 @2,1 j @30,1 15 r @8y,3 b @3n,3 -h \
@3l,2 17 @n,2 d z s @j,1 -1w @2,1 1q s @a,1 c @3i,1 1r @b,3 -2s @b,3 @9,1 @b,2 1s l 4 f m 7 g @zv,2 -ne o @11y,3 @12n,3 -2b @8,2 @zv,2 1d g @wd,2 -1d \
@wi,4 -10 @5,2 7 g @zv,3 -1t @vy,1 @106,3 @zv,3 q o @9,1 -2c @b,4 g @w9,1 1g g @zv,3 -1e @zv,4 @c,2 1i @b,3 -2h @wl,1 @b,3 h @b,2 m 7 h @1j,2 -93 @1x,2 \
1x @12h,3 @120,2 @zu,2 @e,3 -4 @6,2 @105,4 20 7 h @1r,3 -1s @1r,3 @1f,3 @22,6 1e @b,2 i @b,2 h @1r,3 -1h @1r,4 i @y7,1 1i @yk,2 -2i @8,2 1z @8,2 f m e g \
@1h,2 -79 @1m,4 -13 @100,2 @b,3 2 @101,2 n -18vfv4 -15 @5,1 20 e g @z,2 -1t @zs,2 @zj,2 1j @11c,3 r @zk,2 @8,2 g @zs,2 -1i @6,1 23 @5,2 -15 -172uc3 24 m \
e h @16,2 -88 @11,2 @5,2 @16,2 22 h @1c,2 -3 @6,2 @5,2 -18 -18vg29 26 e h @19,2 -1s @10,1 22 @10,2 -14 @15,2 h @6,2 -2 @16,1 25 @5,2 -16 @5,1 26 4 f t 7 \
g u o 1g @fy,1 -a3 @nh,2 @5,2 @pg,4 1g @pb,2 @og,2 @pg,6 1g @pg,3 @h2,4 @z6,4 o 1h @s,1 -3s @u,2 @5,2 z @z,3 1h @j,2 -5 @pf,7 @b,3 4 @z,6 y g u p @1u,2 \
-2t @v,2 @c6,1 11 p @1l,3 d @h,2 @d0,1 -g 1g @3,1 13 @cr,2 u p @i,1 -2z @2,1 1j p 1h @dh,3 j @e,1 12 7 g z o 1g 10 @ho,1 -3u @nc,2 @5,2 @nh,3 1g @nn,2 \
@ny,2 t @ns,3 @ll,2 o 1g @l5,4 @mg,6 @b,3 6 @lg,7 z o 1h @16,2 -3v @1b,4 -9 @5,2 1h w @14,1 9 @j5,2 @5,2 @1b,4 1h @v,2 -11 @10,7 @b,3 5 @b,6 z g z p 1g \
@nn,2 -2u @11,2 @ns,5 1g @nn,2 a @j0,3 -b p @29,3 -8 @ne,4 @19,3 @b,2 @6,1 6 @j0,6 10 z p 1h @13,2 -42 @18,7 1h @17,3 j p 1h @p,2 -7 @gb,4 @oj,3 @b,3 \
@15,2 z @fh,1 -g t 7 h u o 1i @61,1 -9y @63,2 @5,2 z @5m,1 i o 1i @73,3 @vm,4 @6s,3 1i @5v,1 2 @5x,2 u o 1j @o,1 -2w @6w,3 z o 1j @l,2 e @6w,3 -f 1j @3,1 \
10 @n,2 h @6x,3 -1y @6x,3 @10,2 f @k0,3 12 @e,3 -2h @2,1 1i p @9,1 g @2,1 1l 7 h z o 1i @78,3 @5h,2 10 @3,1 -9 @5,2 1i @5s,2 @3e,2 s @5,2 @b,3 o 1i @4o,2 \
-10 @5x,7 @b,2 @3j,1 @5x,4 @4z,3 z @2i,3 @16,2 -3y @4j,2 @1b,5 1j @78,4 s @a,2 o 1j @13,2 -7 @x,4 @8g,2 y @b,2 @6,1 4 @52,4 -f @5,2 h z p 1i @t,1 -2y \
@5m,2 1i @ke,1 13 @2,1 j p @1x,3 -6 @5r,6 10 1i @5m,1 4 @2,1 k z p 1j @r,1 -34 @2,1 k @q,1 12 p 1j @d,1 e @f,2 @2,1 14 f t e g @op,3 -7i @p3,3 @nz,2 @2,1 \
1m @b,3 -2m @oa,1 1l @b,5 g u @9,1 -1f @oj,2 22 @oj,2 @8,2 -2r @5,1 23 e g z r 1g @1l,1 -2a @2b,2 @np,3 1g @n5,2 @nh,2 @mw,1 17 z r @c,1 -2p @2,1 1o r 1h \
@c,1 d @21,2 @e,1 16 g @nm,3 -1f @nm,4 d @nm,2 @b,3 -2u -15a907 @b,3 f @b,2 t e h u r @1t,1 -aa @2c,4 g @1y,1 1m @23,2 -2n @8,2 @2b,2 1m h @9,2 -1i @6,1 \
24 u -172uj8 -14 @5,1 @ih,3 @20,3 @2g,2 1o r @18,1 e @2,1 1q @2b,7 @1l,3 1q h z @1u,1 -1j -15a97d 26 @5,2 -13 @5,1 27 3 l i 5 m j 8 @k3,2 -i3 @k8,4 -16 \
@5,2 8 @k3,2 5 @k3,1 23 @5,2 -19 @5,1 24 j 8 @js,2 -1y @lg,2 @l8,3 @kd,2 @b,3 8 @le,2 @5,2 -18 @kd,2 m j d @v,2 -8i @16,1 21 @5,2 -17 @ld,2 @b,3 3 @16,2 \
@5,2 -1a @5,1 25 j d @v,2 -1v @v,1 @mj,3 @10,3 d q -18vg9e 5 @6,1 27 @5,2 -1b -18vggj 28 5 m k 8 n -1ao1zk -5y @w,2 @5,2 -1c @5,1 27 -1cgo41 5 k 8 @n,2 \
17 @n,2 @5,2 -1c @5,1 29 8 -1ao2dv @2,2 w m k d -1ao1zl -6y @2,1 u @q,1 2b k @1i,3 1c @l,1 2a @5,2 -1f @5,1 2d @n,1 5 i 5 t j 8 u 1k @5p,1 -7i @2,1 1o 1k \
@x5,2 @5p,1 1p @5z,2 -2t 1k @6,1 @68,2 1q 8 @63,2 -1e @63,2 @5,2 -18 -172uqe 27 j 8 z 1k @5v,1 -2d @2,1 1r 1k @vf,3 1t @b,3 -2w @5u,1 @b,3 @84,2 1t 8 \
@63,2 -1d @63,2 @5,2 -17 @5,1 29 t j d @1l,2 -91 @9w,2 @1c,2 -15 @5,1 25 d @6,2 9 @1i,1 28 @5,2 -19 @5,1 29 j d @v,2 -2c @19,2 25 @2,1 1u @8,2 -2z @18,2 \
@e,3 e @19,2 z -172v4n -18 @5,1 2b 5 t k @2r,3 -68 @z,1 2a @5,2 -1c @5,1 2b 8 -18vgnq d @2,1 y k 8 @q,2 1 @q,1 2c @5,2 -1c @5,1 2d 8 -172v4p i @2,1 11 t \
k d u -18vgno -7k @u,1 2c @5,2 -1d @5,1 2d @w,1 a k d @r,2 13 -172vbt 2f @5,2 -1d @5,1 2g -18vh95 e l i f m j g @7n,2 -m0 @93,7 g @6x,2 1 @th,2 @72,3 \
-1ao26p 27 j @um,3 -1t @t6,2 @6a,2 -19 @7x,2 g @6,2 1 @6l,4 @7b,2 2b m j @um,3 -8x @82,4 @93,2 28 h @7f,1 -4 @2,1 v j h @p,2 k @10,1 @85,3 -1a @z,2 @b,3 \
-2 @6,1 2c @7l,1 -1e f m k @84,1 -45 @2,1 35 k g @b,1 1g @2,1 x -1cgoib 2g @e,3 -6a -1e9a8h 36 k @b,1 1m @b,1 3e i f t j g @4v,2 -7d @7r,4 -16 @7r,2 @b,3 \
6 @5b,3 @4c,1 -1a @5b,2 j g @61,2 -2b @7f,4 -15 @66,2 g @4g,2 a @5c,2 @5,2 -1a @4l,1 2e t j h @10,2 -9f @7f,4 @92,2 29 h @16,2 4 @5i,3 -1c j @ev,3 3 @x,1 \
2a @x,2 @8n,2 2c h @6,2 8 @5t,2 @6h,1 -1c f t k g @q,1 -4c @2,1 10 -1ao2s6 2n k g @e,1 18 @64,1 13 @2,1 2u t k @c,1 -6r @2,1 3n k @9,1 1d @2,1 3z 1 2 1l \
4 1m 6 7 1n @2nb,2 -1cq @2nb,1 3k 9 -177096 -2w -175lvv 3n 1n 9 -18y7t6 -25 -18wtfv 3q @5,2 -32 @5,1 3s a 7 1n @2n5,2 l @2n5,3 -1747ik @2p4,3 1n @2lm,2 \
-6 @2lm,2 @5,2 -15 @5,1 1x 7 1n @2lh,2 -1g @2rg,4 -11 @2ih,2 @b,3 -8 @2rg,4 @2lx,2 20 6 7 1o @1u,2 -ew @1u,1 3o 9 -178etm -30 -1770gb 3q 1o 9 -18zmdm -28 \
-18y80b 3t @5,2 -34 @5,1 3u a 7 1o @1u,2 o -1747pp 1y b -175m30 -13 @5,1 1z 1o -18wtn1 -e @2,1 t 7 1o @1i,2 n @1d,1 1z c -1747wu @2t9,2 @h,2 @1o,2 -d \
@2ir,2 @2m3,4 22 1m 6 e 1n @2nb,2 -dp @2ll,2 9 -1aqtxm -36 -1apfkb 3w 1n 9 -1ci1hm -2b @2gr,2 @5,2 -3b @2k6,3 e 1n @2gm,2 @2k6,3 1r e 1n @15,2 1f @2ll,2 \
@2lq,4 23 1n @2fo,2 -8 @2gz,4 -19 @2ft,1 24 6 e 1o @1f,2 -fv @1f,1 3x 9 -1as8i2 -39 -1aqu4r 3z 1o 9 -1cjg22 -2e -1ci1or 41 @5,2 -3d @5,1 43 a e 1o @1i,1 \
v -1apfrh @2i8,2 1r e @2u,3 1l @1f,2 @19,2 @2lq,2 25 1o @2h3,1 -f @2,1 x 4 1p 6 7 1q @4p,2 -ij @4p,1 3t 9 -179te2 -33 -178f0r 3y 1q 9 -1910y2 -2h -18zmkr \
3v @5,2 -37 @5,1 41 a 7 1q -175m31 v -1770nh w 1q -18y87h 1h @2,1 w 7 1q @4j,2 q -17483z 20 c -175mha -12 @5,1 21 1q @1u,2 -h @1u,3 -18wu1a @4o,2 24 6 7 \
1r @1i,2 -fq @1i,1 3z 9 -17b7yi -35 -179tl7 40 1r 9 -192fii -2r -191157 44 @5,2 -3a @5,1 45 a 7 1r @1l,1 y -178f7x w -18zmrx 1c 7 1r @1f,2 1u -175mof 22 \
c -17711q -13 @5,2 1r @1f,2 -j -18wu8f 24 -18y8lr -16 1p 6 e 1q @4g,2 -co @4g,2 9 -1atn2i -3b -1as8p7 44 1q 9 -1ckumi -2k -1cjg97 45 @5,2 -3g @5,1 47 a e \
-1aqubx x -1ci1vx 2i e 1q @4d,2 1w @5m,1 25 @4a,1 -18 @2kk,1 @7a,3 1r @10,2 -dk @10,1 49 9 -1av1my -3f -1atn9n 49 1r 9 -1cm96y -2w @10,1 4d @5,2 -3k \
-1ckutn 4e @15,3 10 -1cjggd 2h e 1r -1apg5r 21 @2,1 y -1ci2a7 1l 1l i 1m 6 j 1n @2ne,2 -ez @2me,1 43 9 -1eanm2 @2op,2 45 1n @2mj,3 @2mu,6 4a @2np,3 z \
@2np,3 1n @25,1 1l @25,1 t @2,1 20 6 j 1o @x,2 -dy @2og,3 -1ec26i -3i -1eant7 48 1o 9 -1g39qi @2mp,2 4b @5,2 @2r3,4 j @10,1 13 @2,1 2m j @x,1 1q @2ms,1 \
2s 1m 6 k 1n @2n9,2 -c5 @k,1 4d @2oa,4 4g @b,3 -2o -1huhhn 4j @5,2 -3w @5,1 4l @2np,2 17 -1g1vyn 4l 6 k 1o @d,2 -c4 @o,1 4h 9 -1hvvuy -3t @i,1 4i 1o 9 \
-1jn3ey -2r @6,1 4m -1jn3ez -3z a -1huhot 5z @q,1 4o i 1p 6 j 1q @2g,2 -h2 @2g,1 49 9 -1edgqy -3l @5,1 4b 1q 9 -1g4oay -2n @2q6,3 @5,1 -3r -1g39xn 4g \
@1l,2 16 @2i,2 4k @2i,1 2r 6 j 1r @r,2 -ej -1ec2dn 4f @5,2 -3p @5,1 4j 1r @r,2 -2z @r,1 4k 9 -1g62ve -3v -1g4oi3 4o @2q6,3 @t,1 4k 1p 6 k 1q @2d,2 -a0 \
@27,1 4k @5,2 @30,2 4m -1johzf -2v @2c,2 6t @2c,1 4s 6 k 1r -1hxaff -co @2,1 o -1jpwjv 1q @e,2 70 -1hui33 4w 2 1l l 4 1m m 7 1n @1lw,2 -h8 @1ka,1 1y \
@1ny,4 1y 1n @yr,2 -8 @xl,3 @1kl,3 21 7 1n @1lw,3 -1q @1iw,1 @1lw,6 @b,3 -2d @b,4 k @yx,1 1g 1n @1jg,2 -1k p @2kg,3 @1m4,3 -2j @zg,2 m 7 1o @1a,2 -7u \
@1l,1 1z @5,2 -11 @10b,2 @b,3 -a @1kj,3 @2m6,3 23 7 1o @v,2 -1q @1c,2 @1mz,2 1g @8,2 -2f o @1m0,3 1g 1o @re,2 -1n @1l0,4 -12 @zm,2 1m m e @2x,3 -6d @12,2 \
@r9,2 @11t,2 24 1n @6,2 -8 @sf,3 @sq,3 27 e 1n @w,2 -1q @11i,4 @1n1,2 25 @b,3 -5 @10i,4 -17 @rq,2 m e 1o @v,2 -8j @sf,3 @11t,2 @15,2 1o @sl,2 -b @sl,2 \
@sq,4 29 e @2c,3 -1p @tq,3 @1n1,3 27 1o @16,2 -8 @10w,2 @u1,3 @tq,2 4 1m t 7 1n u o @18t,1 -a5 @2,1 1h o 1s @1dt,2 @1e6,2 1s @10f,1 10 @2,1 j @h,3 -2x \
@h,3 1t @1dx,3 k @2,1 z 1n @1eb,3 -1i @zc,1 1j @1eb,2 @1z0,2 1k u p @9,1 -2j @b,4 i @tb,1 1l 7 1n z o 1s @1d6,2 -3t @1em,4 -8 @5,2 1s @1da,3 j o 1s \
@1hz,7 @1cx,2 10 @b,3 3 @1hz,3 -f z o 1t @p,1 -31 @1cb,2 1t @11u,1 11 @2,1 k o 1t @1d4,7 @w,3 1t @r,1 2 @1ao,2 1n z p @m,1 -22 @2,1 1m p 1s @b,1 f @1b1,3 \
14 @e,3 -2m @2,1 1n p @194,3 1o @po,3 @3r,3 -9q @1hn,2 o @3c,3 1j @b,3 -2f @3c,1 1h @b,2 @1i9,2 1j @1d4,3 -1l @3l,2 @14t,2 1l @8,2 -2l @13g,2 7 1o z o 1u \
@2m,1 -27 @2j,2 @2n,2 o 1u @1x,5 12 z o @c,1 -2i @2,1 1l o 1v @c,1 g @2,1 l @e,1 11 1o @2c,3 -1l @2c,4 g @2,1 1p @b,3 -2n @wn,1 1m @b,2 @252,2 1p 1m t e \
1n @1t,2 -82 @159,3 @5,1 -12 @1cy,2 1n @xp,2 1 @z0,2 @z5,4 28 e 1n @1ct,3 -28 @12,1 @1ct,3 @1d,2 1q @xx,2 -2r @5,1 26 1n @6,2 4 @15c,3 @zb,3 2a t e 1o \
@11,2 -8v @16l,2 @5,2 -13 @1b,2 @b,3 -3 @z6,2 @1h,4 2a e 1o @v,2 -28 @10b,4 -12 @5,1 28 1o @z3,2 2 @16i,2 @5,2 -16 @10g,2 l 4 1p m 7 1q @cf,2 -na @fc,4 \
@dx,2 22 1q @ba,2 -e @cl,2 @1zx,3 @bk,2 7 1q @dp,2 -1p @1e8,4 -10 @1yg,2 1q @6,2 -a @cq,4 -13 @1e8,3 7 1r n -1748b4 -84 @dq,3 @5,1 -12 -1748i9 24 1r \
@16,2 -h @dq,3 -18wufk -16 @dq,2 7 1r @v,2 -1o @1e8,4 -11 @10,2 1r @ca,2 -e @dq,4 -14 @5,2 1p m e @2c,3 -6v @w,2 @dg,2 @20s,2 28 1q @164,1 -f @2,1 z e 1q \
@q,2 o @166,4 -17 @df,2 @b,3 -b @166,3 -1b m e 1r @x,2 -6h @x,1 2a @u,1 -19 @15z,1 1q e @1r,3 1t @17w,4 -18 @e6,2 @q,1 -e 4 1p t 7 1q u o @78,1 -6r @2,1 \
@a0,3 j @61,1 1j @7i,2 -2g @8,2 21 @8,1 1k 1q @9,2 -1p @1kp,4 -10 @6k,2 7 1q @9d,3 @9t,2 1l o @7e,1 h @2,1 @dv,3 @9,1 -2j @b,4 @8y,2 1n @7x,3 -1p @6b,1 \
25 @5,2 -z @1ku,2 t 7 1r @1c,2 -8d @1g1,2 @1c,2 -y @1h,2 1r @6,2 -9 @98,4 -12 @98,2 7 1r @v,2 -26 @19,2 24 @1k,3 @8,1 -2k @18,2 @e,3 -5 @80,2 @5,2 -11 \
@95,2 1p t e 1q @z,2 -6z @186,4 -14 @90,2 1q @186,2 -6 @1dt,2 @17e,1 -18 e @2c,3 5 @186,4 @1n1,2 2b 1q @6,2 -2 @199,2 @17s,1 -18 t e @29,3 -6u @1ab,4 -15 \
@1ab,2 1r @10,1 -9 @2,1 15 e 1r @r,2 9 @1a5,4 -15 @w,2 @189,1 -6 1l l i 1m m j 1n @68,2 -h6 @68,3 -1c @68,1 20 j 1n @63,2 1n @68,4 @1m7,2 @6y,2 -6 m j 1o \
@l,1 -5v @2,1 y @n,1",
  "1z j 1o @d,1 1s @2,1 10 @2,1 25 1m m @1d4,1 -3p @1d1,1 4y @5,2 -38 -1e9amr 58 i 1m t j @e1,3 -3t @2f,2 @2k,2 @1ja,2 @3j,2 0 j 1n @2c,2 19 @2h,4 -19 \
@1bj,2 @2h,1 4 t j 1o @j,1 -66 @2,1 13 @1b4,1 2c j 1o @3q,1 1d @2,1 16 @h,1 2j 1m t @c,1 -3o -1ao3dl 57 t -1cgowm -31 @5,1 5d l i 1p m j @2d,1 -jv @2,1 2y \
j @2a,1 1w @26,1 37 @b,3 -63 @29,1 2y j @9,1 21 @b,2 1p m -1g1wcx -4b @2i,1 5h @5,2 -3j @5,1 5n i 1p t j @1r,1 -3p @1f,1 3g j @1m,1 1i @2,1 3q @1n,2 -6f \
@1i,1 54 1p @1o,2 -c @6,1 5k @5,2 -3a -1cgpi1 5t"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block037
