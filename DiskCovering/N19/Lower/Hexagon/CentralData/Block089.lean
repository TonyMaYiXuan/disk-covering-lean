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

/-! Deterministic central-range partition subtree with 2704 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block089
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (3 / 8), (3 / 4)], ![(87 / 128), (1 / 2), (803571428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8322, String.intercalate " " [
  "1y 1 7 g 0 367 4xs 1 d w 2 1zdbmqmh 2jvmu3nk 0 65r 9vk 1 p 1s 2 4vck757f 6dp3394w 0 2i1 3y8 2 9trv9zrl cre66i9s 2 2ir0z9yh 36ujjmkg 2 18zo4ob5 \
1lf9rta8 2 a62ust6n @9,1 1 r 1s 1 1h 3k 1 1j 3k 0 6j1 9vk 0 cvf jr4 1 1d 3k 2 9nmdil23 @l,2 1f 3k 0 d8p jr4 0 qo1 13i8 0 qar 13i8 2 9vb8pufz @19,2 \
50qd8mkr @1i,2 56p 7wg 1 2x 74 1 2z 74 1 31 74 1 33 74 2 1x7stch5 @29,1 2 17n7vayt @1r,2 9s8hu537 @r,1 0 pk7 @x,2 zu75r6h 19xtf1ts 2 21iug4rt @f,1 1 f w \
1 t 1s 1 1l 3k 1 1n 3k 0 p6x @1l,2 c4v jr4 1 v 1s 1 1p 3k 1 1r 3k 1 3h 74 1 3j 74 1 37 74 1 35 74 1 39 74 1 3b 74 2 2epo75xh @3i,1 0 1hip 270g 2 9pxfod2n \
@2i,2 zatgen5 @1o,2 18bfzzmz @20,2 4y1gpvw3 @2o,2 1h5f @f,2 9z5obh4x @f,2 a0p1rbtb @3,2 20g31fp5 @2i,2 a4jhcyi9 @3l,2 3d 74 1 3f 74 0 ak1 fsw 0 1gev 270g \
0 1g1l @r,2 19nw9czb @10,2 53f9rd9f @10,1 2 2k3h8nat @1i,2 1 2 3 4 5 6 -3x8r8 148 -3vvdn 1d 6 -3ynbo p -3x9y3 1e 5 6 7 -3vu6s -a -5n1qs 1n 8 7 -3ugt3 -7 \
-5lod3 1o 7 -3uhej -z -5loyj 1p 6 7 @t,1 -1r -5ogb8 @h,3 -3vvdj -6 -5n2xj 1p 7 -3vvyz -z -5n3iz 1p 9 4 5 -3ui76 -6g -3vwrm 24 5 a 7 -3ui72 17 -5kb6m 1p 7 \
-3t482 -11 -5kbs2 1q @b,3 -8 -5lpr2 1p 7 -3uisi -11 -5lqci 1r 4 5 -3ujl5 -6n @2,1 25 5 b 7 -3t50l 19 -5kckl 1q 7 -3rr1l -13 -5iyll 1r b 7 -3ujl1 -8 @b,1 \
1s 7 -3t5m1 -14 -5kd61 1s 3 4 c @2u,2 -7t -3yoij 1g 6 -401w4 p @5,1 1i c 6 7 @c,1 -e d @2j,2 @2,1 13 8 7 -3x9xz -18 -5ohhz @2l,3 -y @2l,2 6 7 @r,1 -1s e \
-5puvo 1n @2,1 14 8 7 -3yoif -17 @k,3 -3xajf -y e @l,1 1q -5oi3f 15 9 4 c -3xbc2 -7r a -3ypwe 28 -3xbxe o c a 7 -3vwri i -5n4bi 1q 7 -3vxcy -11 d @31,2 \
@2,1 15 a 7 -3xbby -1c e @f,1 1r @2,1 15 @h,2 -26 e @f,1 1s -5n4wy 16 4 c b -3vy5h -7z -3vyqx m b -3xcpx 1m @5,1 o c @3f,3 k d @3g,2 -5lr51 15 7 -3uk6h \
-29 d @3j,1 1t @2,1 16 b 7 @t,1 -1d e @f,1 1t @2,1 16 @h,2 -2a e -5lrqh 1u @2,1 17 2 3 f 5 6 g h -5ln6c -bb @6s,1 12 h i -7cuq9 m -7cvbo t i -7e9ap 9 \
@5,2 8 g @71,1 -20 h -7bhcn 1p -7cvx3 13 g @74,1 -22 h -7bhy3 1r @2,1 13 6 g j @x,1 -2z i -5n1qp 12 -5n2c4 t j @x,2 -6 @12,5 -7e9w4 u 8 g @7m,1 -21 j \
@10,1 1q @2,1 14 g j @13,1 -23 @2,1 14 j @13,1 n -7cwij 14 5 6 k @20,3 -3x -7bgr8 u @5,2 @20,3 h i -942a9 -5 -92ob8 u i l @c,1 8 @8,1 w l @k,1 -1 @b,1 w \
8 k @2f,2 -2y @2,1 13 h -92own p l @6,1 14 @5,1 w k @2l,2 -30 @2,1 14 h -91axn p -92pi3 14 6 k j i m @2e,1 -36 @16,1 w @3o,2 -2 @2,1 w @b,3 -m @2,1 v \
@b,2 -1 @b,2 j @1r,3 -13 @1r,3 @c,2 -942vo w i l @l,1 -n -95gup @b,5 x 8 k j m @3e,1 -2z @1x,1 w @5,2 8 @2,1 w j @26,2 -8 @26,1 x l @b,2 @5,2 k @3r,2 -31 \
n -7cwih 14 -7bicb f j n -92pi1 a -92pwb f @5,2 q @5,2 9 f 5 a g @bv,1 -8d h -7a466 1s -7biqm 13 g @by,1 -25 h -7a4rm 1s @2,1 14 a g j @i,1 -1f @c4,1 14 \
j @i,1 o @2,1 @5c,3 @l,1 -26 @2,1 15 j -7bjc2 o @2,1 15 5 a k @13,2 -2b @2,1 14 h -91bq6 p @2,1 15 k @16,2 -27 @16,2 h -8zxr6 q -91cbm 15 a k @16,2 -1i m \
@3,1 15 @2,1 x j l @u,1 -8 @r,1 y l @9,1 8 @5,2 k j @u,1 -36 o -7bjc0 15 -7a55u e j @x,1 c o -91cbk 16 -91cpu e f 5 b g -5iy05 -8k -7a5k5 1s g @dy,1 -14 \
-7a65l 1u b g j @c,1 -a @al,1 15 j @f,1 o @2,1 16 g j @i,1 -2a @2,1 15 j @l,1 p @2,1 16 5 b k h -78qzp -2b @2,1 15 h -8zyjp q @2,1 16 k -78rl5 -2b -8zz55 \
1w b k @10,2 -c @10,2 j @h,2 -91d45 16 k j @i,2 @10,2 j @l,1 r @2,1 16 3 f c 6 g d i -5ogb5 -9v @ad,2 @5,2 b -5ogwk t d i -7fnv5 -7 p @c,1 u @ag,1 v i p \
@f,1 -m @b,1 w @b,2 -1 @b,2 8 g d @as,1 -2x @2,1 14 d p @c0,1 n @7a,2 p @9,1 9 -7eahj w g d @ay,1 -30 @fm,1 15 d @77,2 n -7cwwr e @5,2 r @5,2 6 g e @1r,2 \
-3i @1r,1 u i -5puvl @1w,2 u e @1o,3 -8 @1o,1 v p @a,1 -1 -7fogk w @1z,7 @b,3 x 8 g e @h8,1 -2z @2,1 15 e @1u,2 n @1u,2 @1z,4 x g @hj,2 -31 n -5n3ix 15 \
-5n3x7 f e n -7eb2x 8 -7ebh7 f n p @c,1 r @8,1 x p @f,1 -i @b,1 y c 6 k d @bj,3 -5j @2,1 w m @3k,1 @3m,2 w i m @1w,1 -n @b,6 x d @bj,3 -14 q @bk,2 @2,1 k \
@bm,2 -l q @bn,2 @2,1 l i l r @i,1 -19 @2,1 l r @i,1 c @k,3 r @y,1 -l @2,1 l r @l,1 c -95hg4 l 8 k d @c7,2 -3l @2,1 x m @2w,1 @cc,2 x d @c7,2 -8 q -943h3 \
x @2,1 l l r @9,1 -d @2,1 l r @9,1 d @b,2 k @5c,3 -3o @57,1 f n m @6,1 q @2,1 y m @9,1 -j @2,1 y d n l -7bhy1 -o @cs,1 y l @d4,1 -i @cv,1 x n l @l,1 -7 \
-9442h y l @l,1 @b,2 y 6 k e @3l,3 -4o s @3m,2 @5,1 k @3o,2 -l s @3p,2 @2r,2 @h,3 -18 t @61,2 @2,1 l m t @i,2 @64,1 l @5,2 c @k,2 e i l @10,2 -1r @j,2 s \
u -95gun c -95h1t h @5,2 4 @5,1 g l @19,2 -11 @p,2 s v -95hg2 c -9432s h @5,2 4 -95hn8 h i l @1i,2 -1q u -7fnv3 l -7fo29 g t u -96vf3 -4 @12,3 @5,1 @12,2 \
h @1r,3 -12 v -7e9w2 l -7ea38 h t @10,2 -5 @10,2 @5,2 5 @5,2 8 k e @56,2 -44 s @57,2 @5,1 l m t @4,1 -c @6,2 @5,2 c @5,2 e l @i,2 -u @7,2 s @5c,2 w \
-943h1 l -943o7 g @l,3 -s w -7eahh l -7eaon g t w -95i1h -3 @f,2 @5,2 5 @5,1 h k e @5u,3 -47 @5u,4 -i @2,1 x n m @9d,1 -6 @2,1 @65,6 e @5u,3 -o @5u,4 -j \
-944gr z @65,9 @b,1 y 9 f c a g d @is,1 -9l @2,1 15 d p @4,1 n @hm,2 @5,2 9 -7cxb2 x g d @iy,1 -34 @s7,2 d @hj,2 o -7bjqa e o -7cxwg s @5,2 a g e x @p,1 \
-1u @2,1 x x @sk,1 9 @2,1 x e @10,2 -9 @10,2 p @b,2 t @6,1 y @2,1 l g e o -5lqcg -3r -5lqqq d @5,2 t @5,1 e e o p @7,1 a @1c,1 y p -5kc6a -k @1f,1 y @b,3 \
-5 @b,3 @l,1 -k -7cyaq z c a k d @k7,2 -3u @2,1 y m @1b,1 8 @5,2 d @k7,2 -8 -92qam @kc,4 r @6,2 @2,1 m k @2u,3 -3t @2u,3 m @6,1 s @2,1 y @8,1 -j d o \
-92qw0 b @kj,1 f o l @e,2 @8,1 z l @f,1 -k @b,1 z a k e @1i,2 -2x s @49,2 @5,1 m m @34,2 -d @6,2 @5,2 d @5,2 e l @i,2 -v @7,2 s @1s,1 d @2,1 l l @n,6 y \
-944v0 d -92qhq g @5,2 7 @5,2 k @26,4 -4c @2,1 z m @1s,2 @3r,3 m @3p,1 @3r,3 m @3p,1 @b,2 z e @2f,3 -o @2f,1 10 @2f,2 -l -92raa 10 @b,3 -7 @b,4 -k @b,2 f \
c b g @xs,2 -9w @2,1 16 d p @4,1 @na,2 y @5,2 8 -7bk4l y g @y1,2 -38 @y1,2 d @nf,2 z -7bkpz 16 -7a6jt e b g e x @y6,1 -1t @o,1 x @5,2 a @2,1 y e @x,2 -a \
@x,2 p @b,2 t @6,2 @2,1 m g e z -5kd5z -3w -5kdk9 d z -5lrqf u @5,2 e z p @c,1 c @1c,1 y -7bl49 -l @8,3 v @8,2 p @i,1 -l @b,1 z c b k d m @2d,1 -3t @2f,2 \
m @18,1 9 @5,2 d l @4,1 -8 @ov,1 z @5,2 8 @5,1 10 k d z -7a65j -3d @2j,2 @5,2 u @5,1 d d z -91dpj d -8zzjd e @5,2 u -91e3t e b k e @16,2 -1x @2,1 z m \
@2m,2 9 @2m,2 @5,2 d @2,1 n e l @4,1 -w s @1d,2 @2,1 m l @f,2 -d @k,3 -92rol e @2,1 n k e z m @1m,1 -42 @2,1 10 m @1p,1 -m @2,1 10 z m @31,1 -5 @2,1 10 m \
@31,1 @b,3 e z l @l,1 -n @20,1 10 l @n,2 @23,1 11 @b,3 -6 @b,7 1 10 3 4 11 6 -41ggk -if -4032z 1j 6 -42v10 p -41hnf 1k 11 @16p,3 -i 12 -5puvo 1p i -5r9g1 \
15 -5pvh0 u @16s,3 -22 12 @pj,1 1q -5pw2f 16 7 -3yp3v -24 12 -5oi3f 1r @2,1 16 6 7 @15,1 -31 13 @r,2 1p -5ra1g v @5,2 b @5,2 8 7 -4032v -23 13 @u,1 1r \
-5ramv 17 7 -403ob -25 13 -5pwnv 1s @2,1 17 9 4 11 @17p,2 -80 -3yqhu p a -404gu 1m -4052a q 11 @17g,3 f 12 -5oivy 1s @2,1 17 7 -3xbxe -28 12 -5n4wy 1t o \
-5n4ww 17 -5n5b6 e a 7 @w,1 -1s 13 @i,1 1t 14 @6,1 18 @5,1 x 7 @15,1 -36 13 o -5ojhc 1u -5ojvm e @5,2 u @5,2 4 11 @184,2 -8n 15 -265rd p -3vyqx 1r b 15 \
-27jqd -3 -3yrad 1s 15 -27kbt -13 -3xdbd 1t 11 b 7 @l,1 -1b 12 -5n5ph 1t 14 -3vy5h 18 @5,1 x 7 12 @s,1 -39 @2,1 18 12 @9d,2 n -5ls4p d z -5n6av v @5,2 b \
7 13 @u,1 -1r @2,1 18 13 @u,2 n @u,1 y 14 @9,1 b @5,2 7 13 @x,1 -3b @1i,1 19 13 @u,2 m -5n6p5 e z 14 -3vyqv w @8,1 y 14 -3vz55 -l @b,1 z 3 4 16 @66,2 -b0 \
@66,1 1l 6 -449lg r -42w7v 1n @5i,3 @c,1 -n 17 i -5so0h 1r @5i,3 @5,1 c -5solw w 8 7 -41hnb -24 17 @5g,1 1s @2,1 18 @5i,2 -27 17 @5g,1 1t -5rb8b 19 @w,3 \
-37 18 @w,3 @r,1 x i -5u2kx b @5,1 y @w,3 -26 18 -5sp7b 1t @2,1 1a 7 -41i8r -28 18 @u,1 1u @2,1 1a 9 4 16 a -41j1a -8b @69,1 r @5,2 1o -41jmq s 16 a 7 \
@6l,1 d 17 @5s,2 1t -5pxge y @5,2 b @5,2 7 17 @5y,1 -38 @2,1 19 17 o -5py1s m @5v,1 f @5,2 v -5pyg2 e a 7 @13,1 -1u 18 14 @10,1 1v @w,3 @15,2 -5rc0u y 7 \
18 @1l,1 -3a @2,1 1a 18 @w,3 @r,1 f o -5rcm8 w 14 -3yqw2 f @8,1 10 4 16 b 15 -28yat -a0 @6r,1 1t @6r,3 -3yrvt 1u @b,3 -3 -405ut 1u 15 -28yw9 -13 -406g9 \
1v 16 b 7 17 @5y,1 -1g @o,1 1a 17 @64,2 m -5ok9x z @69,3 @5,2 7 17 @67,1 -3d @2,1 @h,2 z 14 -3xdbb n @64,6 10 @b,3 -3 -5okvb z 14 -3xdpl @b,3 b 7 18 \
@19,1 -2t @2,1 1b 18 14 @4,1 m 19 @17,2 @2,1 o @8,2 -b 1a -5pyud z @2,1 o 7 18 @2f,1 -44 @2,1 1c 18 @16,3 m @16,1 10 @16,3 -5ol9l @1h,3 -3yrvr -2 @b,4 -m \
@b,1 11 10 3 f 11 6 g 12 @13z,2 -e5 @dt,2 @5,2 b @5,1 v 12 i p @7,1 -a -7h2fl @13t,3 0 @144,4 @b,1 -m @b,3 @l,1 0 1b @145,2 @y3,2 8 g 12 x @en,1 -3l @2,1 \
w @5,2 a @5,2 12 p @4,1 -a 1c @149,2 -7fp1z m @8,2 -c 1b @6,1 @8,3 g 12 n -5oi3d -3p -5oihn f @5,2 s @5,2 12 @14h,3 8 @14h,7 n p @i,1 -6 -7fpnd y @b,4 x \
6 g @fy,3 -4l x @2s,2 @2,1 w @8,2 -l x @ap,1 w @8,1 x 13 @2r,3 -18 @2r,1 x @2r,3 1d -7h310 x @2,1 m i p @o,1 -19 1e @f,2 -7ih01 l @h,2 -l 1e @h,4 8 g 13 \
x @gz,1 -3n @2,1 w @5,2 b @2,1 x 13 p @4,1 -b 1d @2y,1 y @38,3 1e @9,1 -c @2,1 m 1e @9,1 c w -7h3md m -7fp93 h g 13 @39,2 -48 @3e,3 -5pwnt t x @6,2 @2,1 \
y 13 @36,3 -q @36,3 @a,1 -i -7fq1n @3h,8 @b,3 z 11 6 k 12 i m 1c -7fnv5 -5w @13b,2 @5,2 c @5,2 m 1c @5u,1 @13z,3 @5,2 c v -7fogi l -7fono h i m 1b @3b,1 \
-1p @2,1 l 1b @o,1 b u -7h2fj m -7fo29 h m @6p,2 -12 @t,2 1b @r,2 c @r,2 @5,2 5 @5,2 12 i l 1c @13x,2 -2a @q,2 @5,2 4 @5,2 1c @13x,2 -5 -96vm9 @142,4 \
@5,1 @n,3 @140,2 -13 @140,2 @11,3 @5,2 1c @145,6 -96w0i @145,3 i l 1b @16,2 -1s @16,1 i @1b,5 1b @1b,7 5 @5,2 @2c,4 -12 @2c,7 1b @16,2 @1b,6 -96w7o h 8 k \
12 m @9a,2 -47 @2,1 @5,3 c @14n,4 @3l,3 @65,1 -t w -7fp1x @65,3 1b @f,2 -5 @f,2 @b,2 5 @5,2 12 l 1c @d,2 -1c @15f,2 @5,2 6 @5,2 1c @15f,2 -4 -95i8n h \
@5,2 5 @5,2 l @10,3 -u @10,3 @n,4 1b @n,a k 12 @15w,3 -49 @15w,3 @ah,1 @au,4 @167,3 1b @c,2 @2,1 m @e,2 -14 1b @f,2 @2,1 n 12 n l 1c -7cwih -1d @g,1 n 1c \
-9442h c -95imx @b,3 -7cwwr -15 @2,1 m 1c -944gr d @2,1 m n l @13,2 -t @13,2 1b @l,1 d @2,1 m l @16,2 -15 @16,2 1b @n,2 -95j17 m 6 k 13 i m 1d @81,1 -5j \
@2,1 m 1d @81,2 b -7h2mp h @5,2 5 @5,2 m 1d @86,2 v -7h30y m @5m,2 1d @5s,2 -5 @5x,7 i m @cg,2 -1r @95,2 1e @x,2 c @12,6 @h,3 @10,2 -13 -7h384 h @5,2 5 \
@5,2 @b,3 @15,4 @b,4 13 i l @23,3 -2c @9e,3 @5,1 4 @11,2 1d u -989zj -6 @99,2 @5,2 @9e,4 @26,3 -13 @11,1 i @26,5 1d @83,3 @7y,2 @83,4 i i @2c,4 -1u @16,2 \
@2c,5 1e @1b,3 -98a6p @1b,4 1f -98a6o i -98adt 9 l 1e @19,2 -1c @1e,3 @2f,1 4 @5,2 1e v 1g @3w,2 @1c,1 h 1h -96w7n 0 -96wes 9 @b,3 -4 @b,1 i @b,5 8 k 13 \
m 1d @92,2 -4j @9d,2 @97,3 @5,2 @b,3 -5 @b,4 6 @5,2 m 1e @7,2 -t @7,1 g @c,5 @b,3 @n,8 13 l @10,3 -1e @ai,5 @1b,4 -96wlx @9i,4 1g @c,2 @8,1 i 1i -95i8m 0 \
-95ifr @36,3 @o,2 -13 @16,7 1e @o,3 -5 @o,3 -96wt2 @o,3 @b,3 -4 @b,5 -96x07 9 k 13 n m @hn,1 -4m 1d @97,1 z @ac,3 1d @94,4 @5,2 c @5,2 n m 1e @l,1 -t \
@2,1 n @5,2 c @5,2 m 1e @ie,1 -15 @2,1 m 1e @l,1 d @5,1 n 13 n l @16,2 -1e @b2,2 1d @ad,1 c 1j -95imw n -95iu1 9 l @19,2 -1f @1e,3 @ag,1 d 1k -95j16 n \
-95j8b 9 n l 1e @r,1 -13 @1c,1 o 1e @r,2 c @r,2 @5,2 f @5,1 8 l @1i,2 -1f 1k -7ebh6 o -7ebob 8 1e @x,2 5 @x,1 8 @5,2 f @12,2 9 f 11 a @pu,3 -5n4bi -aw \
@1hk,2 x -5oivy a @5,2 12 @1hk,2 -a 1c @1hk,2 -7ebvi m p 1b @9,1 -c @2,1 m 1b @9,1 c @b,2 g 12 @13b,2 -3u @13b,2 o x @6,1 u @2,1 y x @9,1 -k @2,1 y 12 \
@1hq,3 -o @1hq,7 o p @l,1 -5 -7ecgw y p @l,1 -j @b,1 y a @oo,3 @1x,1 -2v @2,1 y @5,2 b 1e @6,2 @2,1 m 13 p 1d @1v,1 -x @1x,2 1d y -7ebvg c -7ec2m g @5,2 \
7 @5,2 p @o,2 -s @2,1 n 1e @h,6 -7fqfw @h,3 g 13 @2f,3 -4d @2f,4 -j @2f,2 o x -5ojhc -4 @2,1 y x @zp,1 @b,3 13 @2f,3 -p @2f,1 z @2f,2 -k 1d @2r,2 -7ecv6 \
n @e,3 -s 1e @f,2 @2,1 o @h,2 -18 1e @f,1 10 @h,2 11 a @l9,4 @4p,1 -4q @1ii,2 @5,2 d y -7cxb0 m -7cxi6 g m 1b @2e,2 -t @7,2 @2v,4 f 1b @i,2 -3 @b,5 @5,2 \
@lc,3 @d,2 -1c @8,1 f @5,2 @d,3 1c @1jl,2 -3 -94526 @1jq,4 @5,2 l @10,3 -u @i,1 h @5,2 6 @n,2 1b @n,4 h @5,2 6 @5,2 k 12 @1k2,3 -4f @2,1 z @1k2,3 @63,3 \
@b,2 -6 1b @3,1 10 @2,1 n @e,2 -17 1b @f,2 @2,1 n 12 o l @d,1 -1c 1c @1k9,2 -945gg n l @i,2 @1km,4 @u,2 -6 @u,2 1b @f,1 d @h,3 @x,2 -17 @x,2 1b @l,1 d \
-945uq n a @fr,4 @3h,2 -3p @6s,7 @b,3 -4 @6,1 h @5,2 6 @5,2 m @6y,3 -t @n,7 @b,3 @n,5 @b,3 @fr,3 @8,2 -1e @3x,3 @10,4 1d @3s,2 -4 @3x,3 1g @c,2 -95jfg j \
@8,1 -2 l @13,3 -u @13,3 1l @14,2 @2,1 i 1m -7ec2l -1 -7ec9q 8 1e @r,3 -c @r,1 i 1m -95jml -1 -9459a 8 @b,3 -1 @b,5 -95jtq @iz,3 o m 1d @3w,1 -4r @82,1 n \
@5,2 d @4x,3 @8m,2 -18 @2,1 o @5,2 d @43,2 o m @8p,2 -t @n,2 @5,2 d @8u,2 m @8s,2 -18 @8s,2 1e @n,2 @5,1 o 13 o l @16,2 -1e @16,2 1d @57,1 e @59,3 @1b,6 \
@57,1 @59,2 o o l 1e @l,1 -u 1n -7ecgv o -7eco0 8 1e 1n -945gf 5 -945nk 8 @5,2 g @5,2 l @1f,2 -1h 1o -7cyap o -7cyhu 8 1e @x,1 6 1o -945up o -9461u 8 f \
11 b @fq,3 -5lr51 -b8 @1q8,2 x -5n5ph @1qd,2 z 12 p 1c @5,1 -a @2,1 m 1c -7cyp1 c @2,1 n p 1b @9,1 -d @2,1 n 1b @b,2 1p -7cyoz n -7cyw5 f g 12 z x -5lrqf \
-4e @2,1 y x -5ls4p -l -5kdk9 z @b,3 -4 @2,1 z @b,3 @2,1 z 12 @1qt,3 -o -7bkpz z @1qt,5 z p @n,2 -7czaf 10 p @l,1 -m @b,1 10 b @g2,3 @29,1 -2v 1d @3,1 z \
@2,1 m x 1e @4,1 -c @2,1 n @5,2 c @5,2 @g8,3 @2a,1 -x 1p -5n5pf n -5lrc5 e 1d @2d,2 -2 @2d,2 @5,2 8 @5,2 p 1e @i,2 -r @i,1 f @5,2 8 -5n5wl f @b,2 -7ed9f \
-3 @i,1 g @5,2 @n,3 g 13 z x -5n6av -4i @2u,6 10 @b,3 -4 @2,1 10 x -5n6p5 -m @b,2 13 @2u,3 -p 1d @2v,2 @2,1 n @2x,2 -19 1d @2y,1 11 -7czop n z p 1e @i,1 \
-r @1lk,2 1e @i,1 d @2,1 o p 1e @l,1 -1a @2,1 o 1e @l,1 d @2,1 o 11 b @gq,4 -7bk4l -4r @5d,1 @5,3 @1tb,3 m 1b @32,2 -d -7bkbp @37,6 @b,3 -2 @b,5 @5,2 \
@gn,3 @s,1 -1c 1p -7bk4j n @a,1 g 1c -92rol -2 1p -92roj n -92rvp @gh,3 @f,2 -u @f,2 @u,5 @b,2 @i,1 -2 @i,2 @5,2 8 @5,2 k 12 @1u8,3 -4l @1u8,5 @39,2 \
@1uj,9 @b,2 12 z l @a,1 -o -92s9z 11 l @c,2 @1uj,4 @b,1 -6 @b,1 12 @b,2 -n -92so9 12 b @fw,4 @1w,2 -32 @6d,6 g @b,3 @61,4 @3h,4 m 1e @7,2 -s @n,3 @6d,3 g \
@b,3 @n,7 @fw,4 @8,2 -1e @3c,5 @1b,4 @37,1 -3 @3c,3 -9468z @3c,2 h l @10,3 -u @10,7 @b,2 @i,1 -3 -946g5 h 1p 1g @c,2 @8,1 j @8,1 -3 k 13 z m @7d,2 -4p \
@6t,2 1d @3a,1 @6y,3 m @7g,2 -1a @2,1 o @5,2 d @5,2 z m @7g,2 -s @i,2 @7l,5 m @7g,2 -1a @7g,2 1e @l,1 e @5,2 13 z l @16,2 -1e @2,1 o 1d @4j,1 d @2,1 p l \
@16,2 -1b @1b,3 @4p,1 e @2,1 p z l @16,2 -u @1b,3 @l,1 e @n,3 @16,2 @n,3 1e @n,4 3 f 16 6 g 17 @1ij,2 -d2 @1ij,2 @2,2 w @1sj,2 -m @6,2 y @a,2 17 @1id,3 \
-1a 1q -7ih01 @1id,2 m p @d,1 -l 1q -7h310 y @1iu,6 1r @h,7 1r -7ihlg y @2,1 m 8 g 17 @1ip,2 -3q @1ip,2 x -5ramv b @2,1 y 17 p @20z,2 -b @1im,2 1q @1ik,2 \
c -7h3tj g @5,2 6 @5,1 h p 1r @f,1 -s @2,1 n 1r @c,2 b @c,2 @h,5 g 17 @1j1,2 -4a x -5px23 f @2,1 y n x @9,1 -4 @2,1 y @b,2 -i @b,2 17 n p @a,1 -s -7h47t \
z @1j1,3 1q @1jd,2 @10j,2 @e,4 1r @f,2 @2,1 n p @r,1 -15 1r @1jj,2 -7h4m3 n 6 g @1wm,3 -5i x @1wi,2 @45,2 @1wp,2 -n @8,2 z @1wx,2 18 i p @i,1 -1b 19 \
@3s,1 y -7jvkh @3u,4 19 @3u,3 n @h,3 -1a 1a @f,1 x @2,1 n p @u,1 -l 1a @f,1 z @h,2 8 g 18 @46,2 -3t @2,1 x x -5sp7b d @4b,2 18 p 19 @5,1 -c @2,1 n 19 \
@3u,4 i w -7ii6t @4b,4 1a @f,1 -t @2,1 o 1a @c,2 b -7iidz @h,4 @5,2 g 18 n x -5rb89 -4e @2,1 @43,6 @b,3 -4 @2,1 z x -5rbmj -i @2,1 z 18 @40,3 -t 19 @40,3 \
o @40,2 -17 19 @3y,1 10 @2,1 o n p @r,1 -t 1a @f,1 10 @h,5 1a @h,4 16 6 k 17 i m @8a,2 -6z @2,1 n 1q @1f9,4 i u -7igzz @1d6,3 m 1q @1e7,4 @1bh,3 @1dw,3 \
@b,3 -5 @1ei,6 i i m @8y,2 -1t @15,2 1r @10,2 b -7ih75 @15,3 5 @5,2 m 1r @1fc,6 -7ihle 6 @5,2 @b,3 -6 @1g,6 i 17 i l @26,3 -2g @1e1,7 1q @1dw,2 -7 @1dw,2 \
j @1dw,2 u 1g @f,1 -5 @b,1 h @b,2 2 @b,2 l @2f,3 -1d @1a,7 1q v 1g @1m,2 -98aky @1dw,6 @b,3 -4 @b,3 -98as3 1 @b,2 i l @2x,3 -25 @1r,1 j @42,3 @2x,1 j 1r \
@1o,3 -7 @1o,7 u 1g @i,1 -5 -99ojz i @b,2 1 @1z,3 @39,3 @1z,7 j 1r @1o,3 -7 @1o,5 -98az8 @1z,a @b,2 8 k 17 @d4,4 -4n @1e2,3 @cn,4 1q @1fj,6 @b,2 @5,2 m \
@da,3 -t @da,7 @b,3 -5 @b,6 i 17 l @10,3 -1g 1i -7fp92 h -7fpg7 9 w 1l @9,1 -3 @2,1 i @b,2 0 @b,2 1q @1fb,3 -f @1fb,7 @b,3 -3 @b,7 l 1r w 1l @1h,1 -14 \
@2,1 @10,6 @b,3 -3 @b,3 -7h3ti @b,3 1r @1b,5 j @1b,7 @l,1 -4 -98b6d @1b,3 1 @b,2 k 17 n m 1q -7fpnd -4q @1g8,2 @5,2 @1gd,4 @fp,2 @1gd,2 n @5,2 c @2,1 o n \
m 1r @g,1 -u @bb,2 @5,2 @n,2 o m @fv,2 -17 @i,2 @5,2 c 1k -7fq1m o -7fq8r 9 17 n l 1q 1j -7fpnc -1p -7fpuh 9 @5,2 e @5,2 @b,2 -96x7c 4 -96xeh 9 @5,2 f \
@5,2 l 1q @w,2 -1g -7ebob 9 @5,2 f @11,2 @b,2 -95j16 4 @1ge,2 1k -96xlm @1gj,3 n l 1r @16,2 -14 @1b,4 f @5,2 @b,2 @1b,a 1r @1b,3 @16,2 @1b,5 @b,2 @16,1 4 \
-96xsr @1b,4 @5,2 6 k 18 i m @i7,2 -64 @d3,2 19 @a1,2 c @d3,8 19 @cy,2 -13 -7ihsk i @5,2 5 @5,2 @b,3 -7 @9p,2 @b,5 i m @iv,2 -1v @2,1 o 1a @e8,4 j u \
-7jvkf @bb,3 m 1a @p,2 -14 @p,1 @u,6 @b,3 -6 @1g,6 j 18 i l @26,3 -2k @11,3 @26,4 19 @c1,3 -7 @c1,3 -99or4 @c1,2 a @cc,7 @b,2 -99oy9 a l 19 @c7,2 -1e 1h \
-7h383 i -7h3f8 a @1g,2 -5 @8,2 j @8,1 9 19 @c7,3 -g @c7,1 j @c7,2 0 @c7,1 a @b,3 -5 @ci,6 a i l @36,3 -27 @25,6 j 1a @1u,3 -8 @1u,4 2 @1u,2 u @8,1 -6 \
@8,2 k @22,3 @3f,3 -1f 1h -7ihsj @1u,2 @22,5 @8,2 -7ihzo a 1a v 1g @a,1 -h -99p5e @22,3 @ek,5 @b,1 -4 @b,1 i 1h -99pcj @22,3 8 k 18 m @nd,3 -4s @nd,3 \
@dm,4",
  "@b,3 -6 @b,7 m @nj,3 -u @o0,5 @nj,2 1a @n,6 @ob,3 i 18 l 19 @d1,3 -1i @d1,5 -7h40n @dc,a @b,2 19 @d1,3 -f @d1,1 j 1i -98bdi @dc,8 @b,4 -98bkn @3u,3 \
@10,3 -15 @10,4 1 @1b,5 -4 @2,1 j @1b,4 a 1a @10,3 -g @ec,3 @10,1 1 @10,1 @1b,4 -3 @b,7 k 18 n m @ps,2 -4u @ts,2 19 1j -7h47s d @c3,3 @5,1 f -7h4ex 9 m \
@q1,2 -1g @pk,2 19 @bs,2 c @bx,3 -7h4m2 g @5,2 n m @qa,2 -13 @ez,2 1a @u,2 c @u,2 @5,2 g @z,3 @qj,2 -1h @2,1 p 1a @u,2 c -7h4t7 @z,4 @5,2 18 n l 19 @ds,2 \
-1s @1u,4 g @5,2 @b,2 @ds,1 3 @ds,1 a 1j 1g @e9,2 @8,1 j 1g @f,1 -a @b,1 j l @26,3 -20 @e3,4 @26,3 @b,2 @e3,2 1g @7,2 @e1,1 j 1k 1g @f,1 -3 @b,1 j @b,2 -a \
@b,2 n l @2l,3 -1o @2l,7 @b,2 1g @7,1 4 @1l,7 1j -98brs -3 1g @i,2 -98byx k l @30,3 -21 @3z,5 @30,2 @b,2 @1l,2 4 @1l,7 @1w,a k 9 f 16 a g 17 x -5pxge -c0 \
1q @1vv,3 n @8,2 -c 1r @6,1 z @5,1 n @120,3 y -5oivw -y -5oj32 g @5,2 7 @5,2 1q @1vn,2 -4 -7fqn2 @1vs,4 @5,2 p 1r @i,2 -s @n,6 h 1r @i,2 -5 @i,1 h @n,4 h \
g 17 @1w4,3 -4h @2,1 z @1w4,2 -k @2,1 z @b,3 -3 @b,7 17 o p @a,1 -r 1q -7ecgw 10 @1nc,2 p 1q -5n5b6 -17 @2,1 n 1q -7ecv6 @1n7,3 o p 1r @l,1 -t @2,1 o 1r \
-7fr1c c @2,1 @b,3 @11,1 -18 @2,1 o 1r @l,1 c -7frfm p a g 18 @3i,2 -3o 19 @3,1 @3i,3 x -5rc0u -b 1a @8,3 o @11f,3 y -5pxgc -10 @2y,2 @5,2 7 -5pxni h 19 \
@33,6 -7h50c @33,3 p 1a @i,2 -t @i,2 @n,5 1a @i,2 -5 -7h57i @n,3 8 @5,2 g 18 o x -5py1s -4k @2,1 z x -5pyg2 @3f,2 10 @b,3 -4 @2,1 10 @b,3 @2,1 11 18 o p \
19 @36,4 19 @36,3 p p 19 @s,1 -19 @2,1 p 19 1o -7frfl c -7frmq 8 @5,2 h @5,2 o p 1a @r,1 -11 @16,1 o 1a 1n -7fr1b c -7fr8g 9 @5,2 g @5,2 p 1a @x,1 -1i \
@z,2 1a @z,4 9 @5,2 g @5,2 16 a @wc,4 @3k,2 -5c @1uq,3 @7a,4 1q @1w4,6 @b,2 @1uy,2 h @1uy,2 m @7d,3 -12 @7d,7 1r y 1s @8c,2 @2,1 i 1m -7fqn1 @1vm,3 @b,3 \
-1 @b,5 -7fqu6 9 @wr,3 @1wb,3 -1p @1wb,7 @b,3 -2 @2,1 j @b,5 1q @1wb,3 -d @1xd,2 @1wb,4 9 @b,3 -2 @1wm,6 @s4,3 y 1l @1n,1 -14 @2,1 @10,5 9 @b,3 -2 @2b,6 9 \
1r @1b,a 8 y 1g @n,2 -96xzw j 1m 1g @z,2 @e,1 j 1g @r,1 -a @h,1 k k 17 o m @a4,2 -5g @1xb,2 @5,2 d @1wa,5 m @a7,2 -1h @a7,2 @ac,3 1o -7ecv5 o -7ed2a 8 \
@wv,3 @o,1 -11 @68,2 o @68,1 8 1r @u,2 5 @u,2 @5,2 g @5,1 9 m 1r @s,2 -1i @s,2 @5,2 h @5,2 @b,3 5 @b,4 g @5,1 9 17 o l 1q @w,2 -1p @11,6 8 @b,2 -95k0v 5 \
-95k80 9 @5,2 g @5,1 8 l 1q @1c,3 -7cyhu 9 @11,4 8 @b,2 -945up 5 -9461u 9 1o -95kf5 g @1yg,2 o l @2c,3 -13 @27,2 @2c,5 @b,2 @16,1 4 @1b,6 @5k,3 @16,2 -1j \
@27,2 @2c,5 @b,2 @16,1 5 -95kma 8 @5,2 h @5,1 9 a @r3,4 @8g,2 -46 @5w,2 h @7w,2 @8,2 -1 @8,4 8 19 @8g,3 -d @6r,3 @c,1 -2 @k,3 @8r,a m 1a y 1t @d9,1 -13 \
@2,1 @o,3 @d,2 8 @b,3 -1 @2,1 i 1m -7h57h @o,3 1a @10,3 -e @1b,4 @c,3 y 1s @l,1 -2 @y,6 9 @s9,3 @8g,3 -1s @p,8 @8r,4 @b,6 19 @8g,3 -e @8g,7 k @8g,2 -b \
@8g,2 @h,3 -m @h,4 @u,2 -96y71 k 1g @x,1 @8x,2 j l 1a @1c,3 -1o @1n,c k @b,3 1l @c,2 @2,1 j 1a @19,3 -y @19,1 k @19,8 -b -96ye6 @1q,a 0 @h,1 j @1q,3 @h,2 \
k 18 o m 19 @9s,2 -5m @g5,7 @b,3 4 @a3,2 @5,2 h @5,2 m @ha,3 @9x,2 @gb,6 @b,2 @7g,1 4 @b,5 @5,2 o m @hg,3 -13 @1b,7 @b,3 @1b,2 @b,6 m @hm,3 -1j @hm,7 @b,3 \
4 @b,4 @iw,2 9 18 o l 19 @9s,2 -1s @9x,3 @11,2 1l @6,2 @2,1 j @e,2 1g @f,1 -f @9y,1 k 1g @a,1 -b @a1,1 k @b,3 -3 @b,1 j @b,2 -a @b,2 l @2r,3 -24 @2r,3 1l \
@d0,2 @2,1 j 1l @9,1 -b @2,1 k @h,2 1g @a,1 -f @ag,1 k 1g @c,2 @aj,1 k @b,3 -3 @b,7 o l 1a 1n 1l @24,1 -1p @2,1 k 1l @38,1 -b @2,1 k @b,3 -3 @b,7 @n,2 1g \
@a,1 -g @2h,4 @26,2 j @b,3 -3 -96ylb k 1g @l,1 -a -96ysg @ul,3 1o 1l @3t,1 -25 @1r,1 k @2c,5 @b,3 -3 @2,1 k 1l @47,1 @b,3 @n,2 @2n,l f 16 b @uw,3 1q \
-5n5ph -cf @3l9,2 @5,2 c @2af,3 @29s,2 x 1r @c,1 -r @e,2 1r 1p -5ok9v c @c,2 @5,2 9 @5,2 @vb,3 @p,2 -1f @8,1 g @2am,4 g @b,2 @2am,2 -7edgl @249,4 @5,1 \
@vb,3 @i,2 -s @n,3 @10,1 @n,3 @b,2 @n,5 1u @h,1 9 @8,1 i 1v -7edgk -2 -7ednp 8 g 17 @2b4,3 -4u @2b4,5 1q @3o9,2 @2,1 o z x -5okvb -r 1r @f,2 @2,1 p @h,2 \
-1a 1r @h,3 p 17 z p 1q @e,1 -1f @2,1 o 1q @23m,2 -7eduv o p 1q @2b7,4 1q @2b7,4 z p @13,2 -s @n,2 1r 1w -7eduu d -7ee1z 8 @5,2 h @5,2 p @1c,2 -1j @1c,2 \
1r 1x -7czoo d -7czvt 8 1x -7ee94 h -7eeg9 7 b @w5,3 @3q8,2 -3w @4l,2 19 @4l,3 -5okh1 @4l,4 @5,1 g x 1a @f,1 -s -5pyud p 1a @h,4 @42,4 @5,1 h @wn,3 @8,2 \
-1i @4f,4 @u,3 @b,2 @4a,2 -4 @4a,1 j @4a,5 @b,2 @i,1 0 -7frtv @b,6 @1c,4 -11 @1c,4 9 1v -5okh0 g -5oko5 8 @e,2 @r,2 -c @r,3 -7fs10 @12,a @b,2 -7fs85 8 g \
18 @59,3 -4z 19 @44,1 11 @5,1 p x -5ol9l -1b 19 @3v,1 11 @3x,2 @h,3 -s 1a @3,1 @h,4 1a @i,1 -1a @2,1 p @5,2 c @5,2 18 z p @10,2 -1h 1w -5n6au p -5n6hz 8 \
19 @54,2 5 @59,8 19 1x -5n6p4 -1j -5n6w9 7 @5,2 i @5,1 8 @b,2 @5a,1 5 @5a,1 @5f,5 8 z p 1a 1w -5okva -11 @16,2 @5,2 h -5ol2f 8 @b,2 @1b,5 -7fsfa i @1b,3 \
1a @16,2 -1k @16,2 1x -5ol9k h @5,2 @b,2 @1b,3 9 1x 1u @h,1 h @8,1 k 1u @f,1 -c @b,1 k 16 b @yq,4 @a2,2 -5x @2lb,5 @5e,2 g -7cz39 8 @e,2 1s -7cyoz -b @2,1 \
j @h,1 -2 @8,2 @i,2 @69,3 -7cyw4 -3 @k,2 m 1r 1p 1t @b,1 -11 @aw,7 @b,3 0 @6x,7 @n,2 @10,2 -c @c,5 @10,2 @b,3 @n,8 @zb,3 1p 1l @1v,1 -1p @1x,2 @1p,2 @p,4 \
@b,2 0 @b,4 @20,2 9 @n,2 @2g5,2 -c -9468z k 1v -946g4 -3 -946n9 8 @b,3 0 @b,6 @tr,3 1p 1l @1n,1 -14 @2,1 k @10,5 @b,3 -1 @b,3 @20,1 @b,3 @n,2 @1b,9 9 @b,2 \
@n,2 @b,4 -2 @1m,2 k 17 z m @dg,2 -52 1w -7czae o -7czhj 8 @8,2 6 @8,5 m @dm,2 -1j @cv,2 p @cv,2 @8,2 6 @8,2 o @8,2 z m @ds,3 -11 @p,2 @8j,5 @b,2 @10,1 5 \
@b,5 @5,1 @ze,3 @v,2 -1k @dy,3 @5,1 h @5,2 @b,3 5 @b,4 i @5,2 17 z l 1q @11,2 -1p @11,3 @5,1 @11,2 8 @b,2 -946ue 6 -9471j 8 @5,2 h @5,2 l @29,2 -1k @2h,6 \
-92so9 6 1x -9478o q -92svd 8 z l @26,3 -13 @15,6 9 @b,2 @10,1 5 @10,1 9 @15,4 @5h,3 @13,2 -1l @2h,9 @16,1 6 -947ft 9 @5,2 h @5,2 b @z8,4 @8j,3 -47 @7w,4 \
-3 @7w,1 9 @8u,b @n,2 @8u,8 @9h,3 @8u,4 @6u,4 @y,2 m 1a 1p 1t @fc,1 -13 @gg,6 @1b,3 @9,1 @fp,6 1t @10,2 @2,1 k @q,2 @13,2 -w @1e,3 1s @r,2 @2,1 k 1s @g,1 \
-b @2,1 j @h,2 @u,1 -j @w,3 @h,9 k @zt,3 @8y,3 -2c @2f,6 @99,8 1l @v,4 1l @f,1 -c @v,2 @t,2 @94,2 -w -95ktf k 1v 1g @be,2 @97,1 k 1g @9v,1 -c @9a,1 k @h,3 \
-k @h,4 @z,2 -95l0k k 1g @z,2 @h,1 l l 1a @1i,3 -1p @1i,c l @h,3 -l @h,a @2u,3 @z,2 @1i,2 -x @1i,a -b -95l7p @1z,4 -l @h,1 l @h,b k 18 z m @ja,3 -5t @ja,6 \
9 @jl,a 9 m @ja,3 -1l @ja,4 i @5,2 @b,2 @ar,3 9 @jl,3 1s @8m,2 @2,1 k z m @jd,3 -1m @13,3 1t @6,1 i @2,1 j 1t @9,1 -b @2,1 k @h,2 1s @a,1 -f @2,1 k 1s \
@c,4 @b,3 -3 @b,7 m @jv,3 -25 1t @1s,2 @jn,2 1x 1t @9,1 -2 @2,1 j @b,2 -b @b,2 @k,2 1s @a,1 -f @ka,2 1s @c,4 @b,3 @n,2 @b,3 @kl,3 18 z l 19 @by,2 -2c \
@by,2 1w 1l @3j,2 @1s,2 1l @9,1 -b @2,1 k @h,2 @c4,1 -f @c9,3 1g @cl,2 @8,1 l 1g @f,1 -c @b,1 l l @3u,3 -27 @cf,3 1l @em,2 @2,1 k @8,1 -b @e,2 @cd,1 5 \
@ci,4 i @5,1 8 z l 1a @1l,3 -14 @1l,3 @3o,5 @b,2 -2 @b,4 -c @2,1 @n,3 1g @4b,2 @1r,1 k @1r,2 -b @1r,1 k @b,3 -2 -95leu k 1g @y,2 -95llz k l 1a 1x 1l @3e,1 \
-27 @1x,2 1l @1y,1 -c @2,1 l @b,3 -3 @2,1 l 1l @3r,2 @b,2 @n,2 1g @l,1 -f @29,1 k 1g @n,2 @2c,1 l @b,3 -2 @b,1 l @b,2 -d @b,1 m"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block089
