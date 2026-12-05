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

/-! Deterministic central-range partition subtree with 1560 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block085
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (7 / 16), (642857142857 / 1000000000000)], ![(2653 / 3200), (1 / 2), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4845, "1j 1 f w 2 49tc17q3 6dp3394w 0 805 9vk 1 t 1s 2 8dh6b0qn cre66i9s 0 ftn jr4 1 1l 3k 2 22llutuh 36ujjmkg 0 19b 1kw 1 35 74 2 44fizqcr @r,2 1qqn \
270g 1 69 e8 2 1niy52t5 2jvmu3nk 0 1r3x @9,2 6b e8 2 8bxsv629 @10,1 2 11l6p4xb 1lf9rta8 1 37 74 1 6d e8 0 vtx 13i8 0 1rh7 270g 0 crp fsw 2 uge49t5 \
19xtf1ts 2 23r4xpur @1f,1 2 8fs8gsr7 @r,2 129ettlh @r,1 2 8hblwnfl @6,2 8iuzci3z @3,1 1 1n 3k 1 39 74 1 3b 74 0 38l 3y8 0 w77 @13,2 1s7r @13,2 1sl1 @3,2 \
wkh @9,2 1syb 270g 2 1qr8d615 @23,1 2 8mpey4sx @10,2 8l61ia4j @3,2 uzrtmch @1i,2 8o8sdzhb @6,2 12xmyi9n @1f,2 4ci8jyer @2u,1 2 13lv36xt @6,2 vj5iyvt @f,2 \
4f752p3f @9,1 1 v 1s 1 1p 3k 1 3d 74 1 3f 74 1 1r 3k 1 3h 74 1 3j 74 0 1 2 3 4 5 6 7 8 9 a b c -i70ib 1s6 @2,1 a @5,2 6 @2,1 9 d -i70wk 3 -i713p e a b \
-i8f2r -n @2,1 g @b,2 c @b,2 9 a e @o,2 -t @o,2 c -jy82b 6 @2,1 a d -jy8gk 3 -jy8np e a e f @f,1 -o @u,1 a f @h,9 8 9 g b c -i71av -11 @2,1 a @5,2 6 @5,2 \
h b -i71p4 2 -i5n4o g b -i5nbt -2 @2,1 g g b f @g,1 -13 @i,2 @5,2 @n,4 @m,2 -i71w9 e 9 g e @10,2 -t @15,3 -jy8uv 6 @2,1 a h -jwuoo 2 -jwuvt f g e @u,2 -o \
@z,3 @f,1 7 @2,1 9 h -jy994 3 @h,1 e 7 8 i @3i,3 -34 @3i,7 @3t,7 -i8fh0 @b,2 f i a e @a,1 -v -jzmmr g @36,2 d @3n,4 @b,1 -o @b,3 -jzn10 @b,2 f 8 i g b j \
@1t,1 -12 @1v,2 @2,1 7 @2r,2 c @2r,2 g b @9,1 -n @2,1 g @b,4 f i g e @a,1 -u @2f,1 g @2f,2 c -jy9g9 f @b,3 -o @b,1 h @b,5 6 7 k 9 a l @5s,2 -3j @5b,2 \
@5x,b l @9,1 -o @2,1 @2l,6 9 a m @a,1 -u @c,6 f @b,3 -p @b,7 k 9 g l @54,2 -11 @4n,2 @5,2 @4s,2 @59,7 l @9,1 @2d,2 @2o,3 d @53,2 9 g m @a,1 @30,2 h @n,2 \
@c,3 @b,3 @n,4 @b,3 f 7 k i a l @4q,1 -38 @53,6 f @b,3 -p @b,4 e @2t,2 i a m @a,1 @5q,5 @c,2 f @b,3 @n,5 @2t,4 i @2c,3 -12 @4p,4 d @4p,1 e @2n,5 @b,6 i \
@2c,3 -v @c,5 @3a,3 @b,2 -p @n,6 f n 5 6 8 9 o b c -i5niz -41 @2,1 a @5,2 6 @5,2 p -i5nx8 2 -i5o4d e o b f @a,1 -n @c,2 @5,2 7 @h,7 9 o e @u,2 -t @z,3 \
-jwv2z 6 @2,1 a p -jwvh8 2 -jwvod e o e @z,6 @f,1 7 @h,7 8 i o b j @h,1 -1k @j,2 @5,2 @1i,5 1 @1i,1 f o b -i723f -n @2,1 h @b,2 c @1t,2 i o e @l,1 -u \
@16,1 h @16,2 c @16,1 f o e @l,1 -o -jy9nf @b,6 6 k 9 o l @2d,2 -1y @1w,2 @20,2 @h,4 e o l @9,1 -n @13,7 9 o m @a,1 @1f,9 @b,2 -o @b,7 k i @10,3 -1m @o,8 \
l @21,1 @o,5 d @1m,2 i @1b,8 @c,2 @1b,4 -p @2,1 i -jwvh9 c 5 6 q 8 9 r -i5obi -3q -i49y7 e @5,2 6 -i5oin e 9 r -jwvvi 0 -jvhi7 e @5,2 6 -jww2n e 8 9 s \
-i4a5c -14 -i4ach e @5,2 6 @5,2 9 s -jvhpc 0 -jvhwh e @5,2 6 @5,1 f q 8 i @16,2 -1l @16,2 @1b,4 f i @16,2 -1 @16,1 f @1b,6 i s -i5ops -15 @16,1 f @5,2 6 \
-i5owx e i s -jww9s @1b,2 f @5,2 6 -jwwgx e 6 q k 9 r -jvhb2 -1y @2c,5 @5,1 f @b,3 @2n,6 @b,2 k @2c,3 -15 @2c,7 @2n,5 f -jvhpd 6 q k @29,3 -18 @24,2 \
@29,4 f i -jwvvj 0 @2,1 l k i @r,2 -r @r,2 -jww9t 6 i @u,1 @w,2 l 4 5 t 7 8 u @j4,3 -7z @j4,4 d -i8fo5 @jf,4 @me,2 @b,5 f u @jf,7 @j4,2 -jzn85 @jf,a @b,1 \
f 8 u @j1,3 @je,2 h @j1,5 g b -i8fvb -o @2,1 @jc,3 d @b,2 u @j1,3 @dp,2 @go,4 @jc,7 @b,6 7 8 v a @1o,1 -37 -i8fh1 t @5,2 -a @5,2 v a @1x,1 -h -jzn11 u \
@5,2 -a @5,2 8 v @1o,3 -n @1o,7 g @1y,2 -i8g9l t v g -jznfb -g @1f,2 t @1q,3 @8,1 -o -jy995 u t 7 k u @hx,7 @mp,4 @1g,2 -p @1g,2 @1m,3 -h @e,2 u @e,7 k u \
@h7,3 -n @2v,4 e @hi,3 @hh,2 @1g,2 u @6,2 -h @6,2 @5,2 -a @5,1 v 7 k @30,3 -2w @30,4 -b @5,1 v @b,3 -i @6,2 @b,5 k @2u,3 -n @10,3 @5,1 @10,3 @b,3 @1b,4 \
@b,4 n 5 t 8 u @fv,3 -3p @fv,3 -i72ho @fv,3 @g6,7 @b,3 f u @fv,3 -v @fv,4 @ds,3 @b,3 -n @b,3 -jya1o @ee,3 8 v @10,3 -1m @10,4 d -i72ot f o @gt,2 -i72hp u \
v o @r,1 -h -jya1p u @5,2 -9 @5,2 t k u @fa,3 -1m @1i,6 f @j,2 -o @ev,1 u @p,3 -g @6,2 @5,2 -a @5,1 v k @16,3 -19 @11,1 @5,3 -a @5,2 @1h,5 @b,6 5 t q 8 u \
@ed,2 -3t @ei,7 u @ei,9 f 8 u @ei,3 @ed,2 @5,2 7 @5,2 u @ei,3 @ed,2 @cf,1 7 q 8 v @13,2 -18 @13,2 -i72vz 6 v @d1,1 e -jyafz l 8 v @u,2 -q @u,1 f -i5opt 6 \
v @r,1 @t,2 m t q k u @m,1 -1n @dp,2 @5,2 f @du,3 u @h,1 -r @2,1 l @5,2 @dw,2 m q k @19,2 -1a @2,1 m @1d,2 k @13,2 -5 @f,2 @17,2 3 4 w 6 7 x 9 a y @tr,1 \
-8c @2,1 h @ry,6 @b,2 -q @b,7 9 a z @a,1 -v @ug,4 @ry,4 @b,2 @n,5 @b,3 x 9 g y @ry,3 @tn,6 @b,3 @rb,4 @b,4 9 g z -jwuaf -v @2,1 @c,5 g g z @l,1 -q @n,6 g \
7 x i @2c,3 -3c @20,8 y @au,1 -q @2,1 @2n,5 g i @2c,3 -w @n,6 g @bg,2 -r -jy8gl v x i @26,3 @cx,2 @ts,7 @2g,2 @bg,2 i @6,2 -g -jwuop v @5,2 -b @bm,2 6 7 \
10 9 a 11 -lpfmb -3a @2,1 h d -lpg0k e -lpg7p f @b,3 -r @b,2 -lpg0l e 9 a @6,1 -h @6,1 w @5,2 -c @5,1 v 10 9 g 11 -lo1uf -n @2,1 h -lo28p e g -lpgev -b \
@5,1 v 9 g @b,1 -g @6,2 @b,5 7 10 i @y,2 -30 @y,2 a -lqu6r -b @5,2 @b,3 @1e,2 v @5,2 @b,3 10 i @v,2 -n @10,5 -lpgt5 w @b,3 -h @b,1 w @5,2 -c @5,1 x n w 6 \
x 9 o y @r1,1 -3s @re,5 -jvh3x f @b,3 @re,3 @tc,7 z @s1,4 @ck,1 d o @5,1 @cp,3 x i @7,2 -1a @7,2 @c,5 @b,3 -h @b,7 6 10 9 o -lo2mz -1l -lmogt v @5,2 -b \
-lo319 v @b,3 -g @b,1 w @b,4 w 10 i @7,2 -1b @i,2 @5,2 -a @5,2 @b,3 -g @i,2 @n,5 w 6 q x 9 -jvhb3 -3w @2,1 l @5,2 f @2,1 k x 9 @pi,1 -q @pk,2 @5,2 @pp,3 \
q x @qa,2 @by,2 l @5,2 @cl,2 m x @q7,2 -r @i,2 @2,1 g 6 q 10 -lmov3 -11 @2,1 11 10 -lmp9d -6 @2,1 11 q 10 -lo3fj -q @2,1 @b,3 -5 @2,1 12 4 w t 7 x @kt,3 \
-7x @92,1 @ky,6 @mi,4 @9d,2 @b,5 x @lt,3 @ky,2 @91,6 @m9,5 @b,3 @m9,4 x @v,3 -30 @ly,6 w @m9,a w x @v,3 @1b,4 @ly,1 @1b,2 w @b,3 -i @6,2 @1m,4 w t 7 10 u \
@8v,2 -3e @90,7 @b,3 @ae,4 @5,1 @ae,2 w 10 u @90,3 @8v,2 @8p,3 @5,1 x @b,3 -i @b,4 @9b,3 7 10 @16,3 -33 -lqul1 @10,4 @5,2 @b,3 -i @6,1 x @b,4 x 10 @a6,3 \
-o @16,2 @1b,5 @b,3 @1b,2 @b,6 n w t x @m5,3 -3u @ma,6 w u @99,6 @b,4 x @7,3 -1b @7,2 @5,2 -b @ma,1 w @ml,4 @b,6 x t 10 u @8t,2 -1o @8y,7 @b,3 -h @6,1 x \
@5,2 -c @5,2 10 v o -lph7f -1c @c,3 @5,1 @n,2 x @b,3 -i @6,2 -lph7h -b w t q x @8y,1 -32 @2,1 10 x @l0,3 11 @b,3 -q @2,1 11 @b,4 12 t @8x,3 -13 @2,1 12 \
10 -lo3tt @98,2 13 q @8,1 -r @7,1 x 12 2 3 13 @1b0,4 14 b c -i4ajn -8s @2,1 a @2,1 7 15 -i4axw b -i4b51 e 14 b @9,1 -m @2,1 i @b,5 9 14 e @a,1 -s -jvi3n \
h 15 -jvihw b -ju44l e @b,3 -m @b,1 i @b,3 -jvip1 e 8 i @10,3 -1l @2,1 h @10,4 f @1b,5 @b,3 c @1b,2 i @10,3 -t @10,6 f @b,3 -n @b,2 -jvihx b 6 k 9 14 l \
@9,1 -1k @m,5 @1x,1 f @b,3 @m,5 9 14 @6,1 -e -ju3xh t @5,2 -8 @b,1 u k i @7,2 -19 @7,1 @c,6 @b,3 -f @6,2 @5,2 -9 @5,1 v 5 6 16 8 9 17 -i2wrq -40 -i2wyv e \
17 -i4bc6 7 @5,2 9 17 -ju4bq 1 -ju4iv e @5,2 7 @5,2 8 9 18 -i2x60 -17 -i2xd5 e @5,2 7 @5,2 9 -ju4q1 1 @2,1 m 16 8 i @10,2 -18 -i4bjb @15,4 @5,1 f i \
-jviw7 0 @2,1 m 8 i @u,2 -t @u,2 -i2x61 7 i @u,1 f @w,2 6 16 k 9 -ju4br -1l @2,1 l @5,2 g @2,1 m k @1f,2 -u @j,2 @2,1 g 16 k i @d,1 -o @16,2 @2,1 f k \
@10,2 -7 @h,4 13 @103,4 14 b -i5p43 -4c @2,1 @5p,6 @b,3 -m @2,1 i -i4axx b u @5m,3 -f @50,3 c 14 -jwwo3 @4i,3 8 v 14 @l,1 -19 -i5pid u @5,2 -8 @5,2 v \
@i,2 -g @4u,3 @n,2 -jwx2d @zl,4 @52,2 -1n @d,5 @5,2 @b,3 @5i,2 v @5i,5 k @10,3 -1a @n,6 v @1b,5 @5,3 @n,2 w 5 t 16 8 u -i4bc7 -44 @2,1 m u @3k,2 @4u,3 u \
-i4bqh -u @2,1 m u -jvjah f @2,1 n 16 8 v @l,1 -19 @n,2 v @n,5 v @n,3 n @m,2 t 16 k @d,1 -11 @2,1 12 k @a,1 -8 @2,1 12 @b,3 @51,2 13 @b,4 13 3 13 @qf,4 \
@2u,2 -57 @94,1 @8h,4 @5,1 v @b,3 -f @6,2 @5,2 -a @5,2 x @94,3 @3a,4 @3m,4 @9f,5 @3x,6 @q0,3 14 -lmpnn -1n -llbhh w @5,2 -a @5,2 9 14 -llb37 -g @6,2 \
-lmpnp -a 10 i @f,2 @9,3 @k,3 -lmq1x w i @f,1 -g @2,1 m w 6 16 x @7u,1 -3a @2,1 12 x @7r,3 12 @b,3 -p @2,1 13 @b,2 -8 @2,1 13 6 16 -llbvr -11 -llca1 w \
@5,2 d @5,2 13 @ji,4 @2b,2 -3k @2g,6 w @b,3 @61,2 w @3e,3 @5,2 x @i,3 -1c @c,3 @6d,4 @b,3 -h @6,1 x -jwwo5 -a @jf,3 @2e,1 -t @2g,2 @5,2 h @2,1 n 10 v \
@4,1 -h @6,2 @a,2 w t 16 x @5k,1 -2q @5m,2 @2t,4 13 16 @8,1 -q @5r,1 x t 16 -lmqg7 1 @2i,1 x @5,2 d -lmquh y 2 3 19 @ie,4 1a b -i2xkb -9e @2,1 j -i1je5 9 \
1a @5,1 -6 -i2xyl s 9 1a -ju54b -d -jsqy5 t @5,2 -7 @5,2 8 i @i,2 -19 @i,1 t @5,2 -7 @5,2 i @n,3 -ju5il @n,4 @5,1 u 6 k @10,3 -1m @10,4 -8 @5,1 u 9 1a \
-jsqjv @1b,7 u k @10,3 -1a @v,2 @n,3 @5,2 @b,3 -e @i,1 v @b,4 v 5 6 1b 8 9 -i1jsf -4a @2,1 m -jsrcf g 8 -i1k6p -a -jsrqp 13 1b 8 i @c,1 -n -i2ycv n \
-ju5wv @e,6 6 1b k @o,1 -10 @2,1 13 k @a,1 -9 @2,1 14 @b,3 -o @b,2 @a,2 19 @f5,4 @3a,2 -3e @3a,1 @5,3 @3f,3 @2a,3 -e @2f,4 @3f,3 8 v 1a -i4c4r -1a @n,3 \
@5,1 @n,2 u @2m,3 @n,4 -jvjor @n,2 v t k @v,3 -1p @3f,6 v @1b,5 v -ju54d -8 k @x,3 -h @9,1 w @x,2 @k,3 @f,2 -f @2,1 o 5 t 1b 8 @3c,1 -3j @3c,1 13 8 \
-i2yr5 @30,2 @3q,3 @b,1 -n @b,1 14 @b,3 -ju6b5 14 t 1b k @a,1 -12 @c,2 @3c,2 1b @44,2 @e,1 w 3 19 @dq,4 @5y,2 -49 @5b,5 @5,2 9 -jsqjx -f @2,1 n x i @1r,1 \
-h @2,1 n @5,2 h @5,2 6 10 -ljy3x -t @2,1 15 10 -llcod 6 @2,1 15 w 6 1b @4v,1 -2y @1j,1 v @5,2 g @5,2 6 -ljywh 4 @2,1 1c 19 @bz,4 @z,1 -2s @2z,2 @15,2 x \
@3,1 6 @2,1 15 t @13,2 -6 @2,1 16 @17,2 w t @2j,2 -1u @10,1 w @5,2 h @5,1 x t @13,1 3 -lldgx 1e 1 2 1c 4 5 1d 7 8 1e a -i9tn7 -hb @1qa,3 @5,1 -9 @5,2 1e \
a -k1177 @1qa,4 @5,1 @1qa,4 1e @1pz,2 -n -i8g9l u @5,2 -a @5,2 1e @1mz,3 -jzntl @1mz,3 -9 @5,2 7 8 1f @16,2 -2v -i9u1h u @5,2 -a @5,2 1f @16,2 -i -k11lh \
@1b,4 @5,1 v 8 1f @1b,9 v 1f @16,2 -i @16,1 @12c,3 -a @5,2 1d 7 k 1e @12x,2 -3d @132,3 @11,1 @14d,3 @b,3 @13d,4 @b,3 w k @2c,3 -n @2c,4 @11,3 @2n,4 \
@13o,5 @b,1 w 7 k @2c,3 -2z @10,5 @2c,2 @2n,4 @b,6 w k @2c,3 @1b,2 @2c,6 @2n,5 w @1b,4 x n 5 1d 8 1e @1pb,2 -3s -i72hp t o -i8gnv -9 @5,1 v 1e @1pg,a 8 \
1f @i,2 -18 @i,2 @n,3 -i8h25 u 1f o -jzo7v @1om,4 @5,1 @1om,3 1d k @10,3 -1o @1oz,6 w @b,3 -i @6,2 @b,4 v k @10,3 @1px,4 @10,3 w 1f @n,6 @b,4 5 1d q 8 1e \
-i72vz -3x @2,1 m 1e -jyafz @1om,4 1e -i5opt -r -i73a9 m 1e @1nc,2 -jyau9 m q 8 @k,1 -19 @h,1 10 8 @e,1 -5 @b,1 10 1d q k @a,1 -13 @c,2 k @133,5 @b,2 -o \
@2,1 11 k @l,1 @n,2 11 4 5 1g 7 8 1h @87,2 -7u @8c,6 v 1h @8c,4 @60,6 8 1h g -i9ufr @8c,2 v @5,2 @8c,3 1h @8c,6 -k11zr @60,2 w 7 8 1i @16,2 -2z @16,2 \
-ib87p -a 1i @13,2 c @13,2 -k2frp -a 8 1i @10,2 8 -i9uu1 w -i9uft @h,2 @x,2 c @x,2 -k11zt -a 1g 7 k @20,3 -2l @20,6 w @b,3 -j @6,2 -k1179 -b k @1x,3 9 \
@7m,3 @10,1 @7m,3 @b,3 -j @b,2 -jznfd -b 7 k 1i @p,1 -26 @2,1 l @5,2 d @5,2 k 1i @1m,1 a @2,1 l @5,2 e @2,1 m n 5 1g 8 1h @7p,2 -2y @7p,1 @7u,3 -a @5,1 w \
1h @6e,2 -i -jzom5 @6u,4 @5,1 w 8 1i @i,2 -19 @i,2 @n,5 1i @i,2 -j @i,1 x -jzo7x -b 1g k @x,3 -u @7g,5 @x,2 @18,4 @1ay,2 @l,2 k 1i @4,1 -e @2,1 m @5,2 e \
@2,1 @25,3 q 8 -i8hgf -33 @7c,6 11 @b,3 -o -jzp0f 11 @b,5 1g @7c,3 -15 @2,1 12 @7b,2 q @h,1 d @5,1 x 1c 4 w 1d 7 x @e4,3 -7x @1hh,7 @b,3 -j @6,2 @b,5 x \
@ef,4 @1hh,3 @e4,4 @b,3 @1hs,4 @1i3,3 x 7 x @e4,3 -34 @v,1 x @5,2 -c @5,2 @b,3 -k @b,7 x @ef,5 @e4,6 @b,3 @6i,2 x @6i,2 1d 7 10 1e @1h9,2 -2m @1hp,6 \
@2v,3 @6,1 -j @6,1 y @5,2 -d @5,2 @n,2 g -lquzb @1hp,4 @5,1 @1he,2 y 1e @1hk,2 -j @6,2 -lquzd -c 7 10 1f @s,2 -2a @13,2 -ls8r9 -c 1f -lqu6t e @5,1 l @e,2 \
@j,1 b @2,1 m @5,2 e @5,2 n w 1d x @ep,3 -2z @ep,4 @1he,3 @f0,5 x @b,5 x @ep,3 -1c @c,7 1f -jy9nh -i @2,1 m 1d 10 1e @1h8,2 -u -lphlp y -lph7h -c 1e @3,1 \
g @2,1 m 10 1f @4,1 -f @6,2 @2,1 f w 1d q x @6t,1 -2i @6v,2 @1ha,5 q @8,1 -q @6y,2 1d @1h4,2 -3 -lo3tt y q -lphzz c @5,1 z 4 w 1g 7 x @c1,3 -7d @c1,1 x \
@b5,1 -c 1h @ba,3 m x 1h @58,1 a @2,1 l @5,2 e @2,1 m 7 x @bs,2 -29 @i,2 @m,2 x @bm,1 @dh,2 10 1g 7 10 1h @4b,1 -24 @2,1 m @2,1 e 10 @47,1 x @2,1 10 7 10 \
@9,1 -1q @2,1 10 10 -ls9jt @5a,2 11 n w 1g x 1h @af,1 -2f @am,2 @5,2 f @am,2 @b0,2 -f @2,1 11 1g 10 -lqvrx -7 @2,1 12 @5,2 8 @5,2 w 1g @39,2 -2k @39,1 y \
@5,2 @ac,2 y 1g @39,2 -3 -lpie9 z -lpi01 c 12 2 1c 13 @mc,4 @1c2,2 -8a @1c7,7 @b,2 @1aw,2 -jwx2d @1aw,4 @5,2 8 1f @1cu,4 v 14 -i73oj -9 @5,2 @b,2 @i,1 -h \
@i,1 @156,4 @5,2 @mc,3 @8,2 -1q @10,6 w @b,3 @o,8 k @10,3 -1b @c,7 1f -jwwo5 -h @2,1 @ot,3 16 8 -i5pwn -3b -jwxgn 12 8 -i4bqh -7 @1bg,3 @b,2 -o @b,3 \
-i5qax -6 -jwxux 12 @n,2 k @a,1 -13 @1c3,4 @n,2 14 16 @a,1 -p @h,1 w 13 @hi,4 @2v,2 -3h @30,5 -i742t w @b,2 -jyb8j @2c,4 @5,1 @20,3 8 1i @i,2 -1b @i,1 x \
-i73ol -9 1i -jyb8l e @2,1 o @hc,3 @5,1 -w @2,1 n 1h @2j,1 f @c,2 k @3,1 -g @2,1 @1k,3 @2f,3 -2p @2f,4 -7 @1y,1 14 16 -jyc13 -o @23,2 @h,2 @e,1 -2 @6,1 y \
@5,2 f @5,2 1c 13 @c3,4 @3z,2 -4k @19z,4 1e @3,1 g @41,2 x @47,2 -g @2,1 o @1q,2 1d 10 -lo485 -7 @2,1 14 @5,2 7 @2,1 15 w 1d @19s,2 -2s @19s,2 @1d,2 e \
@5,1 y @b,2 -lmqg7 0 -lmquh z -lmqg9 e 13 @93,3 @2k,1 -2v @13,1 14 @5,2 8 @2,1 15 1g @10,1 -8 -lpisl 1d @2f,4 -1p @2a,1 z -jwxgp f 1g -lo50p y @2,1 1f 2 \
1c 19 @8k,4 @15t,2 -90 -i4cj1 @163,3 -8 @5,2 @b,2 -jvjor -f @14w,2 @151,3 -jvk31 w 8 1f @i,2 -1b @n,6 w 1f -jvjot -g @2,1 o @8e,3 @5,1 -w @7,2 @5,2 g \
@5,2 k @i,5 @2,1 h 5 1d @15m,3 -2y -ju5wv 15 @15m,2 -a -ju6b5 15 1b 8 -i4cxb -o -jvkhb 15 @8,1 -9 @k,2 @h,1 1 @6,1 x 1b @b,1 h @5,2 19 @7k,4 -i4c4t -3n \
-i5qp9 p 1h @18,1 f @2,1 p 8 1i @9,1 -g @b,2 -jwy99 g 1g k @c,1 -9 @2,1 15 k @9,1 9 @2,1 16 5 1g @14,2 -30 -jvkvl w @5,2 i @5,1 x @b,3 0 @1f,1 y -jvkhd i \
@15l,3 1d x @w,1 -3r @2,1 16 @5,2 7 @2,1 17 1d -llcod -8 -lmr8t 1f w 1d -ju5wx -1w @2,1 1f -lldgx 11 19 w 1g @i,1 -1j @2,1 1f @h,1 10 w 1g @14,1 -h @2,1 \
1i -lms1d 12"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block085
