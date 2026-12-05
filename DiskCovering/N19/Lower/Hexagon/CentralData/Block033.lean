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

/-! Deterministic central-range partition subtree with 2583 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block033
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (3 / 8), (117857142857 / 200000000000)], ![(723 / 800), (7 / 16), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨7932, String.intercalate " " [
  "1p 0 ut zk 1 d w 2 1x7stch5 36ujjmkg 0 8df 9vk 1 p 1s 2 y821pkh 1lf9rta8 0 gk7 jr4 1 1d 3k 0 wxr 13i8 1 2p 74 2 r83w6l5 19xtf1ts 2 7l0rnr7l cre66i9s 0 \
1u25 270g 1 2r 74 0 6nt 7wg 0 1uff 270g 0 1usp 270g 2 3tnwwrm3 6dp3394w 2 7mk53lvz @l,1 2 1j7wiaih 2jvmu3nk 1 1f 3k 1 2t 74 1 2v 74 0 gxh jr4 0 xob 13i8 \
0 1v5z @u,2 2p9 35s 0 y1l @9,2 1vwj @9,2 1w9t @13,2 7rxy539b @10,2 7qekp8kx @1o,2 d4z fsw 1 5d e8 2 rrhlj4h @20,2 ywa6e8n @2i,1 1 5f e8 1 5h e8 1 5j e8 2 \
1kanwzl5 @1o,1 2 3wctfiar @1x,2 1yk92pth @39,1 1 5l e8 1 r 1s 1 1h 3k 1 2x 74 1 2z 74 1 1j 3k 1 31 74 1 33 74 0 8qp 9vk 0 har jr4 0 yev @23,2 1wn3 @23,2 \
1x0d @3,2 ys5 @9,2 dvj fsw 0 1xqx @9,2 ho1 @l,2 713 7wg 0 zip @f,2 1 2 3 4 5 6 7 8 9 a -ltgz7 1eu b -ls2t0 r -ls305 e @8,2 -q @8,5 9 a c @a,1 -u @2,1 d \
@c,2 f @k,4 -r @8,2 s @8,2 8 d @a,2 -1h -lthdh r @5,2 -c @5,1 s @b,3 -h b -lthdg @l,2 f @8,2 -s @8,2 t -lthkl e 7 e 9 a f -nkoj7 -1p @2,1 d b -njad0 f \
-njak5 e @b,3 -r @b,7 9 a g @a,1 -u @c,6 f @b,3 -s @b,4 g @n,2 e d a @a,1 -1j b -nkoxg s @l,3 @k,2 @8,2 t -nkp4l @h,3 @u,2 -v @u,3 @c,1 @u,3 @k,7 f 6 7 h \
8 9 i -ls37a -36 -ls3ef e @5,2 1 @5,2 @b,3 -2 @b,7 8 9 j -ls3lk -s -ls3sp d @5,2 2 @5,1 e @b,3 -2 @6,2 @5,2 1 @5,1 f h 8 d @v,2 -1j @10,4 2 @5,2 @b,3 \
@1b,9 @16,3 -t @10,4 @1b,3 @b,3 @1b,5 @b,3 7 h e 9 i -njara -1q -njayf f @5,2 1 @5,1 @b,4 -2 @6,2 @b,4 f e 9 j -njb5k -t -njbcp e @5,2 1 @5,2 @b,3 -1 \
@b,6 f h e d @v,2 -1k @10,4 2 @5,2 @b,3 @1b,9 d @1b,9 f @b,3 -2 @b,7 5 6 k 8 l @82,2 -4n @8g,2 @5,2 -d @5,2 @b,3 -h @6,1 t @b,5 8 m @7,2 -14 @c,3 -luvjn \
@c,3 @b,3 @n,4 @b,1 -e @5,2 k e l @6z,2 -1c @6z,5 @77,3 -nkoxh t @e,3 -i @e,2 u @7x,2 @e,5 e m @7,2 -15 @7,2 a -nm33n -e @5,1 u @b,3 -i @6,2 @b,2 -f @5,2 \
6 k h 8 l i -lthrq -2s @6e,2 -lthrr 2 @8,3 c @6r,3 @5,1 1 -lthyv f 8 l @6r,7 @7r,2 e @b,3 @6r,8 h 8 m @13,1 -1j @2,1 g @5,2 c @2,1 f 8 m j -lti60 -e @j,2 \
-lti61 2 @8,3 c @w,3 @5,1 2 -ltid5 e k h e l i -nkpbq -1r @7n,3 @5,1 1 -nkpiv @b,4 @6c,2 @b,3 0 @b,1 f e l @6c,4 f @7n,5 @b,3 @6c,2 @b,5 f h e m @v,2 -1l \
@v,2 -nkpbr 1 @8,3 c @8,4 e m j -nkpq0 -e @76,3 @5,1 2 -nkpx5 @b,4 @15,4 @5,1 @15,3 4 5 n 7 o 9 a p @54,1 -54 @2,1 e @f9,6 @b,2 @em,2 @b,5 f 9 a q @a,1 \
-w @c,4 @e4,4 @b,2 -t @b,6 f o d @10,3 -1l @d,3 @77,1 @fx,4 @n,2 @7f,5 d @18,7 @fc,3 f @18,7 @fn,4 7 r 9 a s @c,1 -1q -pbw37 e b -pahx0 g -pai45 e @b,3 \
-t @b,6 f 9 a t -pahir -w @2,1 @c,6 a t @l,1 -u @n,7 r d @10,3 -1m @d,7 @b,3 @o,4 -pbwhg h @b,2 d @10,3 -x @n,6 g @b,3 -v @n,7 n 7 h o @f4,3 -38 @dt,7 \
@ff,5 @fq,3 0 @5,2 o @ff,a f @b,3 -2 -nhws9 @7s,7 o @f4,3 -1l @1b,7 @ff,5 @1b,7 @ff,5 @10,6 @ff,5 @b,3 0 @5,2 7 h r 9 i -paiba -1r -paiif f @5,2 1 @5,2 \
@b,3 -2 @b,4 0 @5,2 r 9 j -paipk -t -p94c9 f @5,2 1 -paiwp f @b,3 -2 @b,7 h r d @v,2 -1n @1b,7 @b,3 @1b,5 @b,3 r d @v,2 -u @v,2 @10,5 @b,3 -2 @6,1 g @5,2 \
0 @5,2 5 n k o @gd,3 -4v @gr,7 -t @fq,2 @gr,8 @e,3 -u @e,1 v o @gg,3 -17 @gg,4 @gr,d v k r l a @75,1 -1d @75,2 u -pbwol f @8,2 -u -pbwhh v @e,3 -i @e,4 g \
@8,2 -v @e,2 r m @7,2 -17 @7,1 u @5,2 -f @c,2 @b,3 -i @6,2 @5,2 -g @5,1 w n k h o @fs,3 -2u @g3,5 @75,2 l @70,6 @b,3 f o @g3,5 @8b,6 @g3,c o @fv,3 -1m \
@g3,7 d @8,4 o m @p,2 -f @fs,6 g @b,3 -3 @b,7 k h r l @6e,2 -1t @6j,3 -pbwvq @7u,2 g @b,3 -3 @6,2 @b,5 r l @6u,a @b,3 @6u,8 h r m @v,2 -1o -pbx2v g \
-pbwvr 0 m @3,1 d @2,1 g r m @m,2 -e @r,3 -pbxa0 @r,3 @b,3 -3 @6,2 -pbxa1 1 3 4 u @zk,4 v w x -lqpff -7u @2,1 8 x y -lqpfe 6 -lqpmj e @8,1 -6 z -lqpto 6 \
w -lqq0t e @2,2 v w 10 @d,1 -14 -ls3zv 8 @5,2 6 @5,1 7 @k,2 7 @k,5 9 v c @13,3 -18 @13,2 @5,2 -6 @5,2 @b,3 -8 @b,7 z c @y,1 -8 @2,1 e c @y,1 0 @1k,3 c 10 \
@j,2 -14 @o,4 -7 @5,1 f @b,3 @z,5 @b,3 @z,b 8 d v w 11 @2e,1 -1x @2l,2 @5,2 @2l,2 8 @35,3 @32,4 12 @a,1 -q @c,2 @5,2 @h,4 -ls4e4 @h,3 d v c @u,2 -u @z,3 \
y -ls3zu @47,2 f @8,1 -7 @3n,3 @1o,2 @47,4 c @10,2 -15 @15,9 7 @h,2 7 e 9 v f x y -nhwze -1q -nhx6j e @5,2 -6 @5,2 @b,3 -8 @6,1 f @5,2 -7 @b,2 z f -nhxdo \
-7 @2,1 e f -nhxkt 0 @2,1 e v @3v,3 @j,1 -15 @z,7 @b,3 @z,2 @b,6 @z,3 -8 @2,1 f @z,5 9 v g @1o,3 -19 @1o,6 @2a,4 @10,9 g @10,4 g @1z,5 g @1o,3 -16 @2n,7 \
@1z,5 @1a,6 @z,b e d v f 11 y -njbju -1z @l,2 -njbjv -7 @8,3 7 @14,2 @8,1 -6 z @s,1 6 @2r,2 @2,2 e v f 12 @d,1 -16 @2,1 8 @5,2 6 @5,2 z -njby4 7 @j,2 d v \
g @10,3 -v @10,4 @8,3 6 @1g,4 @18,2 @o,3 v g @10,2 -s @15,8 @h,4 6 7 13 8 9 14 w -lqq7y -3c @2,1 e w -lqqf3 0 @2,1 e @b,3 -d @2,1 f @b,2 -1 @2,1 f 9 14 c \
@a,1 -g @c,2 c @c,4 @b,3 @n,2 e @b,2 @y,2 f 8 9 15 w -lqqm8 -1a -lpc1s f w -lpc8x -1 @2,1 f @b,3 -d @2,1 f w -lqqtd @b,3 9 15 c @l,1 -g @n,2 c @n,5 c \
@n,4 @b,5 13 8 d @2c,3 -1y @2c,7 14 @1z,2 @8,2 f @2v,2 d @2k,5 @29,6 @2k,5 @2v,6 8 d @2k,4 @29,4 0 @2,1 e @b,3 -c @2,1 e @b,5 d @29,3 -g @29,3 @n,5 @b,2 \
@n,3 @b,4 f 7 13 e 9 14 f -nhxry -25 @2,1 e f -nhxz3 0 @2,1 f @b,3 -d @b,7 9 14 g @a,1 -g @2,1 f g @a,1 -1 @n,3 @b,2 @n,2 @b,3 @n,2 e e 9 15 f -ngjls -1a \
@2,1 f f -ngjsx 0 @2,1 e 15 f -nhy68 -c @2,1 e @b,4 @58,3 g @l,1 -g @n,2 g @a,1 -1 @c,2 15 g @l,1 -d @2,1 @b,3 @n,3 13 @4o,3 @2c,2 -20 @2n,8 @1z,2 @8,2 \
@2,2 @k,3 @2k,7 @29,3 @k,3 @j,2 @4f,3 @23,2 -v @23,3 -nhydd 0 @2,1 f @b,3 @1r,3 @b,4 @n,3 @23,2 -g @23,3 @n,5 @2e,6 @9,1 -1 @b,2 u @1c2,4 v w @h3,1 -56 \
@2,1 e @h5,2 e -ls4l9 e @b,3 @iq,2 @b,6 l v c 16 @il,4 @5,2 @hy,6 @t,3 c @9,1 -r @t,4 f @b,2 8 m @16,3 -1j @16,6 f @b,3 @o,5 @b,3 m @10,3 -v @10,7 @1b,a \
f k e l v f 16 @dj,1 -1s @dl,2 @5,2 @ev,8 v @eg,2 @e6,2 e @b,2 f -njc59 f l v g @o,2 -v @t,d g @t,9 e m @16,3 -1l @d,7 @1h,8 g @b,2 m @10,3 -w @n,8 @1b,7 \
@n,3 6 k 13 8 l @d7,2 -3d @fz,3 -ls4se 2 @5,2 @b,3 -2 @d3,3 @b,1 1 @cx,3 l @cm,3 -v @cm,6 f 15 @et,2 @5,2 l @cg,3 -2 @cr,4 -1 @h,5 @8,2 f @2,2 13 8 m \
@1a,2 -1z -ls4zj @1q,4 @5,1 f @b,3 -2 @b,7 8 m @y,2 -v @du,3 -ls56o 2 @10,2 @b,3 -2 @1e,4 @b,2 e k 13 @2r,3 @ah,1 -1s @b6,4 2 @ar,2 @b,3 @dh,2 @ax,3 @b,2 \
f e l @am,3 -w @am,6 f 15 @a9,2 @5,2 l @6,2 -2 @b,4 2 @5,2 13 e m 14 -njcce -1m @1h,3 @5,1 1 -njcjj @2t,3 @6,1 -2 @b,4 2 @b,2 e m @v,2 -w @10,7 @b,3 \
@1b,8 4 u @1gb,4 v p @q8,3 -58 @pk,7 @si,a f z p @pk,4 p @qj,5 p @qj,5 @si,b @z,7 @y,2 @w,2 @po,3 9 v q @sf,a @1w,d q @1w,4 q @1w,3 f v q @1l,3 -17 @1w,4 \
@o,3 @1w,e @t,2 o d v p 11 @b2,3 7 @5,2 7 @qe,7 v p @qq,2 -t @qv,4 @h,8 d v q 11 @1e,2 -w @t8,5 -nhwzf @12,9 q @12,f 7 r 9 v s @3m,3 -1r @wc,9 -p94je -8 \
-p94qj f @5,4 g z -p94xo -8 -p954t f v s @3g,3 -t @o,2 @1u,1 -7 10 @l,2 6 @l,2 -p94jf -8 @n,2 8 @n,2 9 v t @16,3 -w @16,2 @g,1 -7 x @3,1 7 @2,1 8 @l,5 v \
t 10 @a,1 -u @c,2 @5,2 @h,8 r d v s @3g,2 -1n @2z,2 11 @h,1 6 -paj3v @10,7 s @3l,6 @f,1 @h,8 d v t @u,2 -w @d,2 @5,2 7 @z,8 t @9,1 -u @2,1 f @b,2 g @b,2 \
n 7 13 o 9 14 p @cp,1 -3f @nw,2 p @og,5 @b,2 -e @b,7 9 14 q @oj,4 q @n,5 @b,2 @n,3 @b,5 o 9 15 p @r3,4 p @qg,5 p @o2,4 @b,2 @r3,5 q @r3,4 q @n,3 g 15 q \
@l,1 -e @b,4 @r3,4 o d @fb,2 -21 @29,2 e @r0,5 @5,2 @e,3 @ed,4 @fu,4 o d @1r,3 @fu,3 p @fu,8 @ql,3 @6,1 @q4,3 @ej,5 7 13 r 9 14 -p95by -1s s @13,2 -p7qyn \
f @8,2 -e -p95j3 @3z,3 @6,1 -1 @6,2 @5,2 1 @5,2 r 9 15 s @2n,1 -v -p7r5s f -p7rcx 0 15 -p95q8 1 @5,1 @3e,3 @b,1 -1 @6,1 g @5,2 @b,3 13 r d @y,2 -1o @13,4 \
2 @5,2 @b,3 @1e,9 d @16,2 -v @v,2 @1b,3 -p95xd g @b,3 -2 @1b,3 @b,4 u @1n2,4 v p @pb,2 -51 @pg,4 @c2,4 @pg,5 p @8x,3 f @q9,7 q @o,2 @ot,2 8 @s,2 @ok,3 \
@d9,4 @9,1 -u @q,4 @ov,3 o m @13,3 -1m @p8,7 @1e,5 @q6,8 @10,2 @q6,5 @c,2 g @1b,b k r l v s @c,1 -1t @ae,1 e z -paji4 @ae,2 g @b,3 @ap,4 @b,2 -pajp9 f l \
@b1,3 -x @c,5 @n,3 @b,2 -v @b,4 h @d5,3 m @10,3 -1o @10,6 @1b,4 @o,6 @1b,2 m @1b,9 @n,3 @1a,2 @8,2 w @8,2 n k 13 o @pd,3 -3h @9j,4 1 @5,1 g @b,3 @9u,5 \
@b,3 o @p7,3 @o7,8 @pi,c o @p7,3 -1n @p7,7 @pi,b o @pi,5 g @5,2 1 @pi,5 @az,8 k 13 r l @92,2 -1u @9i,7 @b,3 -2 @6,1 g @9i,4 g r l @92,2 -w @92,1 @9i,3 2 \
@5,2 @b,3 -1 @b,7 13 r m @v,2 -1p @10,3 -pajwe @10,3 @b,3 @1b,4 @b,4 r m @v,2 -x @ad,2 @ai,5 @b,3 -2 @b,7 2 3 17 5 6 18 8 19 @2ex,2 -bh @2fd,5 -luvxx t \
@b,3 -i @2fd,5 @b,1 u 8 1a @7,2 -15 @i,2 @n,5 @b,3 -i @i,2 @n,4 t 18 e 19 @1y0,2 -1d @2f7,5 -nm3hx u @b,3 @1yg,5 @b,3 e 1a @7,2 -16 @7,2 @c,5 @b,3 -j \
@6,1 v @1z3,3 @5,2 6 18 h 8 19 -lthrr -2t @2em,2 @5,2 b @5,2 8 19 -lti61 -e @2,1 g @5,2 c @5,2 h 8 -luwc7 -15 @2,1 r 8 1a @2ey,2 @c,2 @5,2 @h,3 18 h e 19 \
-nkpbr -1e @2,1 g @5,2 c @5,2 e 19 -nkpq1 -e @2,1 g @5,2 c @5,2 h e -nm3w7 -16 @2,1 s e 1a @a,1 2 @c,2 @5,2 @h,2 h 5 6 1b 8 1c @3w,2 -4d @4c,7 @b,3 @4c,2 \
@4z,5 v 8 1d a -lwa43 -16 @4o,3 @5,1 @n,2 u @b,3 -k @i,2 @5,2 @5m,3 1b e 1c @3w,2 -1f @4c,7 @b,3 @4c,8 e 1d a -nnho3 @4z,4 @5,1 @n,2 v @b,3 -k @n,3 @5,1 \
@4z,4 1b @4c,3 -2t @4c,3 -luwqh 2 @2,1 s @b,3 -p @2,1 s @b,5 1b @3u,3 -z @3u,3 -nm4ah 3 @2,1 s @b,3 -q @b,7 17 5 n 18 o @7d,3 -4h @25o,2 @2e,5 @b,3 -j \
@b,5 @5,2 o @7d,3 -17 @31,7 @7o,b 18 r 19 a -pdann -1f @25n,3 @5,1 @25y,3 @b,3 -j @25t,2 @5,2 @25y,3 r 1a @7,2 -18 -pdb1x @n,4 @5,2 @b,3 -j @6,1 @n,4 \
@5,2 n 18 h o @7p,2 -2v @7u,4 d @5,2 o @7u,9 h h o @3n,1 -18 @h,1 t o @7u,7 d @5,2 18 h r 19 -pbwvr -1f @23q,2 @5,2 @23v,4 19 -pbxa1 -e @2,1 h @5,2 d \
@2,1 g h r @f,1 -18 @2,1 t r 1a @a,1 2 @h,2 @g,2 5 n 1b o @7a,3 -44 @3y,7 @b,3 @6y,2 w @b,5 o @7a,3 @4w,4 @7a,3 w 1d @n,6 @b,1 -g @5,2 1b r 1c @3t,2 -1g \
@49,6 w @b,3 -k @49,6 x r 1d @7,2 -19 @c,3 -pep83 @c,3 @b,3 -l @6,2 @b,5 n 1b @49,3 -2w @7y,2 o @41,1 3 @2,1 t @b,3 -r @b,3 @89,3 t 1b h r -pdbg7 -10 \
@2,1 u r @3q,3 u @b,3 -t @b,3 -pdbuh 3 @2,1 u 3 17 u @hw,4 v w -ltikb -7j @2,1 @1jq,7 @8,1 -r @8,2 t @1jn,2 19 v c @a,1 -w @k,6 f @b,3 -s @b,4 g @b,2 8 \
1a @x,2 -1l z -ltiyk u @15,5 -ltiyl t @e,3 -i @e,4 f @8,2 -s @e,1 u @in,3 @1j5,3 -1f @ud,7 v f -nkq4b -s @2,1 @ta,6 19 @1j5,3 -x @n,8 g @l,1 -t @2,1 \
@ta,6 e 1a v @a,1 -1m @a,2 u @l,3 @17,2 -nkqil u @e,3 -i @e,4 g @8,2 -u @e,1 @jh,3 13 8 19 @1i3,2 -2z @1i8,7 @b,3 @1ij,9 19 @1ie,2 -v -ls5dt @1ij,3 3 \
@5,2 @b,3 @1ij,4 @1iu,2 @b,1 f 13 8 1a @v,2 -1l @v,2 @10,5 @b,3 -3 @b,7 8 1a @v,2 -w @v,2 @10,5 @b,3 -2 @b,7 18 13 e 19 @sf,2 -1u @sf,2 @sk,5 @b,3 -3 \
@6,1 g @1io,5 @2c,3 -njcqo -v @sk,3 @5,1 2 -njcxt f @b,3 @u6,4 @b,4 13 e 1a @u6,3 @10,7 @b,3 -2 @6,2 -njccf 2 e 1a @s,2 -g @s,2 @x,5 @b,3 -2 @b,7 u @me,4 \
@7n,2 -4x @7n,2 @5,2 -d @86,2 @b,3 -i @6,1 v @5,2 -e @g,2 8 1d @7,2 -16 @n,3 -lux4r @n,2 u @b,3 @n,2 @b,6 @me,3 @6t,2 -1g @6t,2 @5,2 -e @7c,2 @b,3 -i \
@b,6 @me,3 @7,2 -17 @i,2 @c,5 @b,3 @n,5 -f @5,1 w 6 1b 13 8 1c -ltjcv -30 @2,1 g @5,2 d @2,1 h 8 1c @5t,2 -h @5t,2 -ls56p 2 @8,3 d @8,4 13 8 1d @m,1 -17 \
@2,1 i @5,2 c @t,3 1d -ltjr5 -g @2,1 h 1d @l,1 c @5,1 i 1b 13 e 1c @4z,1 -1h -nkqwv h @5,2 d @5,2 e 1c @56,5 -njcqp 2 1c @3,1 d @2,1 h 13 e 1d @j,1 -18 \
@2,1 i @2,1 c e 1d @i,2 -nkrb5 h @5,2 d @5,2 17 u @nw,4 @15w,3 -52 @159,7 v p @bc,2 @ca,6 g 19 @15w,3 -y @n,6 @by,4 @8,2 v @8,2 o @cg,3 -1o -njby5 @54,6 \
@b,3 -j @b,1 w @4s,5 @oh,3 @14i,2 -1g @14i,2 v @14q,3 -pbxob -v -paji5 w @e,3 -i @6,2 @b,2 -g @5,2 r 1a @7,2 -19 @c,4 -f @5,2 @b,3 -j @b,7 n 18 13 o \
@b4,3 -32 @a4,6 g @bf,a @ow,3 @51,2 @15l,4 @9w,3 g @b,2 @15l,5 @b,2 @15l,4 @b4,3 -1o @v,2 @60,1 1 1a @63,2 @2,1 h o @b9,5 g @5g,1 1 1a @3,1 e @63,2 18 13 \
r 19 @13c,2 -1g -pak3j g -pajwf 1 19 @3,1 e @2,1 @py,3 @133,2 -h @133,2 -pakap 2 19 -p95q9 e @5,1 h 13 r 1a @j,1 -1a @l,2 @5,2 @q,4 1a @g,1 -g @i,2 @5,2 \
@n,2 i u @pz,4 @5b,2 -4r @5b,2 @5g,5 @b,3 -j @b,7 o @av,3 -19 @c,7 @b,3 @n,8 @pz,3 @58,2 -1h -pby2l @60,4 @5,1 x @b,3 -j @b,4 -f @b,2 r 1d @7,2 -1a @c,7 \
@b,3 -k @6,2 @y,5 n 1b 13 o @av,2 -33 @b0,5 @2,1 i o @as,2 -g @4p,2 @5,2 @4u,3 13 o @k,1 -19 @2,1 u o @am,1 2 @b,1 v @z,2 r @44,1 -11 @2,1 v r @4q,2 @2,1 \
v 13 r -pbygv -t @2,1 @b,5 w 1 2 1e 4 5 1f 7 1g 9 a 1h -pahir -br @3dk,8 1h @3dk,8 g 9 a 1i @l,1 -x @n,4 @3cl,3 a 1i @3cw,5 @b,3 g 1g d @10,3 -1o @d,6 \
@364,4 @35y,3 @l,2 d @x,3 @3e4,5 @k,5 -v @k,2 v @k,2 7 1j 9 a 1k @1s,1 -1t -r1p2r f b -r1ph0 h -r1po5 f a 1k @n,2 -r33n7 e @b,4 g 9 a 1l @l,1 -y @n,6 g a \
@k,1 -w @8,2 v @8,2 1j d @x,3 -1p @d,1 @l,9 -r341h v d @6,2 -i -r1ph1 w @5,2 -g @b,1 w 1f 7 h 1g @3d5,3 -2v @3d5,6 g @3dg,a g 1g @3d5,3 -u -p94c9 @350,5 \
@3dg,4 -1 @3dg,4 @35b,4 1g @3d5,3 -1o @3dg,c g @1b,6 @3dg,m 7 h 1j 9 i -r1pva -1t -r1q2f g @5,2 0 @5,1 f @b,3 -1 @b,4 @5,3 1j 9 j -r1q9k -u -r0bw9 g @5,2 \
0 -r1qgp g @b,3 -1 @b,1 f @b,3 @g,2 h 1j d @v,2 -1q @1b,6 g d -r1pvb -2 @2,1 @5b,3 @p,2 -e @10,2 @15,5 @b,3 -2 @6,1 h -r1q9l 0 5 1f k 1g @3dz,3 -4o @7h,3 \
@3dz,4 -w @17e,2 @e,3 @17p,4 @3dn,4 1g @3dz,3 -19 @c,6 @3ea,6 @b,3 -h @5,1 x k 1j l @6q,2 -1f @6q,2 @6v,5 @b,3 -j @6,1 x @5,2 -h @b,2 1j m @7,2 -1a @c,6 \
x @b,3 @n,2 @y,3 @b,3 1f k h 1g @3ct,3 -2w @3ct,7 @b,3 @7t,3 -pbwvr 1 1g @3cq,3 @3bz,2 @6f,5 g @b,3 @3bz,3 -paipl 1 h 1g @3cq,2 -1a @18v,2 @5,2 e @5,2 1g \
m @g,1 @190,2 g @5,2 e @5,2 k h 1j l @5b,1 -1f -r34fr g @5,2 e @5,2 1j l @52,1 -e @2,1 h @5,2 e @2,1 @6b,3 m @g,1 -1b @2,1 h @2,1 d 1j m @d,1 3 @f,2 @j,2 \
4 5 1m 7 1n 9 a @c7,1 -4j @bm,2 w @bm,5 @bg,2 @e,3 @bm,5 -h @5,1 x 1n @by,3 -1b @7,2 @4s,5 @c9,5 @b,3 -i @4g,2 7 1o @10,3 -1e @o,5 @5,2 9 a -sswmr -j \
-ssx11 y a -sub77 -i @5,1 x 1o @10,3 -1c @i,1 y @15,4 y d @i,2 -k @n,6 y 1m 7 h 1n @am,3 -2x @9h,2 @3y,1 -1 9 @3,1 f @9j,2 1n 9 j -r0bp4 -e @a8,2 @98,2 9 \
-r0bp5 f @44,3 1n @a4,2 -1c @l,2 @5,2 @q,4 d @4r,3 g @5,2 @n,3 7 h 1o @19,2 -1f @j,2 -ssxfb f 1o @13,2 @4s,3 -ssxtl f h 1o @e,1 -x @e,1 v 1o @55,2 @b,1 v \
5 1m k 1n @94,3 -4g @8s,7 @9f,a x 1n @94,3 -1b @9f,c @b,5 y k 1o @10,3 -1g @8,2 @5c,4 y l @4c,3 -sublh @4c,4 @5,2 1o @10,3 -1c @n,7 m @n,4 z @5,2 -j @5,2 \
1m k h 1n @85,1 -2z @33,1 v 1n @31,1 2 @2,1 v @b,3 -v @2,1 u @b,2 @3p,2 v k @3o,3 -z @3o,7 h 1o @l,1 -x -subzr @b,3 4 @b,1 w 1e 4 u @oh,4 v 1h @2hf,2 -7t \
@2gy,2 @2hk,b 1h @2hk,5 @g,2 @2fo,5 9 v 1i @r,2 -w @f,8 g v 1i @9,1 -v @2,1 @2ge,5 @jl,3 v 1h @z9,1 -1p @2gr,7 @b,3 @2h2,7 g d @10,3 -x @10,7 v 1i @26d,5 \
@b,1 @26d,2 @oz,4 v 1k @n,1 -1u -r0c3f f z -r0cho h -r0cot f @b,3 -v @b,6 g 9 v 1l @a,1 -y @2,1 g @c,5 @b,3 -w @n,7 1j d @10,3 -1r @d,7 v 1k @1y,1 -w \
-r1qnv @z,6 d v @1a,2 -r0chp w v @e,1 -g @5,1 x 1f 7 13 1g @2fe,3 -33 -p7qyn @24i,5 @2fp,5 @b,7 1g @2fb,3 -w @2fb,7 @2fm,a g 13 1g @2fb,3 -1q @25t,6 \
@2fm,6 @b,5 @5n,3 @24t,3 @2fb,7 @b,3 @1b,4 @b,4 7 13 1j 9 14 -r0cvy -1v -qyyin g @5,2 1 -r0d33 g @b,3 -1 @b,2 -r0cvz 0 1j 9 15 -qyyps -g -qyywx g @5,2 1 \
@5,2 9 -qyypt -1 @2,1 h 13 1j d @r,2 -1c @x,2 @r,1 1 d @3,1 f @2,1 @pd,3 15 -r0da8 -h @r,1 h -r0da9 0 d @r,1 g @5,1 g u @oq,4 @7y,3 -4t @7b,6 @89,4 \
@2dz,7 g l @7y,3 -y @7y,7 @2db,3 @17n,2 1g m @7,2 -1a @7,2 @5,2 @18m,3 @b,3 @18x,4 @5,1 @18a,3 @p5,3 @6n,2 -1f @6s,5 -r1r25 x @b,3 -j @6y,2 @b,5 1j m \
@7,2 -1b @7,1 @n,6 @b,3 -i @6,2 @5,2 -h @5,1 y 1f k 13 1g @2c8,3 -34 @64,7 @2cj,6 -p95bz @p5,3 @5w,2 -g @2au,7 @b,3 @2b5,2 h -p95q9 0 13 1g @2c2,3 -1a \
@u,2 @18l,2 m @x,1 @17v,3 1g m @j,1 -g @2,1 h @5,2 e @2,1 i k 13 1j l @5n,1 -1g @2,1 g @5,2 @5u,4 l @5k,1 -g @2,1 @5t,2 g @k,2 m @d,1 -w -r1rgf i @4,1 e \
1j @c,1 2 @2,1 w 4 u @p2,4 @b2,2 -4o @3z,3 @5,1 -h @5,2 @b,3 -i @b,4 @bd,3 1n @bp,3 -1c @4m,4 @n,3 @b,3 @n,4 @b,3 y @oz,3 @d,2 @5l,2 @1b,5 y 9 v -srjnf \
-i -srk1p y @5,5 1o @10,3 -1d @i,2 @5f,3 @5,2 d @n,9 z 1m 7 13 1n 9 @31,1 -36 @3k,2 9 -qyybj @9o,2 @ow,3 @9b,1 -g @a4,2 @9f,2 @k,2 @9y,2 -w @k,2 @48,2 1n \
@3n,1 1 @2,1 x 7 13 1o @a,1 -z -srkfz x 1o @o,1 1 -sq69t x @b,3 -x @b,3 @n,2 @b,1 y u @ob,4 @28,2 -4m @3d,7 @8l,5 @2o,3 @b,3 1n @8a,3 -1d @85,2 @8a,5 \
@b,3 -k @6,1 z @8q,4 z @ob,3 @8,2 -1h @10,7 l v -ssy7v -j @3j,2 @5,2 @3o,3 1o @10,3 -1f @10,6 10 m @i,2 -k -ssym5 @n,4 @5,1 10 1m k 13 1n @31,1 -38 @2,1 \
x @3o,5 @b,3 @41,2 w @b,2 @7o,2 x k @3o,3 -10 @3o,2 -srku9 2 13 @5,1 -1 @5,1 10 2 1e 17 5 1f 18 1g @2a8,3 -ar @2aj,4 @12j,3 @2aj,5 x @5,2 @127,3 1g \
@2a8,3 -1a @25c,3 @c,2 @5,2 @b,3 @26a,2 @b,6 18 1j 19 a -r4i7n @s4,2 x @5,2 @ss,3 @b,3 -k @rs,3 @5,1 @rs,3 1j 1a @7,2 -1b -r4ilx @n,4 @5,1 y @b,3 @n,2 \
@b,6 1f 18 h 1g @2ak,2 -2y @2,1 h @2ao,2 @8,2 -pbxa1 3 @11h,2 @2,1 e h 1g @c,1 -u @2,1 u 1g @d,3 u 18 h 1j @rz,1 -10 @sm,2 1j -r34u1 3 @2,1 u @b,3 -u \
@b,6 v 5 1f 1b 1g @29h,3 -4c @29h,7 @b,3 @295,2 y @3i,5 1g @29h,3 @45,4 -pep83 @c,2 y @29s,5 y @b,4 x 1b 1j 1c @32,2 -1h @3i,7 @b,3 -l @6,2 @45,3 @5,1 z \
1j 1d @7,2 -1c @c,2 -r5ws5 -h 1d -r4i7p d @2,1 h 1f 1b h 1g -pdbg7 -20 @29w,2 @3f,5 h @8,1 -u 1g -pdbuh y @2a4,2 1b h -r4j07 -11 @39,2 y @39,2 @8,2 -v \
-r4jeh y 17 5 1m 18 1n @5y,3 -3x @5y,7 19 @xw,2 @69,8 1n @5y,3 @yd,4 @2g,4 @b,3 -l @b,1 z @5,2 -j @b,2 18 1o @10,3 -1h @10,6 z 19 @yw,2 -l @z1,3 -svprn \
@zo,2 z 1o @10,3 -1e @i,2 @3a,1 -i 1a -svprp e @2,1 g 1m 18 @z4,3 -20 @2,1 v 1n @67,3 w @17u,2 -w @35,2 18 h @yv,1 -6 -suce1 z @5,2 -1 @5,2 5 1m 1b 1n \
@51,3 -3p @4p,2",
  "@1a,2 1c @3,1 e @2,1 g 1n @4v,2 -d @4v,2 @4z,2 1b 1o @f,2 -3 @9,2 @1t,2 1o @5,1 3 @5,1 v 1m @4r,3 -1k @1l,1 z @5,2 -1 @4o,1 10 1b h -svqk7 -7 @1l,1 10 \
@5,2 -2 @5,1 11 1e 17 u @ck,4 @p6,2 -74 @pm,6 x @b,3 @1xw,2 x @b,5 1g @1y8,3 -1b @c,3 @1yv,3 x @1yj,5 @b,6 @ck,3 @gd,3 @pb,4 @pm,3 @b,3 -j @hc,7 1j 1a v \
-r358b -1c @n,3 @5,1 @n,2 y @b,3 @ho,2 y @5,2 @n,2 z 1f 18 13 1g @1xh,2 -35 @ow,2 @1wv,2 @8,2 @or,1 1 @1wt,2 @2,1 f @h,2 @c,1 -u @1t1,2 1g @1sq,4 @t,2 1j \
@oj,1 -10 @2,1 w @oj,2 @h6,4 @b,2 @ow,2 x 1j -r1rup 1 @2,1 x u @ck,4 @32,2 -4i @1vf,6 y @b,3 @1vq,2 y @5,2 -h @5,2 1g @1w2,3 -1c @c,4 @n,3 @b,3 -l @b,7 \
@ck,3 @32,2 -1j @37,5 -r35ml z @b,3 -l @k6,3 @b,4 1j 1d @7,2 -1d @7,1 @n,6 1d -r358d -l @2,1 i 1f 1b @3i,3 -27 @3i,7 @b,2 -pbygv -u @2,1 w @b,5 @n,2 @3f,1 \
-11 @3c,1 y 13 -r360v @3h,2 z 17 u @cn,4 @5w,2 -40 @61,7 @b,3 @nd,7 10 1n 1a @7,2 -1e @61,7 @b,3 @n,4 @b,1 @n,3 @cn,3 @d,2 -1k @8,2 @od,5 19 -ssy7x -k \
@2,1 h 1o 1a -r1qnx -f @31,1 h -sucsd @cb,3 13 1n @2h,1 -1r @5y,2 @n3,2 @2o,2 0 @2j,1 10 @e,2 -ssz0f -5 @my,2 @5,2 0 -sszep 10 u @c8,4 @1q,2 -3u @1i,2 \
@14,1 -i 1c @3,1 e @4a,2 1n @4g,2 @1f,2 i @2,1 f 1b 1o @4,1 -3 @1l,1 x @5,2 2 @5,1 y @z,2 @1i,2 -1r @1i,2 @46,2 @1n,3 @b,2 @1n,2 @1i,1 11 @1n,4 11"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block033
