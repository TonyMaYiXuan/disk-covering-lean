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

/-! Deterministic central-range partition subtree with 3707 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block021
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (1 / 4), (616071428571 / 1000000000000)], ![(723 / 800), (5 / 16), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11334, String.intercalate " " [
  "1z 0 ut zk 1 9 w 2 40l3e3nt 6dp3394w 0 8df 9vk 1 h 1s 2 3z1py8zf @9,2 gk7 jr4 1 x 3k 0 wxr 13i8 1 1t 74 2 zkib2wt 1lf9rta8 1 1v 74 0 1u25 270g 2 \
7xbr6kmn cre66i9s 0 6nt 7wg 0 1usp 270g 0 1uff @c,2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 1 z 3k 1 1x 74 0 d4z fsw 1 1z 74 1 3z e8 1 3x e8 2 80ei29zf \
@10,2 gxh jr4 0 xob 13i8 0 1v5z @13,2 2p9 35s 0 y1l @9,2 1vwj @9,2 1w9t @1c,2 1mg6qdqh @19,1 2 82pk81zz @r,1 2 85sb3rcr @3,2 41qmgzo3 @2l,1 2 2195lgi5 \
@1o,1 1 j 1s 1 11 3k 1 21 74 1 41 e8 1 43 e8 1 23 74 1 45 e8 1 47 e8 2 7vsdqpy9 @x,1 1 13 3k 1 25 74 1 49 e8 1 4b e8 1 27 74 1 4d e8 1 4f e8 2 439zwuch \
@1i,2 108qfrkz @3r,1 0 8qp 9vk 0 har jr4 0 yev @2c,2 1wn3 @2c,2 1x0d @3,2 ys5 @9,2 dvj fsw 0 1xqx @9,2 ho1 @l,2 713 7wg 0 1y47 @9,2 1yhh @3,2 zip @l,2 \
1yur @6,2 e8t @o,2 1 2 3 4 5 6 7 8 9 a -ljq6b 17p -ljqkl n @5,2 -9 @5,2 @b,3 @6,2 o @5,2 -a @5,2 8 b @7,2 -12 @n,6 o @b,3 @i,3 a c @6,2 @2,1 e d -ljqkk a \
-ljqrp c 7 e @16,3 -1e @16,7 @1h,7 f @u,4 @8,1 a e b a g @8,1 -13 @2,1 f @a,2 @8,3 -b @8,2 @1c,5 b @u,3 -m @1o,6 d @b,3 -n -nccar @b,3 b @n,2 6 7 h 8 9 \
-ljqyv -39 @2,1 e @5,2 e @2,1 f 8 9 -ljrd5 -k @2,1 e @5,2 f @5,2 h 8 b @g,1 -12 @k,2 @5,2 f @5,2 8 b @g,1 -j @i,2 @5,2 @n,3 7 h @16,3 @o,3 @5,2 @o,2 f \
@16,3 @1b,7 f h @16,3 -13 i -ljqyu e -ljr5z c @8,2 3 @8,4 d @1c,3 -w @1h,6 f 5 6 j 8 k a l @39,1 -41 @58,7 @b,3 @3v,7 c k @5v,3 @c,8 @b,5 @4u,6 8 m a l \
-ll4qr -1f @2,1 @d,6 @b,3 -m @2,1 @z,6 m a c @c,9 @b,4 n @c,2 @2,1 7 @e,2 4 @e,2 j e k @6m,3 -1f @23,8 @b,2 -m @6a,4 @6l,3 k a f @a,1 @6m,2 @22,7 @b,2 \
@n,4 -nccp0 @n,3 e m a g @b,1 -1g @7a,7 a g n @10,3 8 @5,2 7 @2,2 @u,2 3 @u,2 m @1h,4 o @u,2 @f,4 4 -nccw5 c a f @w,4 7 @5,2 8 @w,5 @h,1 d 6 j h 8 k \
@6h,1 -3a @6p,5 k @6,2 2 @6n,2 @5,4 c 8 k @6s,2 p -ljrd4 f -ljrk9 c @8,2 3 @8,2 e @8,2 h 8 m @p,2 -1e @p,2 @u,5 @b,3 @15,9 m @v,2 -v @v,2 @5,2 2 @5,2 \
@b,3 3 @b,6 d j h e @26,3 -1g @11,7 @b,3 3 @1n,6 d e k @w,2 -w @11,7 @b,3 @6,3 @1n,5 h e @2c,3 @1b,8 @b,3 @1b,4 -ncd3a @1b,4 @2c,3 @1b,5 @2h,3 @2n,b 4 5 \
q 7 r 9 a s @7w,1 -4e @fb,4 @8,3 -a @84,7 9 a t @8g,9 a t @6j,3 @7r,6 r b a s @84,6 @o,4 @b,2 @o,4 @72,1 @o,3 b @10,3 @94,5 @8r,4 @1b,4 f @9f,3 @7p,2 7 u \
9 a v @c,1 -1f @p,8 @b,2 @1c,6 @p,2 9 a w @11,6 @c,2 c @b,3 -o @b,6 d u b @10,3 -1i @1p,7 @b,3 @o,7 c b @1b,a d @1b,5 @1y,6 q 7 h r @hj,2 -3b @ho,5 @gy,5 \
r @hm,2 @gy,3 @5,2 g @j2,3 r b @j,2 -14 @7d,7 @b,3 @8o,8 r @hx,3 @b5,5 @8,2 @b5,5 d 7 h u @1r,2 -1f @1r,5 9 @8b,2 @13,2 d @5,2 1 @5,2 u @22,9 f h u b \
@j,2 -15 @94,5 -ncdaf d @b,3 3 @6,2 @z,3 @5,2 u b @9f,4 @af,6 @b,3 @9f,2 d p -ncdhk @9f,3 5 q j r k @7v,3 -4k @5j,8 @b,2 @5j,8 k @7v,b @b,3 @6u,8 r m a s \
@gq,2 -1h @g9,2 @5,2 @ha,5 @gv,2 d a s @gq,2 @v,2 @gv,8 @hc,3 m a t @u,2 @hd,3 @5,2 @hd,8 a t @z,4 @iq,8 @1g,3 j u k @8j,3 @1z,2 @87,7 @8u,a k @8u,e -p \
@b,6 e u m a v @27,2 -1j @2c,9 @3b,4 v @3b,7 @2c,2 8 @h,5 m a w @u,2 @i,3 @z,b w @u,2 @1u,2 @3b,5 @z,6 q j h r @ig,3 -3d @ir,9 @90,3 @8c,6 r @ir,5 @81,6 \
@b,3 @81,4 @hg,4 h r m @v,2 -1i @a0,4 @10,3 @b,3 @6,3 @1b,6 @ir,8 @10,3 m @97,2 @ir,4 @9c,2 -ncdop d j h u @2c,3 -1g @ad,7 @2n,4 @1c,7 u k @w,2 -x @ad,7 \
@b,3 3 @17,2 @1c,5 h u @2c,3 -1j @10,7 @2n,b u @2c,3 -w @10,7 @2n,4 @b,7 3 4 x @12n,4 y -jr5mz -8d -jr619 n @5,2 -8 @5,2 9 y -ljrrf -9 @6,1 o @5,5 8 b \
@7,2 -13 @c,6 n @b,3 -9 -ljs5p @b,4 @5,2 7 e @10,3 -12 @o,4 -a @d,2 @b,3 -8 @o,4 @b,3 e @1b,4 @10,7 @1b,8 @n,2 p 6 7 z 8 -jr6fj -32 @2,1 t 8 -jr6tt -6 \
@2,1 u z 8 b @a,1 -o @2,1 f @5,2 f @2,2 @h,2 -m @2,1 v 7 z e @h,2 9 @3,1 v -ljsjz e e @d,1 -l @f,2 z e @r,2 -p @c,1 f b @3,2 @2,2 e b @i,3 f @5,2 g \
-ljsy9 f x @10w,4 @26,2 -44 @2m,7 @b,3 @2m,4 c @2n,2 @2,1 f @8,1 9 8 m y l @40,2 @2,1 e @a,1 a @8,3 @i,3 10 -ljs5o a -ljsct c m @u,3 -m @c,4 9 @c,2 @b,3 \
-l @b,7 j e @1o,3 -1f @1o,3 g @1u,2 @1o,4 @22,5 p y f @22,5 a e m @o,3 -14 @17,6 d @b,3 @1t,7 d m @x,3 @c,8 @b,8 @2s,3 6 j z 8 k @4v,1 -3f @5m,2 k @4v,4 \
8 k @5s,3 f @5,2 f @4x,2 z 8 m @g,1 -13 @i,2 @5,2 @n,4 m @n,3 g @5,2 f @5i,2 j z e @16,2 @o,3 @1b,5 e @16,2 -l @j,2 k @3,1 @66,3 z e @16,2 -14 11 -ljsjy \
f -ljsr3 c @8,2 3 @2,1 g e m @j,1 -m @n,2 @5,2 @1e,3 4 x @ww,4 @6x,4 p @98,5 @bh,4 @9j,7 r @9v,3 -14 @c,7 @a6,5 @y,6 7 u @10,3 @au,2 @1b,b @b,3 -b @5,1 q \
u @10,3 -16 @7,2 @c,5 @b,3 @t,2 @b,6 q 7 z r 9 @37,1 -35 @3z,2 @5,2 g @5,2 r @36,1 @43,2 v z r @am,2 -q @ar,4 @h,4 b @i,3 f @5,2 @4l,3 7 z u @10,2 @59,3 \
@15,5 u @n,3 w z u @10,2 -r @15,7 u @15,5 @2,1 h x @se,4 y s @2j,1 -3v @9b,4 @8,3 @9j,5 k y t @9,3 g @h,3 @8,2 -b @8,4 r m @r,3 -15 @92,6 d @b,3 -n @b,7 \
m @x,3 @c,5 b @c5,3 @b,9 @re,4 y v @c,1 -1h @23,3 b @8,3 @1u,2 @8,3 k y w @2k,5 b @8,3 -b -ncdvv @8,3 u m @r,3 -16 @1d,7 @b,3 -o @l,2 @b,5 m y w @a,1 -n \
@c,7 @b,3 @n,4 -ncea4 @b,3 q j z r @av,2 -3i @b0,4 @6f,4 @av,2 @b0,9 r @as,2 -15 @cb,4 @n,4 @as,2 @n,2 @ax,3 @n,3 j z u @16,2 -14 @1b,4 h @6l,3 @1b,7 h \
@1b,3 u @16,2 -16 @1b,6 g u @c8,7 @1b,2 g 2 3 12 5 6 13 8 14 @1ih,3 -ad 15 @1hu,5 -ll550 @1fo,3 a l 16 @a,1 -n @2,1 8 @5,2 7 @h,5 -ll5c5 c 14 a c @u,2 \
@i,3 @5,2 @i,6 @1j7,4 @u,2 @1jj,2 7 @z,7 4 @z,2 8 17 a l 18 @1kp,3 7 @5,2 @j,8 a l 19 @10,4 @5,2 7 1a -ll4qq 7 -ll4xv c @k,2 -9 @k,1 d 17 a c @x,2 -o \
@22,2 @12,3 @l,a a c 19 @d,2 -n @d,2 @5,2 -5 @5,1 d @b,3 -6 @6,2 @b,4 c d c @u,2 @2,1 e c @x,1 -2 @2,1 f 13 e 14 a g 15 @y3,1 -1v @y7,2 @5,2 @11l,7 c a g \
16 @1ks,4 @5,2 @h,5 @12j,3 14 a f @u,2 @i,2 @z,a d a f @u,2 -o 1a -nccaq 7 -ncchv d @8,2 -5 @8,5 @n,2 -9 @1m,2 e 17 a g 18 @f,2 -1g @f,2 @5,2 -6 @5,2 \
@b,3 @6,3 @5,2 -5 @5,1 c @v,4 d a g 19 @d,2 -n @d,2 @i,4 @40,3 @t,6 @5,3 d g @u,2 @2,1 e g @x,1 -1 @13p,2 17 a f @1i,3 -12 @10,7 @1t,h f @1i,3 -o @i,6 \
@1t,d f @1t,3 f f @x,1 -2 @2,1 f 6 13 h 8 14 @13e,2 -3q @1db,7 @b,3 @6,2 @b,6 8 14 @1kz,a @b,3 @13p,3 @b,5 h 8 17 i -ll5ja -1f @10,3 @5,1 3 -ll5qf c @b,3 \
@1ox,4 @5,2 @b,2 8 17 @1ox,7 @10,3 @b,3 @1b,8 13 h e @2c,3 @1nm,2 @15v,3 @160,3 14 @128,a e @2n,g @13u,6 h e 17 @v,2 -1h @10,3 g @11,2 @2,1 f @8,1 -2 \
@e,3 @19,2 @1p,4 @5,2 e @2f,3 @17k,4 @13,4 17 @6,5 @13m,5 5 6 1b 8 1c a l 1d @bv,2 -4h @c0,4 @c5,3 @b,3 @cb,9 l @cb,4 l @cb,4 a l 1e @j,2 -11 @da,3 \
-lmjb6 @da,3 @b,3 @z,4 @b,1 @5,3 @z,b 1c a c @1o,3 -12 @ea,7 @1z,8 @10,4 @ea,a a c @1o,3 @z,2 @1o,3 @2n,3 @b,3 @6,3 @2a,5 @z,b 8 1f a l 1g @l,2 -1u @q,5 \
-lmjib d @b,3 @1v,2 @b,6 @3z,d 1h @j,2 -12 @j,2 @o,4 c @b,3 @6,3 @z,7 -lmjpg -9 @2,1 @z,6 1f a c @1o,3 -13 @4o,7 @1z,5 @3b,5 @30,4 -a @2,1 f @3z,7 @1z,8 \
-6 @5,2 @b,3 @6,3 @1z,6 c @1x,1 -a @2,1 @z,6 1b e 1c a g 1d @e1,2 -1x @ez,7 @b,3 @6,3 @es,5 @ga,8 @eh,3 a g 1e @g9,4 @f5,6 @b,3 @g9,7 @z,c 1c a f @1o,3 \
-13 @10,7 @1z,5 @gg,h a f @1o,3 @z,8 @1z,c @z,4 e @z,2 @j8,2 f e 1f a g 1g 1a -ndqv6 -1w @q,3 @5,1 @v,3 @b,3 @11,4 @5,1 @30,6 -a @20,2 @3z,7 1h @j,2 -12 \
-ndr2b @z,4 @5,2 @b,3 @6,3 @z,3 @5,2 @z,b 1f a f @1o,3 @30,4 @1z,g @30,a a f @1o,3 -13 @1z,j @le,b 1b h 8 1c i l @jo,1 -3r @2,1 e l @jr,1 -2 @2,1 f @b,3 \
-c @b,7 1c i c @a,1 -d @c,2 c @n,5 @b,2 @n,3 @b,5 8 1c p -ll5xk -1a @jf,3 l @6,1 3 @2,1 e l -ll64p -2 @b,1 f 1c p c @a,1 -d @206,3 -2 @8,3 2 @2,1 f c \
@9,2 @k,2 h 8 1f @23,3 -1v @2e,i 1f @2e,5 f @23,4 e @2e,5 @b,6 8 1f @29,3 -1a @29,5 @2,1 f @b,3 -c @20,2 @b,4 e 1f @2k,4 @2c,3 @n,5 @b,a 1b h e 1c @md,3 \
-1x @md,2 g @me,2 @2,1 f @b,3 -d @b,7 1c i f @c,3 e @9,1 -1 @8,3 @n8,3 @n9,3 @k,2 e 1c @mk,2 -1b @mk,1 c p g @1qh,2 @2,1 f g @9,1 -3 @2,1 @4z,3 @9,1 -d \
@1qs,3 f @h,4 @8,1 -2 h e 1f @1u,3 -1i @25,i 1f @25,5 @1x,6 @b,b @46,3 @23,2 -1b @23,4 -2 @23,2 @b,3 -d @b,7 1f @29,3 @c,3 @2a,3 @n,3 @b,a 12 5 q 13 r 14 \
a s @102,2 -50 @107,d s @107,k d 14 a t @10,2 @212,3 @5,2 @212,9 t @x,2 -p @x,2 8 @15,4 -6 @15,4 @2c1,3 -a @n,2 r 17 a s @z8,3 -1h @11c,h @20,6 a s @z8,3 \
-p @zj,h e d s @g4,4 @e4,2 17 a t @1f,3 @10g,5 @m,3 @1q,8 @k0,4 @1q,5 t @119,8 @i,3 @b,3 @kt,9 t @fv,4 @1q,2 13 u 14 a v @4j,2 @2gv,2 8 @5t,9 e a v @4o,5 \
@5t,i w @5t,e e a w @15,b @k,7 u 17 a v @3p,3 -1j @5q,c e @40,b v @5q,5 @i,6 @5q,5 @t,b 17 a w @1c,3 @u,8 @1n,f e a w @1c,3 -q @1n,e -p4yf6 @t,8 q 13 h r \
@13s,3 -3e @12e,7 @b,3 @6,3 @28y,6 14 @26b,3 @12e,7 @b,3 @6,3 @5,5 h r @13p,3 -1i @153,7 @140,5 @b,6 r @13p,3 @27m,8 @b,3 @6,2 e @b,5 13 h u @2c,3 @1c,8 \
@16q,b u @2n,4 @1c,7 @b,3 @2a9,a @2c,3 @2a9,8 @2n,a @7z,3 @2bk,3 @10,6 e @2n,5 @b,6 5 q 1b r 1c a s @we,3 -4p @dm,7 @b,3 @cp,9 @dm,2 @bw,3 s @up,5 s \
@wp,a e @wp,8 @z,e 1c a t @yo,e @91,9 @dv,5 t @1z,5 t @1o,3 -14 @o,7 @1z,5 @z,h r 1f a s @we,3 @12n,4 @wj,3 e @wp,8 @3z,g @wp,a e @wp,8 @5,3 @z,8 @xo,3 \
1f a t @1o,3 -15 @2p,3 @yo,9 @b,6 @3z,d @1o,3 -14 @1u,2 @yo,a @b,6 @z,8 @1z,3 1b u 1c a v @5p,3 -1z @4q,7 @60,8 -7 @ll,3 v @jv,6 a v @5m,3 @mh,8 @7w,7 \
@f4,3 @w,7 v @2x,3 g 1c a w @1l,3 @3x,4 @p,1 @1l,3 @b,2 @v,4 @b,5 d w @1w,5 -1 a w 1e @g,2 @h0,4 @l,2 -p4ymb @9s,3 @w,2 @6,2 @b,5 @w,8 u 1f a v @5g,3 -1k \
@5r,9 @1u,7 @y,3 @2u,7 @14f,4 v @5g,3 -15 @5r,9 @1x,6 @5,2 d @z,4 -p4ytg @z,6 1f a w @1o,3 -15 @2m,7 @1z,4 @10,8 w @y,1 @10,2 g w @7q,5 w @1o,3 @z,5 @o,3 \
@1z,a e @z,5 f @z,3 -p4z0l g q 1b h r 1c i s @gp,1 -3v @1np,4 @8,3 @10p,3 s @10y,2 @119,4 @9,1 -e @h8,2 i t @1oe,6 r @10m,3 @hg,2 @js,6 @b,3 @le,a 1f \
@1f,3 @10u,3 @1f,2 @107,4 @b,2 @107,3 @b,5 1f @1l,3 @c,3 t @n,5 @b,7 @2d,3 r 1f p s @1k,1 -1c @12g,4 @8,3 2 @2,1 g s @10r,6 @135,5 @28,4 1b h u @3c,3 \
@l0,8 @b,3 @kv,3 @2wv,4 e u @3k,g @b,6 h u 1f i v @w,1 -1k @4i,3 -1 @8,3 @4q,5 1f @1h,6 w @1i,2 @2,1 @14o,3 u @2l,3 @1k,8 @b,3 @1k,7 e 3 12 x @292,4 \
@2rb,3 -8j @2ou,8 @b,2 @2ou,8 14 @2rm,a d @b,b 8 17 @10,3 -1g @10,7 y l 19 @p,3 8 @5,2 7 @5,2 @h,2 2 @h,2 17 @16,8 @t,4 c @t,4 7 @5,2 8 @5,2 @h,2 3 @h,2 \
@27h,3 @2s5,3 @1o,2 e @2ig,6 @2sg,4 @b,6 14 @2s5,3 @2i5,2 g @1i,6 @2sg,a e 17 @1b,5 @26,7 g @26,e d 17 @1h,5 @2kk,7 f @o,2 @c,2 @t,5 @3s,5 d 6 13 z 8 14 \
@2s3,2 -3g @2s3,2 @5,2 3 @5,2 @b,3 @6,3 @5,5 8 14 -ljsy9 -x 1i -ljsy8 f -ljt5d c @8,2 3 @8,2 g @8,2 z 8 17 @p,2 -1g @u,6 d @b,3 2 @6,2 @15,6 17 @v,2 -x \
@v,2 @5,2 3 @5,2 @b,3 @6,3 @5,2 4 @5,2 13 z e @26,3 -1h @11,4 @16,3 @2h,a d e @29,2 -y @2h,4 d @2h,5 @8,3 z e @26,3 @15,2 @2h,9 @15,9 @26,3 -y @2h,6 d \
@2h,5 d @2m,5 x @248,4 y l 1d @5e,1 -4k @5g,2 @5,2 @9d,8 y l 1e @325,3 7 @5,2 @h,7 d 1c y c @u,2 @6k,2 @z,a d y c @u,2 @h,3 @z,a 8 1f y l 1g 1j -ljrre \
-1g -ljryj c @5,2 -4 @5,2 @b,3 -5 @b,4 @5,2 d @v,2 -a @2b,4 1h 1j -ll6bu -m @d,2 @5,2 @i,3 @b,3 -6 @b,6 c 10 l @u,2 @2,1 f @w,1 -2 1f y @1f,4 -n @1f,7 \
@1q,f d y c @1f,3 @t,2 @1q,g d 10 c @u,1 -b @2,1 g @w,1 -3 @21q,3 y g @4d,2 -1i @4i,d g @4i,c @cc,3 1c y f @u,2 -o @z,5 -ncdvv @i,6 y f 1e @2u5,3 8 @5,2 \
8 @2,1 @db,6 e 1f y g @3g,3 -1h @3r,9 -ncdvu @6,3 @5,2 @33,3 @3r,6 g 1h @d,2 @3r,4 @n,4 @b,3 -6 -nce2z @b,4 @5,2 10 g @5h,8 f 1g @29,2 @j,2 8 @j,2 @8,2 \
-6 @2t,3 -ncea4 @2t,5 @16,3 -o @16,7 1h @l,1 -5 @8,2 7 @8,1 e @q,2 -a -nceh9 d 6 1b z 8 1c @bi,2 -3i @bn,7 @b,3 @ef,9 1c @ef,9 d @b,3 2 @by,7 z 8 1f \
@fq,7 4 @5,2 @b,3 @1b,7 @ak,3 @d9,7 @ff,3 @b,3 @fq,5 @1m,3 1b z e @2c,3 -1i @2n,a @el,9 @2c,3 @1c,2 @2c,5 @2n,b d z e @2c,3 @1b,2 @2c,6 @2n,b e @2n,8 \
@10,3 @2n,5 @1b,6 12 x @1u8,4 @362,3 -4o @36d,i 14 @362,5 @nx,5 d @b,3 @9x,2 @b,6 r 17 @10,3 -1i @34q,8 s @mz,2 @am,3 19 @am,9 17 y t @35j,a @b,2 @35j,8 \
@1r8,3 y v @c,1 @1i,2 @26,7 @b,2 @26,4 @p,4 14 @36k,5 @c,6 @b,3 -p @b,5 @9j,2 u 17 @10,3 -1k @d,7 @1b,5 @20,4 @b,1 @rd,3 @37v,8 @c,2 @1b,a e q 13 z r \
@nm,3 -3k @7w,7 @nx,5 @o8,6 r @nx,3 @36f,2 @5,2 @38i,5 @ng,3 -15 @nr,c @z,5 e r @ng,3 -z @7k,7 17 @rg,6 d 13 z u 14 -ljsjz -1j @v,2 g @25,3 @3kr,4 u \
@1u,2 @38j,3 @5,2 @396,5 @1o,3 -17 @1j,2 @2n,5 @b,2 -nceoe @1z,2 e @5,2 2 -ncevj @4z,3 @2y,4 @5,2 @39i,3 x @1mz,4 y s 1d @4e,1 -4e @7q,2 @5,2 @7v,2 @g5,7 \
s @iy,7 @jf,4 @h,4 1c y t @u,2 @i,3 @f,4 @6f,4 t @w,4 7 @ju,4 @w,4 @5y,2 r 1f y s @hw,2 @7a,2 8 @5,2 @j,7 d y s @hq,2 @1e,3 @5,2 @1w,6 @10,2 1f y t @u,2 \
@7b,2 @z,c t @z,c 4 @h,2 @1iw,3 @99,j c @b,2 1c @99,8 @c,3 @99,b u 1f y v @27,2 -1l @48,8 e y v @24,2 @2q,3 @e,7 1f @16,b @b,3 -q @b,4 @1s,2 e q 1b z r \
@im,3 -3l @af,7 @ix,5 d @7x,4 d r @ix,g e @5,5 z r @im,3 -1k @10,7 @b,2 @6,2 @8y,2 @5,5 r @im,3 @b2,2 @10,3 @ix,6 @1b,8 1b z u 1c @w,2 @1c,6 @11,2 @b,3 \
@1c,8 u 1c @11a,4 @c3,3 1c -ncf2p 3 @2,1 g z u @23,3 -17 @r,7 @2e,a @5w,3 1i -ncf2o @dg,4 @5,1 3 -ncf9t d 1f @15,4 1 2 1k 4 5 1l 7 1m 9 a 1n -nccar -am \
@4kb,8 @b,2 @4kb,8 9 a 1o @4hn,a @b,2 @4hn,7 d 1m b @10,3 @4hm,2 @o,7 @b,2 @o,5 c @b,2 b @10,3 @1n,7 e @b,3 -q @n,7 7 1p 9 a 1q @4vr,3 @1c,7 @b,2 @4jn,8 \
9 a 1r @1c,6 @11,3 @b,3 @1c,2 g @n,5 1p b @10,3 -1l @o,8 @1b,a b @1b,g @b,5 e 1l 7 h 1m @4sb,3 -3f @1kf,7 @b,3 @4rn,8 1m @4sm,3 @1ih,2 @4th,3 9 -ncdhl 4 \
@2,1 e h 1m @4se,3 -16 @12,7 @4sp,a e 1m b @26h,9 d @b,3 @27s,8 7 h 1p @23,3 @3ej,2 @1mi,5 d 9 -ncd3b 4 @2,1 e 1p @20,2 -j @2,1 f @5,2 g @5,2 h 1p @1u,3 \
-17 @1u,7 @25,8 @2g,3 1p b @s,1 -x @u,2 @5,2 h @5,2 5 1l j 1m k @7y,3 -4e @89,i k @89,m 1m m a 1n @4r7,e e a 1n @4q3,2 @v,2 @4q8,b m a 1o @4r7,c 5 @bd,4 \
@z,7 @1g,8 j 1p k @8m,3 @53c,5 @7z,3 @b,3 @2o,8 k @8x,4 -p4yf7 @n,7 1r @9,1 -r @2,1 @a8,3 @n,3 1p m a 1q @27,2 @a9,2 @2c,4 @j,1 @2u,5 @1h,3 @2c,3 @c,1 7 \
n @f,2 @5,2 @2t,4 e m @1c,3 -p @1n,3 -p4ytg @1n,a @b,4 1l j h 1m @4r8,3 -3g @86,7 @4rj,b 1m @4r8,3 @2ha,8 @4rj,c 1m @4r8,3 -1k @4rj,a @1b,9 @4r8,3 @1uq,5 \
1 @5,2 @4rj,b j h 1p @2c,3 @2jx,2 @2n,b @b,5 e 1p @4u6,4 @1c,7 k @a4,1 3 @b5,4 @26,3 -18 @2h,c @15,7 @2h,g @b,6 4 5 1s 7 1t 9 a 1u @6e,1 -4o @gh,8 @b,2 \
@gh,8 9 a 1v @h4,8 e a 1v @87,9 1t b @10,3 -1m @d,6 e a 1u @o,3 @z,6 b @10,3 @7v,2 @n,7 @1b,6 @7v,4 7 1w 9 a 1x @c,1 -1i @11,2 -nccp1 d @8,3 -e @m,7 9 a \
1y @19,4 -p4yth c @8,3 -d @8,4 1w b @u,3 -19 @12,2 @a,1 @12,7 @8,2 b @r,3 -c @9,4 @8,3 @h,5 1s 7 h 1t @hs,2 -34 @2,1 f @5,2 h @hx,2 1t @hx,7 @gy,3 h 1t b \
@g,1 -19 @6e,2 @23z,2 e @8,2 3 @v,2 1t @hj,2 @q,3 @ho,5 7 h 1w @19,2 -15 @1e,4 i @1e,2 1w @1e,7 i @1e,3 1w @16,2 -1a -p4z7r f b @3,1 h @5,2 1w @1b,7 @n,3 \
5 1s j 1t k @5v,3 -4m @66,c @4x,6 k @5v,3 @ei,2 @c,3 d -p4z0l @66,4 -s @n,5 @b,1 f 1t m @10,3 -1n @ep,4 @o,4 @b,2 @o,5 @b,3 m @1b,8 @10,3 @1b,5 @y,5 f j \
1w k @67,3 -1k @p,8 @b,2 @p,8 k @6d,3 @1c,2 @72,4 @6l,7 1w m @u,3 -1a @73,5 @7k,7 m @7k,h j h 1t @ej,3 -34 @de,7 k @70,2 @5p,2 1t @ed,2 @5p,3 @5,2 @7q,5 \
@e7,3 -19 @t,3 -p4z7q @t,3 m @r,1 @t,4 m @t,4 @5,2 @t,3 j h 1w k @h,1 -15 @j,2 @5,2 @76,4 @1h,4 g k -p4zm1 h @2,1 g h 1w @16,2 -1b @i,2 @5,2 i @n,3 m \
@g,1 -j @2,1 f @5,2 i @5,2 1k 4 x @10e,4 @4vg,2 -8e @4w8,7 @4wj,5 q y -ncdvv @b,3 1m @4w8,3 -17 @c,7 b @6,2 @4wj,2 r @5,2 -c @5,2 @z2,3 @8,2 @4yi,2 @d,6 \
@b,3 -a -ncea5 @b,4 @5,2 1p @10,3 -18 @c,7 @1b,4 @b,7 1l 7 z 1m @4wk,2 -37 @51v,3 h 1m -ljsy9 -6 @4wm,3 1m @4wh,2 -s @4wm,4 @4q1,3 @h,2 @4x3,3 7 z 1p \
@a,1 -o @2,1 x 1p @a,1 -7 @2,1 x z 1p @o,2 -t @1hj,2 -nceof h @e,2 @17,2 x x @v5,4 y 1n @3p,1 -42 @1a5,2 @4ws,3 1n @3s,2 @8,4 k @2j,a 1m m @l,3 -17 @l,2 \
@a,1 b @8,3 -c @8,4 m y 1o @u,2 @1d7,2 @h,3 @8,2 @1a,3 @8,2 @tn,3 @17,2 -15 @1c,7 @1n,a s 1p m @7,2 -19 @7,2 @n,5 @b,3 -b @b,6 s 1l j z 1m @4ub,2 -39 \
@3m,2 @4ug,5 1m @4ug,5 @1l9,2 z 1m @4u8,2 @4z,2 g m @47,1 @49,2 g 1m @4vo,4 f @5,2 @1lu,2 g j z 1p @13,2 -15 @j,1 f @2,1 i @4u,3 -ncf2p @58,3 @x,2 -t \
@z,3 h 1p @c,1 @e,2 y 4 x @ow,4 @2d,2 -3y @3g,7 @b,3 -9 @b,7 1t @7y,3 @3g,5 -d @5,2 @89,a s @nk,3 @4r,4 @o,6 @9k,5 t @5,2 -e @5,2 1w @10,3 -1b @c,4 @1b,8 \
@y,5 t 1s 7 z 1t @30,1 -3b @2,1 y 1t @8o,3 y @b,3 -u @2,1 x 1t @3d,4 7 z 1w @a,1 -p @n,2 1w @c,4 @b,3 -v @b,6 z x @le,4 @1l,2 -4b @6h,7 @b,3 @6s,5 @21,3 \
1t @74,3 -1a @c,7 @7f,8 @b,3 @k2,3 @8,2 -16 @3o,7 @1b,5 @3n,5 t 1w @10,3 @3z,5 @n,3 @1b,5 u y -p500b @b,3 1s j @3z,5 @3o,3 -5 @3c,3 @b,2 @3c,3 @3z,5 j \
@3o,3 -q @3o,4 @n,4 @3z,7 @b,3 2 1k 12 5 1l 13 1m 14 a 1n @3qc,2 -aw @3qh,9 @165,4 1n @3qh,3 @c,2 @5,2 @h,8 14 a 1o @u,2 @i,3 15 @14b,3 @14s,7 1o 16 \
@nn,3 7 @5,2 @14s,8 1m 17 a 1n @3pf,3 -1l @3pq,9 @36z,6 @5,3 @3rd,6 1n 19 @38q,7 @3pq,5 @34u,a @3rd,6 1o 18 @xd,3 7 @5,2 @26,4 @qa,1 @26,3 a 1o 19 @2n,4 \
@5,2 @h,6 @s3,2 13 1p 14 a 1q @3j,2 -1j @f,2 @3o,4 @11,7 1q @3j,2 @ua,2 8 @3o,6 @11,4 14 @185,3 @t4,7 @18g,a @b,2 1p 17 a 1q @2j,2 @11x,2 8 @2o,8 @u,3 1q \
@2j,2 @1n,3 @2o,a 17 a 1r @u,2 @36,3 @2,1 9 @1q,7 @w,5 @6l,3 @uj,4 1l 13 h 1m @3r8,3 -3h @3rj,a @18y,9 @3rj,l e h 1m @3r8,3 -1l @3r8,7 @3rj,b @n,2 @3rj,f \
@3u6,8 1p @2c,3 @37v,2 @vf,6 @3u6,5 @ux,6 @n,2 @36b,a @2n,5 @b,5 e h 1p @2c,3 -1n @10,7 17 @6,2 3 -p4zev @b,4 @5,2 @n,2 @1af,a @b,3 @1b,4 -p4zm0 @b,2 f 5 \
1l 1b 1m 1c a 1n @3k0,3 -4x @3fj,7 @3kb,4 @ap,8 @3fi,2 @bi,4 @3k8,4 @t,7 @3k8,8 @t,6 @7g,2 1c a 1o @1c,3 -r @e,2 @7i,1 -6 1d @8x,a 1o 1e @8f,2 @m,2 7 \
@3lj,3 @n,2 @k,4 6 @k,2 1m 1f a 1n @3j0,3",
  "-1m @1p,7 @b,3 @3jh,3 @20,a a 1n @3iu,3 @1z,3 @i,5 @3j5,8 @y,3 @t,5 1f a 1o @1c,3 @3n,5 @3ky,4 @2c,3 @aj,3 @2w,5 @1h,8 @n,2 f 1h @l,1 -7 @n,7 1b 1p 1c \
a 1q @3y,2 -1l @f,2 @43,b 1q @3v,2 @c4,3 @5,2 @h,5 @40,3 1c a 1r @u,2 @cm,7 @18h,4 1r @r,2 @176,2 @e,8 1p 1f a 1q @2v,2 @199,2 8 @5,2 @1c,8 a 1q @2p,2 \
@1b,2 7 @5,2 @10,5 @2a,2 f 1f a 1r @u,2 @1f,9 f a 1r @r,2 @e,2 @f7,2 @e,3 e @1a,2 1l 1b h 1m @3jq,3 -3i @c6,7 1c @aq,2 @c6,5 @di,4 @3k1,5 @di,6 @3k1,a \
@et,3 1f @v,2 -1m @c6,5 @bv,2 @b,3 2 @c6,4 @5,3 @n,2 @c6,a @3js,7 @c6,1 @5,3 1b h 1p @2c,3 -1l @d7,7 @2n,4 @6,1 f @di,6 @3mo,7 @d7,4 1c @17,5 @5,3 -p4zt5 \
@et,3 @2c,3 -1n @1b,7 @2n,5 @1b,5 f @n,2 @v,2 -y @v,2 @10,5 @b,3 @6,2 f @1m,3 @5,2 12 5 1s 13 1t 14 @1g5,3 -4x @1h4,8 @1gg,a 14 @1gg,5 @1fg,6 @1gg,b 1t 17 \
@10,3 -1o @1b,i 17 @1b,8 @7q,3 @1j2,8 @1b,3 13 1w 14 @1ge,3 @1qk,3 @1gm,a 14 @1gm,7 e @8,3 -f @8,4 1w 17 @r,3 -1b @i,5 @8,2 @i,5 17 @1pw,7 e a @1f,2 @5,1 \
u 1s 13 h 1t 14 @5j,2 -36 @5z,7 14 @1gp,5 14 @1g1,4 14 @1g1,3 f h 1t @la,3 -19 @t,7 17 @t,5 17 @1g7,3 g @5,2 @t,2 g 13 h 1w @1c,2 -18 @2,1 g @5,2 @1hi,2 g \
@b,2 @o,3 f @1gu,2 h 1w @13,2 -w @f,2 @5,2 @k,4 @18,5 @17,2 5 1s 1b 1t 1c @5s,3 -4b @55,7 @63,5 @5r,6 1c @1v0,8 @7e,6 -t @b,4 @n,2 f 1t 1f @10,3 -1p @1b,a \
@o,7 @jq,3 @73,7 @10,3 @1b,b 1b 1w 1c @67,3 @h8,2 @6f,b 1c @67,2 -d @67,2 a -qxkjn -f @5,1 v 1w 1f @l,3 -1c @2,1 h @t,6 @i,1 @t,3 1f @o,2 @t,6 -qxkxx v 1s \
1b h 1t @e4,3 -37 @ct,7 1c @52,1 2 @6c,3 1c @54,4 @5,2 @1n6,4 1t @dm,3 -1a @75,6 f 1f @t,3 g @h,2 @t,4 @5,2 @t,3 1b h 1w @1c,2 -19 @j,2 @5,2 @6l,4 @1h,5 \
@75,4 @13,2 @75,3 @j,2 1w @c,1 -3 @2,1 y 1k 12 x @16q,4 @1iz,3 -86 @2ug,8 @b,2 @36h,8 14 @1j5,3 @374,3 @1jd,5 @1ju,4 c 1m 17 @u,3 -18 @15,c @2xd,5 e 17 \
@x,3 @1h,3 @15,a @14e,3 @1bs,4 s y 1q @1bi,2 @2,1 h @o,2 @e,3 @1jy,8 1p 17 @l,3 -19 @11,4 @t,7 c 17 @o,4 @1co,6 1l 13 z 1m 14 -nceof -3a @1j5,2 @5,2 h \
@1jo,2 @b,2 @1k7,3 @361,4 @2uk,3 1m 17 @g,1 -19 @n,2 @5,2 @n,2 g @b,2 @n,2 @i,2 17 @3,1 @n,3 13 z 1p @16,2 -17 @1b,6 g @1kj,2 @n,2 x z 1p @10,2 @1kx,3 \
@15,5 @h,5 x @zh,4 @4s,3 -46 @30d,6 d @68,a e 1c @53,7 c @68,9 1f @u,3 @4c,3 @5x,5 @b,3 @31t,8 1f @x,3 @c,2 @4r,3 @8,3 @4z,2 @k,3 d @k,2 @w2,3 @5d,3 -1m \
@5l,7 @1r,5 1c @6e,b 1f @6e,b @t,4 d 1f @1ia,2 @69,2 @1if,5 u 1l 1b z 1m 1c @1ig,3 g @5,2 @5r,4 @30t,2 @5r,3 @5,2 @6e,5 1f @6e,4 @5,2 @n,4 @30b,2 @n,3 \
@5,2 @n,2 h 1b z 1p @16,2 -18 @1b,7 @5x,4 y z 1p @10,2 @1nw,2 @1rb,2 i @e,2 @1jc,3 12 x @qz,4 @3c,2 -45 @1me,7 @a6,5 @1lp,6 1t @9p,3 @1nc,2 @9p,6 @a0,7 \
@3r,3 t @pn,3 @d,2 -17 @d,7 14 @6,2 @1b,4 @4a,4 1w 17 @7,2 -1c @4m,7 @b,3 -c -p50el @b,4 @5,1 v 1s 13 @1n1,3 -3d @1nc,a @3f,2 @1nc,5 z 13 @1n1,3 -r @1n1,6 \
z @b,3 -w @2,1 z @b,5 x @nk,4 @1l,2 -4f @2d,7 @b,3 @3c,6 @26,2 1t @7a,3 @2o,5 @c,2 t @b,3 @2o,7 u @m8,3 @8,2 -19 @31,7 @b,3 @u,2 v @5,2 -f @5,2 1w @1b,4 \
@n,7 @8w,4 @n,7 1s 1b @3o,3 -3e @3o,4 @3c,4 @1rb,7 @b,3 1b @3o,3 -s -p50sv @3z,3 -4 @3z,4 @9,1 -w @2,1 @3z,4 -p5175 10"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block021
