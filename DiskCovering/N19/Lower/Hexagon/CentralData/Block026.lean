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

/-! Deterministic central-range partition subtree with 2375 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block026
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (11 / 32), (616071428571 / 1000000000000)], ![(1109 / 1280), (3 / 8), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨7260, "19 2 40l3e3nt 6dp3394w 0 8df 9vk 1 n 1s 2 3z1py8zf @9,2 gk7 jr4 1 19 3k 0 wxr 13i8 1 2h 74 2 zkib2wt 1lf9rta8 0 d4z fsw 1 4x e8 2 7vsdqpy9 \
cre66i9s 2 7xbr6kmn @3,1 1 4z e8 0 1u25 270g 1 2j 74 1 51 e8 1 53 e8 0 6nt 7wg 0 1uff 270g 0 1usp 270g 2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 2 80ei29zf \
@x,2 1b 3k 1 2l 74 1 55 e8 1 57 e8 1 2n 74 1 59 e8 1 5b e8 0 gxh jr4 0 xob 13i8 0 1v5z @16,2 2p9 35s 0 y1l @9,2 1vwj @9,2 1w9t @1f,2 1mg6qdqh @1c,2 \
82pk81zz @2c,2 108qfrkz @2o,1 2 41qmgzo3 @36,1 2 85sb3rcr @9,2 2195lgi5 @1u,2 439zwuch @3f,2 1 2 3 4 5 6 7 8 9 a b -lnxvm 1hh -lny2r d @5,2 -6 @5,1 e \
@b,3 -7 @b,4 -5 @5,2 c 9 a -lny9w -9 @2,1 8 @5,2 7 @5,2 9 a -lnyh1 -9 @2,1 7 @5,2 7 @2,1 8 8 9 @v,3 -1b @16,2 @1b,4 d @1h,5 @1m,6 c 9 d @1b,4 @5,2 @1b,2 \
7 9 d @1b,3 8 @5,2 @1b,3 7 8 @2c,4 -1d @2n,c @1n,6 c e @2n,a e @2n,4 8 @2n,6 e @16,3 -1c @10,6 @b,4 @3y,9 e @2n,9 @z,3 @2n,8 7 6 f 8 9 g @x,2 -24 @12,7 \
@b,3 @2o,7 e c 9 g @1d,4 @5,2 6 @5b,3 g @1d,4 @5,2 @5b,5 h @5b,4 @3z,6 @b,3 @3z,9 9 h @14,1 -8 @2l,2 @5,2 @6m,4 h @1b,4 @5,2 @1b,3 f 8 e @2c,3 -1e @2n,j \
e @2n,7 @40,4 @2n,7 6 @5b,4 @2n,l e c e @2i,2 @1b,3 @2n,5 e @2n,7 @1b,3 5 i 7 8 j a b -nf5fm -29 -nf5mr d @5,2 -5 @5,2 @b,3 -7 @6,1 e @5,2 -6 @5,2 c j a \
-nf5tw -9 @2,1 8 @5,2 7 @5,2 j a -nf611 -9 @2,1 7 a -ndrgl 7 @5,1 8 8 j @16,3 -1c @10,7 @b,3 @1b,a d @1b,4 @5,2 @1b,2 7 j d @1b,3 8 @5,2 @1b,3 7 8 k \
@2c,3 -1e @11,7 @2n,c k @2n,5 @19,2 k @2f,2 -2 @14,2 @2h,3 k @26,3 -15 @2h,f @5,3 c k @2h,5 @15,3 @29,2 -1 @15,3 7 i f 8 j g @r,2 -1y @17,7 @b,3 @3o,a g \
@17,4 @5,2 6 @4z,3 g @3o,4 @5,2 @4z,5 h @4z,a @b,3 @1b,2 @2n,3 @1b,5 h @1b,4 @5,2 @6a,4 h @1b,4 @5,2 @1b,3 f 8 k @2c,3 @4z,2 @11,6 @2n,c k @1b,3 f k \
@3q,3 @z,3 @20,3 @4t,8 @2b,5 @z,g g 4 5 l 6 7 m 9 a -lmk3q -3v @2,1 8 @5,2 7 @2,2 9 a -lmkav -9 @2,1 8 @5,2 7 @5,2 m 9 d -lnyo6 -k @2,1 8 @5,2 6 @5,2 9 d \
@n,4 @5,2 @n,3 7 m e @16,2 -n @1b,6 8 e @1b,b e @16,2 -l @1b,4 7 @5,2 e @1b,a 6 7 n 9 a -lmki0 -1k @2,1 8 @5,2 7 @5,2 9 a -lmkp5 -9 @2,1 8 @5,2 7 @5,2 n \
9 d @g,1 -l @i,2 @5,2 @n,4 d @n,4 @5,2 @n,3 7 n e @16,2 -n @1b,7 e @n,3 f n e @10,2 -d @15,7 e @15,a l 6 f m 9 g @30,1 -26 @32,2 @5,2 @37,3 9 g -lnyvb -9 \
@2,1 8 @5,2 7 @5,2 m 9 h @3u,3 @5,3 @55,4 h @n,4 @5,2 @n,3 f m e @16,2 -n @1b,7 e @1b,6 @4i,2 @1b,3 e @1b,4 8 @5,2 @n,4 @1b,a 6 f n 9 g @55,4 @5,2 @4i,4 \
g @3d,4 @5,2 @55,5 h -lnz2g -l @2,1 @5,3 6 @5,2 9 h @g,1 -a @i,2 @5,2 @n,3 f n e @16,2 @55,3 @1b,4 9 e @16,2 @o,3 @1b,6 e h @g,1 -k @16,1 8 @5,2 7 @5,2 e \
@1b,9 9 5 l i 7 m j a -ndrnq -2b @2,1 8 @5,2 7 @5,2 j a -ndruv -9 @2,1 8 @2,1 @k,3 d @d,1 -d -nf686 8 @5,2 7 @5,2 j d @k,6 7 m k @f,1 -f @2,1 f k @a,1 -1 \
@2,1 f m k @o,1 @v,2 @b,6 i 7 n j a -nds20 -1c @2,1 8 @2,2 j -nds95 -2 @2,1 f n j d @a,1 -d @2,1 9 @2,1 7 @e,5 7 n k @a,1 -e @2,1 f k @a,1 -1 @q,3 @b,2 \
@p,2 @b,6 l i f m j g @1u,1 -1z @2m,2 @5,2 @2r,4 g @2r,2 -nf6fb 8 @5,2 7 @5,2 m j h @g,1 -l @i,2 @m,2 j h @d,1 -1 @f,2 @2,1 7 @30,4 -f @2,1 g k @a,1 -2 \
@2,1 g @b,3 -e @b,4 @p,2 f i f n j g @3b,5 @2x,5 g n j h @2m,2 -nf6mg 8 @2,1 @e,3 @2o,3 @30,4 -f @2,1 g @30,2 @q,4 k @l,1 @3b,8 3 4 o 6 p 8 9 q b -lpcg2 \
-56 @rx,3 @5,1 @rx,3 @b,3 @xj,4 @5,1 @11h,5 q @s8,4 @5,2 @uv,4 q @s8,4 @5,2 @w6,5 r @v,2 -1c -lpcn7 @1b,4 @5,2 @b,3 -7 @6,1 @1b,4 @5,2 c 9 r @1b,4 @5,2 \
@1b,4 r @1b,4 @5,2 @1b,3 p 8 @2c,4 -1f @2n,c @b,6 c e @2n,a e @2n,7 @uv,2 9 8 @2c,4 -1d @2n,c @b,6 c e @2n,a e @2n,a 6 s 8 9 t @x,2 -26 @12,7 @b,3 @40,a \
-lpcuc -9 @2,1 f 9 t @10,1 -1 @12,2 @5,2 @55,5 u @55,a @b,3 @2i,9 @15,4 e 9 -lpd1h -1 @2,1 f s 8 @1u,4 -17 @25,c @3i,8 @25,4 e @25,5 @24,2 8 @1r,4 -15 \
@22,j @12,6 @22,4 o i p 8 j q b -ngk02 -23 @ri,3 @5,1 @ri,3 @b,3 -8 @b,7 c j q @rs,1 -8 @wm,3 6 j q @rx,3 9 @2,1 6 8 j r @p,2 -14 @u,5 -ngk77 e @b,3 \
@15,6 @b,1 f c j r @xr,6 j @u0,4 p 8 k q @tl,2 -18 @28,9 @u1,5 @28,5 @u1,4 g @v0,7 @1r,3 -16 @1r,7 @22,c @vz,a i s 8 j t @l,2 -1z @2y,2 @33,5 @b,3 -8 \
@w,2 @5,2 -7 @33,4 -ngkec -9 @2,1 f @30,5 8 j u @j,2 -15 @z,7 @b,3 @u,2 @b,6 @z,7 -ngklh -1 @2,1 f s 8 k @1o,3 -18 @1o,7 @1z,c k @10,4 @3z,7 @1o,3 -16 \
@o,4 @1z,6 @z,5 @1z,4 @z,6 @1x,1 0 @1z,2 4 o l 6 p m 9 q @rp,1 -3w @rr,2 @5,2 @t7,4 q @rw,4 @5,2 @tu,5 r @yz,4 @5,2 @uh,4 r @g,1 -a @2,1 @5,3 6 @5,2 p m \
e @16,2 -o @1b,4 @t7,4 @1b,b e @1b,a e @1b,5 @m,2 6 p n 9 q @rm,1 -1c @ro,2 @5,2 @rt,3 9 q -lnz9l -a @2,1 8 q @rt,2 @5,1 9 n 9 r @tr,3 8 @5,2 @n,4 r @g,1 \
-9 @n,2 @5,2 @n,2 8 p n e @16,2 -n @1b,7 e @16,2 @o,3 @1b,4 8 n e @1b,9 9 e @16,2 @1y,3 @1a,2 l 6 s m 9 t @30,1 -1y @32,2 @5,2 @4i,4 t @3u,4 @5,2 @55,5 u \
@xo,4 @m,2 9 u @d,1 -1 @f,2 @j,2 s m e @d,1 -f @2,1 f e @e,3 f @b,3 -d @b,7 6 s n 9 t @4e,3 9 @2f,2 9 t @29,1 -2 @2d,2 @5,2 @4b,5 @2z,3 f 9 @9,1 -1 @2,1 \
f s n e @a,1 -f @c,2 e @c,4 @b,3 -d @2,1 g @b,2 @13,2 g o l i p m j q @sa,1 -25 @2,1 9 @t4,3 q @sq,3 @t4,2 8 m j @w3,4 j @ss,4 p @tf,5 f @t4,5 @wq,7 @b,3 \
g i p n j @sb,1 -1d @2,1 g j -nf6tl -2 @2,1 g @b,3 @tb,2 f @b,2 -1 @2,1 f p @sy,3 -f @c,2 @sy,4 @t9,5 @b,3 @n,4 l i s @2c,3 -20 @2c,7 @2n,5 g @b,5 s \
@2c,3 -g @vr,7 @2n,c s @2n,l g s @2c,3 -g @n,2 @2c,2 @n,4 @2n,9 g 2 3 v 5 w 7 8 x @1jt,3 -5i @1k4,j x @j6,4 x @g6,5 x @1fz,3 @k5,2 f @t,5 @1jy,5 @b,6 \
@z,3 @nb,2 @z,6 7 8 y @1o,3 -17 @1z,j y @1z,4 y @1z,5 y @1z,a f @1lx,a f @z,a g w f 8 x @1it,3 -21 @1lr,j @30,a 8 x @1it,3 @o4,4 @1j4,g @z,a f 8 y @1o,3 \
@q3,2 @30,6 @b,3 @p4,2 @b,6 @30,b 8 y @1o,3 @4y,2 @o,6 @b,3 @z,j 5 z 7 8 10 @5p,3 -24 @60,9 -p6czm -7 -p6d6r e @5,2 -6 @5,2 c 10 @31,2 -p6ddw f 10 -ndrgl \
-1 -p4z0l f 8 10 @60,5 @1rx,8 @z,g @21,2 -p6dl1 g 7 8 11 @1o,3 -19 @k,1 f @u,4 f @1z,c 11 @y,1 -9 @2,1 g 11 @1x,1 @1z,2 g 8 11 @1o,3 -18 @z,7 @1z,c @z,6 \
@1x,1 @1z,3 z @30,3 @5p,3 -22 @7z,9 @11,8 f @30,3 @11,2 @30,6 8 10 @60,5 @7z,8 @26,4 @5,5 @z,b f 8 11 @1o,3 @3z,8 @1z,a @30,4 @4z,3 @30,5 8 11 @1o,3 \
@3z,8 @1z,c @3z,5 @y,2 v 5 l w 7 m x -ndrnq -3j @1hd,2 x @1hd,5 x @i0,4 @b,5 7 m y @1i0,3 g y @a,1 -2 @2,1 g @b,3 -e @b,4 @n,3 w 7 n x @1eo,3 f x @1h7,5 \
@b,2 @1dw,3 @b,4 g 7 n y @1ej,3 f y @la,5 @b,2 @1i5,2 g @b,2 @1eu,3 l w @2c,4 -21 @2c,3 @kc,2 @2n,9 @kn,4 f m y @nx,4 @2c,4 g @b,3 @1hc,2 f y @n,4 w \
@2c,4 -1d @1p,2 @2c,2 @1gj,4 @2n,9 f f @2n,5 @2c,3 @2n,e 5 l z 7 m 10 @4b,1 -25 -p4z7q g 10 @21,2 -p4zev f @b,3 -e @b,6 g 7 m @9,1 -f @6,1 e @5,2 2 @5,2 \
z 7 n 10 @1c,1 -x -p4zm0 g -p4zt5 -2 @8,3 2 @8,3 -1 7 n @6,1 1 @6,1 e @5,2 2 @5,1 f l z @1i,3 @3h,1 -1n -p6ds6 f @1i,5 @b,3 -e @b,1 g 10 @3u,2 -p6dzb g f \
m @9,1 -g @2a,3 @5,1 2 @b,1 e z f @1t,g f @1t,a 3 v o w p 8 x @18q,3 -4z @191,c @152,4 @hz,3 @ow,c @191,5 @15q,6 @191,5 @z,g g p 8 y @1o,3 -19 @p,7 @b,3 \
@jy,d g @ow,7 @1o,3 @kx,4 @z,4 @b,3 @1bz,9 @z,2 @mw,3 @ow,6 s 8 x @18q,3 -22 @191,f @182,4 x @182,2 @20,2 @3z,7 @191,5 @1b0,g f @z,4 @191,2 @3z,5 s 8 y \
@1o,3 -19 @1cz,a @25,3 @5,5 @nx,8 0 @3z,4 @1o,3 -17 @o,7 @1b0,8 @z,5 @1z,3 @4y,5 g o z p 8 10 @5p,3 -26 @jy,7 q @jy,f g @jy,4 @lw,3 @60,d -p7rk2 -8 @z,3 \
@5,1 @z,d g p 8 11 @1o,3 -1a @1o,7 @1z,c @jx,2 @1t,3 11 @1i,3 -s @1i,7 r @o,2 @1t,9 @lp,2 @t,2 z s 8 10 @5d,3 -1o @7n,9 @2o,2 -p7rr7 @v,3 -6 @5,2 @nl,8 0 \
@3n,4 @5d,3 @1hn,5 @7c,3 u @z,7 -7 @z,4 @5o,2 -p7ryc @ml,3 s 8 11 @1l,3 -u @2g,5 @m,2 @b,3 @2m,3 -p7rk3 -7 @2o,2 6 @3h,4 @1c,3 -t @l,1 g @f,2 u @3,1 7 \
@2,1 8 c @1b,1 7 @k,2 v o l w p @ky,3 -3l @15w,2 @ky,4 @l9,c p @ky,3 @16j,3 @ky,4 @lk,4 @n,3 @l9,6 p n x @16j,4 @l9,7 @15w,4 x @15w,4 p n y @16j,4 @l9,7 \
@9,1 -e @b,3 @n,4 l w s @2c,3 -23 @2n,i s @2n,a @nw,6 @b,6 w s @2c,3 -1e @2n,3 @1p,4 @b,3 @20,3 @b,5 s @2n,6 @b,2 n @5,1 2 @5,1 e o l z p @lj,3 -1q @lu,3 \
@lj,4 @lu,6 @8,1 -1 p @lm,2 0 @6,1 @lr,5 f z p n -p6e6g -y @l5,2 @5,2 2 -p6edl f @b,3 0 @b,7 l z s @v,2 -1o @10,4 1 @5,2 @b,3 @1b,2 g @b,4 g z s @1b,3 \
@v,2 @10,5 @b,3 0 @b,7 1 2 12 @398,4 13 9 a 14 -lmkwa -8x -lml3f d @5,2 -5 @5,2 @b,3 -6 @b,7 15 9 -lmlak -a @2,1 g 9 -ll6x9 -2 @2,1 f 13 9 @j,3 -13 @o,7 \
@6,3 @z,7 e @z,5 f 9 -lmlhp -2 @2,1 f 7 13 e @1o,3 -15 @p,7 @b,3 -7 @6,2 @15,4 e 15 e @10,4 e @1z,3 g 13 e @u,3 -14 @o,7 @1z,a d @z,5 g e @1z,4 6 @30,3 g \
@l,2 -1y @11,7 @b,3 @20,9 @30,9 g 13 9 h @20,7 @1p,3 @b,3 @4y,a h @10,3 @14,2 7 @42,5 f 13 @1r,4 @42,7 d @b,3 @1x,3 @42,c @22,5 e @22,8 @o,3 @b,3 @51,d \
@42,5 g 5 i 7 13 j a 14 -ndsga -23 -ndsnf d @5,2 -5 @5,2 @b,3 -6 @6,1 e @5,5 15 j -ndsuk -a -ncea4 f j -nceh9 -2 @2,1 g 13 j @u,3 -14 @o,7 @b,3 -7 @z,b \
@2,1 g @z,5 7 13 k @1o,3 -17 @p,4 @1z,f k @1x,1 @1z,2 g k @1z,5 k @1o,3 -15 @1z,f @1a,2 @z,3 @1z,3 f @z,5 i f 13 j g @l,2 -20 @11,7 @b,3 @3z,c @11,2 j \
-ndt1p -1 @2,1 @z,3 h @3z,a @b,3 @3z,f @x,1 -2 @2,1 g f 13 k @1o,3 @3z,5 @1z,f @30,4 g k @10,4 13 k @1o,3 @3z,8 @1z,5 f @z,g 4 5 16 6 7 17 9 -ll74e -42 \
@2,1 f 9 -ll7bj -2 @2,1 g @b,3 -d @2,1 g @b,4 f 7 17 e @a,1 -e @n,2 e @n,5 @b,2 @n,3 @b,5 6 7 18 9 -ll7io -1f @2,1 g 9 -ll7pt -2 @2,1 f @b,3 -c @b,4 -3 \
@2,1 g 7 18 e @a,1 -e @2,1 f e @n,3 g @b,3 -d @n,2 @b,5 16 6 f 17 9 -lmlou -1z @2,1 @2n,8 @9,1 -d @2,1 g 9 -lmlvz -2 @2,1 g f 17 e @a,1 -f @2c,6 @b,4 -c \
@y,2 @2n,6 @2c,4 -1e @20,2 @2n,4 g @b,3 @20,3 @b,5 f @2c,3 -f @2c,7 @2n,b 5 16 i 7 17 j -nceoe -24 @2,1 g j -ncevj -2 @2,1 g @b,3 -d @b,4 -3 @b,2 7 17 k \
@a,1 -e @c,2 @m,2 @8,3 2 @8,4 i 7 18 j -ncf2o -z @2,1 g -ncf9t -2 @8,3 3 @8,4 7 18 @6,1 1 @6,1 e @5,2 3 @5,2 16 i f @1o,3 -1l @1z,9 -ndt8u -d @2,1 @b,6 f \
@1r,3 -f @n,2 k @n,5 k @n,4 @b,5 i f @1x,3 -1f @1x,2 j @1y,2 @2,1 g @b,3 -d @b,7 f @26,2 -f @2b,7 12 @2xh,4 13 9 q @ia,2 -4u @nr,7 @b,3 @lr,g -1 @kp,2 13 \
9 r @jp,6 -lnzgq @ko,3 @b,3 @lr,4 @b,3 @mq,c p 13 @1o,4 -17 @mr,7 @b,3 @lo,g @1z,4 e @1z,8 @o,3 @b,3 @2y,4 @1z,5 @z,a 6 s 13 9 t @l,2 -1z @11,5 -lnznv e \
@b,3 @11,6 @b,1 @or,3 t @or,a @pt,3 u @m,2 -14 @m,2 @r,4 e @b,3 -7 @6,2 @1d,5 15 9 -lnzv0 -a @2,1 g @z,5 s 13 @1r,4 @42,4 @22,c @or,e 13 @1o,4 -15 @1o,4 \
@1z,f e @1z,2 @z,7 o i p 13 j q @id,2 -25 @it,7 @b,3 @lr,d @ks,6 13 j r @js,a @b,3 @js,9 @z,a p 13 k @1o,3 -18 @og,7 @b,3 @mr,7 f @lr,d @1o,3 -16 @o,7 \
@1z,5 @z,b f @z,2 @op,2 g i s 13 j t 14 -nf70q -21 @q,3 @5,1 @2p,3 @b,3 @11,4 @5,1 @qr,4 @3z,c u @j,2 -16 -nf77v f @z,3 @5,1 @60,3 @z,2 @6,2 @b,4 f @z,b \
s 13 k @1o,3 @3z,4 @1z,3 f t @30,6 @b,4 @30,b 13 k @1z,4 @o,5 @1o,2 @b,3 -8 @5y,3 @1z,5 @pq,b o 16 6 p @ms,3 -44 @ms,6 @ne,4 @mg,2 @b,6 p @n3,4 @c,2 e \
@nf,4 @b,3 @nq,3 @b,5 6 p 18 9 -lmm34 @pq,7 @n3,3 @b,1 -d @2,1 @b,6 p @n3,d @n,4 @pq,7 s @2c,3 -20 @pf,7 @pq,b s @2c,3 -g @2n,a @pq,4 @9,1 -1 @2n,3 s \
@2n,4 @2,1 f 9 -lmma9 -2 @2,1 @2n,4 -c @2n,3 @b,4 s @2c,3 -g @2c,3 @n,5 @b,2 @n,3 @b,5 o 16 i p @ng,3 -26 @ng,3 -ndtfz -2 @2,1 @nr,8 @b,4 p @ng,3 -f \
@ng,3 @n,5 @nr,5 @a,2 i p @pt,6 @no,7 -ndtn4 -d @2,1 @b,5 h p @nj,2 -g @6,1 f 18 @e,1 @pz,5 s @1x,3 -1m @28,f -1 @b,2 s @1x,3 -g @1x,3 -1 17 @5,1 3 @5,1 \
e i s @1r,3 -z @1r,2 -ndtu9 @rv,3 @1j,2 @8,4 s @1r,2 1 @6,1 e @5,2 4 @5,2 2 12 @2r5,4 13 x @14z,3 -56 @gk,7 @b,3 -7 -nce2z @el,7 x @15a,3 f -nceh9 -1 13 \
x @14w,3 -q @157,a @if,9 x @bi,4 x @176,6 y @176,4 @1l,7 @1w,a e 15 @1v,2 @u,1 f 13 y @1t,e @j9,9 @1s,2 @t,1 e w f 13 x @14k,3 -1m @k,7 @b,3 @v,9 @2o,6 \
@h4,5 x @14k,3 @j4,8 @16u,a @4j,3 @z,4 @y,2 @2r,3 @1l,3 -s @m,7 @1w,5 @x,7 @w,2 @u,1 e 13 y @1f,3 @3k,7 f h -ndsgb -7 @2,1 8 @n,2 5 @n,2 5 z 7 13 10 a \
@d,1 -1p @f,2 a -p500b 8 @2,2 15 -p50ek 5 @3y,2 @h,2 d @f,1 -r @2,1 9 d @f,1 7 @2,1 9 @h,2 4 @58,2 7 13 11 @u,2 -s @w,6 d -p50lp f @e,2 @r,2 -r @e,9 z f \
13 10 g @1a,1 -1o @1t,2 g @1t,7 @x,3 10 @2p,2 @1t,2 8 h @h,9 @1f,3 @u,2 -t @26,2 @1t,9 @26,3 g @b,2 e @b,2 v 5 16 w 7 17 -nceoe -3q -ncevj e @5,2 2 @5,1 \
f @b,3 1 @b,4 3 @5,2 w @13j,3 -z @118,7 @13u,5 @11o,3 2 @5,2 16 w f @v,2 -1n @10,3 @d5,2 @1b,2 @b,3 @1b,4 @b,3 e w @v,3 @1b,8 @16,5 @b,6 5 16 z @2c,3 -1p \
@2n,c f 17 -p50su @b,3 z @2c,3 -10 @2c,4 @2n,4 -ncf2p 2 @2,1 h 16 z @26,3 -1a @u,4 @26,3 @10,5 e @b,3 -p50zz f z @10,3 @15,2 @26,5 f f @13,1 1 @2,1 i 12 \
@2ht,4 13 x @ut,3 -4p @9b,7 @v4,a @c0,6 h @b1,2 13 x @uq,3 @dr,8 @x0,c @w,7 p 13 y @1i,3 -t @m,6 f q @8d,1 -8 @a8,2 @b4,5 13 y @19,3 -r @n,7 r @n,9 w s \
13 x @tz,3 -1n @t0,5 @w9,4 @29,5 @ua,5 @d9,5 x @tt,3 @1i,4 @u4,d @t,7 s 13 y @1c,3 @2z,4 @vx,5 @2c,8 @fj,3 u -nf70r -s @2,1 9 @5,2 7 @5,2 @h,5 o z p 13 \
10 @3v,2 -1r @ca,2 q @cr,b @3p,2 @cr,3 r @h,9 p @cd,3 @cq,2 @cd,6 @co,b z s 13 10 @2j,2 @ee,3 @13,4 @r,4 10 @2l,4 8 -p6ekr @e,6 s @16,3 -u @2,1 h @1h,7 \
@l,1 -t @2,1 @b,6 v o 16 w p @ce,2 -3s @pu,1 f @5,2 2 @5,2 @b,3 @cu,6 @b,2 w @rp,3 @bi,4 @pt,1 @du,3 @b,3 @e5,5 @s0,4 w s @v,2 -1n @r5,2 @10,5 @b,3 0 \
@1m,4 @1b,4 @r4,3 @1b,6 @r4,1 f @rf,4 @tb,5 @b,2 o 16 z p @ck,2 -1s @ck,2 @cu,3 @5,2 @b,3 1 @6,2 -p50sv 3 z @29,3 -l @cx,3 -p5174 @cx,3 p -p5175 1 @2,1 i \
16 z s @r,2 -1a @12,7 s @x,1 1 @2,1 i z s @m,1 -l @o,2 @5,2 g @5,2"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block026
