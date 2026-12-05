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

/-! Deterministic central-range partition subtree with 2902 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block034
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (3 / 8), (616071428571 / 1000000000000)], ![(723 / 800), (7 / 16), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8910, String.intercalate " " [
  "1w 0 ut zk 1 d w 2 40l3e3nt 6dp3394w 0 8df 9vk 1 p 1s 2 3z1py8zf @9,2 gk7 jr4 1 1d 3k 0 wxr 13i8 1 2p 74 2 zkib2wt 1lf9rta8 0 d4z fsw 1 5d e8 2 \
7vsdqpy9 cre66i9s 2 7xbr6kmn @3,1 1 5f e8 0 1u25 270g 1 2r 74 1 5h e8 1 5j e8 0 6nt 7wg 0 1uff 270g 0 1usp 270g 2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 2 \
80ei29zf @x,2 1f 3k 1 2t 74 1 5l e8 1 5n e8 1 2v 74 1 5p e8 1 5r e8 0 gxh jr4 0 xob 13i8 0 1v5z @16,2 2p9 35s 0 y1l @9,2 1vwj @9,2 1w9t @1f,2 1mg6qdqh \
@1c,2 82pk81zz @2c,2 108qfrkz @2o,1 2 41qmgzo3 @36,1 2 85sb3rcr @9,2 2195lgi5 @1u,2 439zwuch @9,1 1 r 1s 1 1h 3k 1 2x 74 1 5t e8 1 5v e8 1 2z 74 1 1j 3k \
1 31 74 1 33 74 1 5x e8 1 5z e8 0 8qp 9vk 0 har jr4 0 yev @1x,2 1wn3 @1x,2 1x0d @3,2 ys5 @9,2 dvj fsw 0 ho1 @i,2 713 7wg 0 zip @c,2 1 2 3 4 5 6 7 8 9 a b \
c d -lpcg2 1kz -lpcn7 e @5,2 -6 @5,2 @b,3 -7 @b,7 e b -lpcuc -9 @2,1 f b -lpd1h -1 @2,1 f a b f @j,2 -15 @o,7 @b,3 @z,j 9 a g @1o,3 -18 @p,4 -5 @1z,5 -8 \
@10,8 g @y,1 -8 @2,1 e g @y,1 0 @1z,3 g @1z,e @z,2 @5,3 @z,6 @1z,3 @z,2 @1z,3 8 h a b i @l,2 -1y @11,7 @b,3 @20,7 f @3z,d j d -lqr0i @20,4 @5,1 @z,3 @b,3 \
@3z,4 @b,4 @z,b h a g @1o,3 @3z,5 @1z,6 @4z,9 @30,7 @3z,5 @1o,3 -16 @3o,3 @1z,6 @3z,5 @24,3 f @3z,b 7 k 9 a l c d -ngk02 -25 -ngk77 e @5,2 -6 @5,2 @b,3 \
-7 @b,7 e l -ngkec -9 @2,1 g l -ngklh -1 @2,1 f a l f @j,2 -16 @j,1 @5,3 @t,2 f @6,3 -8 @b,7 @z,5 f @z,5 9 a m @1o,3 -18 @1z,h f e m @10,4 m @1z,5 m \
@1z,n @z,7 0 @z,2 k h a l i @l,2 -20 @20,7 @b,3 @3z,l j @20,6 -nhyki @1p,3 @b,3 @20,4 @b,4 @3z,8 @20,3 h a m @1o,3 -19 @1z,h @3z,b g a m @1o,3 -17 @1z,j \
@z,2 -8 @z,7 6 7 n 8 9 o b -lpd8m -3y @2,1 f b -lnyvb -1 @2,1 f @b,3 -d @b,3 -lpdfr -1 @2,1 f 9 o g @a,1 -f @c,2 g @n,5 @b,2 @n,3 g @n,3 g 8 9 p b -lnz2g \
-1c @2,1 f b -lnz9l -2 @2,1 g @b,3 -d @b,4 -1 @b,2 9 p g @a,1 -g @c,2 g @c,3 f @b,3 -c @b,7 n 8 h @2c,3 -1z @2c,7 @b,3 -c @b,7 h @2c,3 -g @2c,7 @2n,a f 8 \
h p b -lpdmw -1c @2,1 @2c,5 f @b,3 -c @b,3 -lpdu1 -1 @2,1 f h p g @a,1 -f @c,2 @2n,7 @9,1 -d @2,1 g g @n,4 7 n k 9 o l -ngksm -26 @2,1 f l -nf6fb -1 @2,1 \
g @b,3 -d @b,3 -ngkzr -1 @2,1 f 9 o m @a,1 -f -nf686 f m @n,5 @b,2 -e @2,1 g @b,4 f k 9 p l -nf6mg -1c @2,1 f l -nf6tl -1 @2,1 g @b,3 -e @2,1 g @b,4 f 9 \
p m @a,1 -f @n,2 m @n,5 @b,2 -d @b,7 n k h @2c,3 -22 @1p,2 @2c,5 @2n,5 @b,6 h @2c,3 -g @2c,3 @n,5 @b,2 @n,3 @b,5 k h p l -ngl6w -1d @2c,6 g @b,3 -e @2,1 \
@b,6 h @2c,3 -g @2n,9 @l,1 -d @2,1 @b,6 5 6 q 8 r a b s @ja,2 -5c -lqr7n @jq,4 @5,1 e @b,3 -8 @6,2 @b,4 @mo,e t @mo,3 @o,7 @b,3 @z,7 e e b -lqres -8 @2,1 \
e @z,2 @lo,3 r a g @1o,3 -19 @nd,5 @10,2 @1z,4 @b,7 @lp,b a g @1o,3 -16 @2y,7 @1z,5 @b,6 e g @1x,1 -9 @2,1 g @qn,6 u a b v @l,2 -1z @2p,7 @b,3 @11,9 \
@30,2 @11,2 f b -lqrlx 0 @2,1 f a b w @20,5 -lqr0j -6 w @3,1 6 @2,1 8 e @n,1 6 @k,2 u a g @19,3 -v @19,7 @1k,8 -7 @3k,4 @1k,4 g @1k,5 g @1c,2 -16 @1c,2 \
@5,2 7 @1h,7 q k r a l s @id,2 -1s @jh,3 @5,1 -6 -nhyrn f @b,3 @it,2 @b,6 @ks,b a l t @j,2 -17 @j,2 @o,4 e @b,3 -8 @b,6 @z,3 -nhyys -9 @2,1 @pq,5 g r a m \
@1o,3 -1a @kh,7 @1z,5 @ks,9 @nq,3 @lr,7 @1o,3 -18 @1o,7 t -nhykj -8 @2,1 8 e @1q,1 6 @pe,3 u a l v @k,2 -1m @p,4 -7 @5,2 @b,3 @2o,3 @s,1 -6 @s,3 -nhz5x f \
a l w @a,1 -s @14,2 @5,2 7 @19,4 7 @h,2 u a m v @b,1 -w @2,1 9 @5,2 6 @5,2 @z,6 m @z,4 9 @5,2 @h,7 g 6 q n 8 r @kp,3 -3l @kp,4 0 @l0,5 @nn,5 @b,3 r @l0,a \
@nn,4 @ln,3 @nn,6 r @kp,3 -1d @kp,6 g @b,3 @kd,2 @b,6 r @kp,3 -g @l0,3 @n,5 @l0,4 @b,6 n 8 u @2c,3 -21 @2n,9 -lqrt2 -d @2,1 @b,6 u @nn,c @m,2 @nh,3 u \
@26,3 -y @26,4 0 @mj,2 @2h,5 g @nh,5 u @2h,8 @n,4 @nh,5 @m,2 q n k r @kg,3 -1t @kr,h g r @kg,3 -h @c,2 @b,2 o @5,1 2 @ki,3 r @k7,3 -x @jk,2 l -ngle1 -1 \
@2,1 @ki,4 @jv,3 @b,2 0 @2,1 f r p @9,1 -g @6,2 @5,2 2 @5,2 n k u @17,2 -1n @1w,3 -nhzd2 3 @5,2 @b,3 -2 @b,3 @5,1 @b,3 k u @v,2 -y @10,4 3 @5,2 @b,3 \
@1s,2 @1b,6 4 5 x 7 y 9 a z @11w,3 -5c @xx,7 @b,3 @118,9 z @ch,4 z @107,5 z @j,3 @y8,4 @127,c @z7,4 @z,4 f @z,2 @ff,3 9 a 10 @1o,3 @eg,4 @10,4 @146,5 \
@1z,7 10 @10,4 10 @gf,5 10 @1z,j @z,4 @106,2 @t,2 y h a z @11q,3 -1n @k,7 @b,3 @3t,i g a z @11q,3 @16z,2 @3i,6 @121,7 @1u,6 -9 @13u,4 10 @1i,3 -v @u,7 \
@1t,c @u,4 a 10 @1c,3 -s @i,6 g j -ngk03 -9 @2,1 9 @n,2 @hx,3 7 11 9 a 12 @4v,3 @ll,2 @56,8 -p7rk2 -8 -p7rr7 g @5,2 -7 @5,1 f e -p7ryc -9 -p7s5h f a 12 \
@o,3 -t @1e,2 @50,6 -p7rk3 -8 @2,1 8 @n,2 7 @n,2 9 a 13 c @b,1 -v @d,2 @5,2 8 @i,7 a 13 @u,2 -t @c,2 @5,2 7 @2,1 9 @h,2 6 @h,1 g 11 h a 12 i @2u,1 -1p \
@2,1 8 i @10,a 12 @3d,2 -t @h,2 j @10,6 @h,3 h a 13 @u,2 -w @d,2 @h,2 @f,2 f @1f,2 a 13 @9,1 -u @2,1 g @b,5 x 7 n y 9 o z -nf686 -3m @11m,2 z @11m,5 z \
@11m,4 @b,5 9 o 10 @l,1 -g @n,2 @9,1 0 @ev,3 @120,2 y 9 p z @yo,1 -y @zd,2 z @yq,5 @b,2 @120,3 @a,2 9 p @6,1 0 @123,2 @5,2 2 @5,2 n y h @1o,3 -1o @1o,3 \
@gj,4 @1f,2 -e @11f,4 @6,1 0 @ey,4 @gl,3 y h @11,2 -y @16,3 @en,2 @5,2 @b,3 @1h,4 @b,4 7 n 11 9 o -p6ds6 -1t -p6dzb f o -p7scm 2 @5,2 @b,3 0 @6,1 g @b,2 \
1 @5,2 11 9 p -p6e6g -y -p6edl f @5,2 2 @5,2 @b,3 0 @b,6 g n 11 h @v,2 -1q -p7sjr @10,4 @5,2 @b,3 -1 @1b,4 2 @b,1 f 11 h @1b,6 -p7sqw @10,3 @b,3 @1b,8 5 \
x q y r a z @tq,3 -56 @tq,6 g @b,3 -9 @b,2 @sd,3 @b8,4 a z @th,2 @sd,3 @5,2 @sd,2 @bp,6 r a 10 s @b,1 -v @i,2 @5,2 @i,7 g a 10 @u,2 -t @z,b g y u a z \
@t8,2 -1o @j,2 @5,2 @j,4 @v4,4 a z @1y,3 f @b,2 f @t7,2 u a 10 @u5,3 @c,4 @1n,4 @1m,3 @b,3 g @ub,2 q 11 r a 12 s @b5,1 -1u @1i,2 -p964j @ap,3 g @bl,4 \
@s,2 @b,1 @e1,3 @b,3 r a 13 @a,1 -w @2,1 @b1,6 @b,3 -u @b,4 @n,2 g 11 u @10,3 -1q @10,3 -p96is @d,3 @b,3 @o,4 @b,1 f -p96px g u @10,3 -x @c,4 @n,4 @b,2 \
-v @b,2 -p96it h x q n y r @9z,2 -39 @a4,6 g @b,3 @rk,4 @b,4 y @qd,3 @pd,5 @p2,3 @b,3 @qu,3 @qo,6 y @qd,3 -1o @10,7 @b,3 @1b,9 @qd,3 -z @s5,3 @10,3 g \
@qo,a g q n 11 r @9z,2 -1v @9z,2 @a4,4 g @b,3 -1 @aq,7 11 r @aa,2 @af,6 -p7sy1 g @b,3 @af,3 -p7sqx 2 n 11 u @s,2 -1a @18,7 u -p7scn -1 @2,1 i 11 u @r,2 \
-j @x,2 @r,2 u @3,1 @w,2 i 3 4 14 @24z,4 15 b c 16 -lnzgq -8r -lnznv e @5,2 -5 @5,2 @b,3 -7 @b,4 -6 @5,2 17 b -lnzv0 -a @2,1 g b -lo025 -2 @2,1 g 15 b f \
@j,2 -15 @z,7 @b,3 @z,j 9 15 g @1o,3 -18 @1z,j g @10,4 g -lmlhp -1 @2,1 f 15 g @1z,l f @z,5 f g @1x,1 -1 @1z,2 8 h 15 b i @l,2 -21 @11,7 @b,3 @30,g @11,2 \
f 15 b j @20,a @b,3 @20,9 @z,4 f @z,4 g h 15 g @1o,3 -19 @1z,h @30,6 g @30,2 @5y,4 g @1o,3 -16 @j,2 @2n,5 @1z,8 @1a,3 @z,8 @2y,3 7 k 9 15 l c 16 -nf70q \
-27 -nf77v f @5,2 -6 @5,1 @60,3 @6,1 -7 @6,2 @b,4 f 17 l -nf7f0 -a @2,1 g l -ndt1p -2 @2,1 g 15 l @u,3 -16 @z,7 @6,3 @z,2 @b,6 @z,7 -nf7m5 -1 @2,1 @7z,3 \
m @1o,3 -19 @1o,7 @1z,c m @10,4 m @1z,5 m @1z,5 @o,6 @1z,5 @z,c @1y,2 k h 15 l i @i,2 -1n @2m,6 f @b,3 -8 @2x,i 15 l j @1x,a @b,3 @z,7 @4v,8 @z,4 h 15 m \
@1o,3 -1a @1o,7 @b,3 @4w,9 @z,2 @u,1 f 15 m @1i,3 -r @1i,7 @1t,6 -nf70r -6 @q,2 5 @q,2 6 7 18 8 9 19 b -lmlou -3q @2,1 g b -lmlvz -2 @2,1 g 19 b -lo09a \
-d @b,7 9 19 g @a,1 -f @c,2 g @n,5 @b,2 @n,3 @b,5 8 9 1a b -lmm34 -1f @2,1 g b -lmma9 -2 @2,1 g @b,3 -d @b,4 -1 @b,2 9 1a g @a,1 -g @c,2 g @n,5 @b,2 -c \
@b,7 18 8 h @2c,3 -21 @2,1 @2n,a @b,3 -lo0gf -2 @2,1 g h 19 g @a,1 -g @c,2 @2c,2 -1 @2n,4 @n,4 g @n,3 h 8 h @2c,3 -1g @2n,a @20,3 @b,5 h @2n,8 @2z,3 @b,3 \
@3a,3 @2n,4 h 7 18 k 9 19 l -ndt8u -28 @2,1 g l -ndtfz -2 @2,1 g @b,3 -d @b,4 -1 @b,2 9 19 @9,1 -g @6,1 f @5,2 2 @5,2 k 9 1a l -ndtn4 -10 @2,1 h -ndtu9 \
-2 1a @5,1 3 @5,1 e 9 @6,2 1 @6,1 f @b,4 f 18 k h 19 l -nf7ta -1n @2,1 @1q,8 @9,1 -d @b,2 -nf80f -1 h 19 @6,1 0 @1n,3 @5,1 3 @b,1 f k h @14,2 -10 @1f,2 \
@5,2 4 @5,2 @b,3 @1k,2 @b,6 14 @22h,4 15 b s @gs,2 -51 @h8,3 -lpe16 @h8,3 @b,3 @h8,4 @b,1 @h8,4 @o5,c t @j,2 @k6,4 @z,2 -lpe8b f @b,3 -8 @1a,7 @l5,a g r \
15 g @1o,3 @k6,5 @jv,3 @b,3 @10,4 @n6,f 15 g @1o,3 @k6,2 @2n,6 @b,3 @2y,5 @l5,b @o5,4 u 15 b v @l,2 -22 @2v,2 @30,4 e @b,3 -7 @6,2 @3b,5 17 b -lpefg \
@o5,a w @3z,3 @o,7 @b,3 -8 @1a,6 @z,5 @2,1 @4y,6 u 15 g @1o,3 -1a @p,7 @b,3 @10,9 @o5,9 @p4,3 @1o,3 -17 @o,7 @1z,6 -lpe17 -6 17 @1t,1 5 @q,1 e q k r 15 l \
s @gx,2 -1t @hq,7 @b,3 @mx,e @j0,2 15 l t 16 -ngll6 @i4,4 @5,1 @i4,3 t @jx,6 @b,4 @ix,5 r 15 m @1f,3 -u @1f,4 @1k,3 s @it,1 -7 @2,1 8 @o,2 6 @jl,4 t @a,1 \
-s -ngll7 9 @5,2 7 @5,2 @jc,5 k u 15 l v @1k,2 @mw,3 @h,1 -6 v @3,1 @m,8 15 l w @a,1 -r @2,1 8 @5,2 8 @2,2 17 -nglzg @1k,3 u 15 m @u,2 -v @u,2 @z,b m \
@z,4 9 @g,2 @w,2 e @lb,3 q 18 8 r @id,3 -3r @id,7 @io,8 -1 @b,2 r @io,7 @n,5 @io,4 h @a,2 8 r 1a b -lo0nk -10 @2,1 h @il,7 @9,1 -d @2,1 g b -lo0up -1 \
@2,1 g r 1a g @a,1 -g @c,2 @m,2 1a @5,1 4 @e,1 e 18 8 u @20,3 -1m @20,7 @2b,6 @a,2 u 19 @6,1 @e,2 f @5,2 3 @5,2 8 u @1z,5 g @1n,2 @1c,2 3 @5,1 f u @6,2 0 \
@6,2 @b,5 q 18 k r @hk,2 -1u @hk,2 @hp,5 @b,3 0 @b,7 k r 1a -nf87k -11 @j9,3 @5,1 4 -nf8ep e r @jk,6 @b,1 @jk,5 u @v,2 -1o @10,7 @b,3 @1b,9 u @v,2 -10 \
@16,1 @10,4 @5,2 @b,3 0 @b,4 @1m,2 f 4 14 @20b,4 15 z @x8,3 -5i @su,7 @b,3 @su,8 @xa,1 f 15 z @l,3 @bg,2 @xa,7 @am,6 @8k,3 9 15 10 c @b,1 -t @d,2 @5,2 8 \
@i,5 @yf,3 10 @u,2 -s @c,2 @5,2 @h,2 @9j,4 @1m,2 y h 15 z i @c,1 -1o @e,2 @5,2 7 @j,5 @a2,3 z j @10,3 9 @5,2 @h,7 @x0,3 10 @u,2 -v @d,2 @h,2 @f,2 f @w,3 \
10 @v,3 g @b,2 @av,2 g 7 11 9 15 12 @c,1 -1u -p6ekr g 17 -p50ek e -p50lp g @b,3 -t @b,1 h 17 -p6ez0 @b,2 @3e,3 13 @a,1 -u @n,4 f @c,2 @b,3 @n,3 -p6ez1 e \
11 h @x,3 -1a @l,3 @x,1 f -p6f65 f @18,8 @b,3 h @x,3 -v @n,2 @x,1 f 15 @5,1 -d @5,1 v x 7 18 y @sj,3 -3e @qw,1 e @5,2 3 @r1,2 @b,3 1 @su,7 y @sg,3 @r7,2 \
@sg,6 @sr,c y h @v,2 -1p @s7,5 @5,2 @b,3 @si,6 @1b,3 @si,5 @10,6 @si,5 f -ndtn5 3 7 18 11 9 19 -p50su -1f -p50zz f @5,2 3 @5,2 9 -p50sv 1 @2,1 i 11 9 \
-p5175 -l @2,1 i @5,2 g @5,2 @t,2 h @g,1 -1b -p6fdb i @5,2 g @n,3 h @n,4 @m,2 14 @1t8,4 15 z @k2,2 -4d @74,2 @5,2 @83,a @k7,3 @7l,3 @9h,3 @i5,3 r @7m,3 \
@7z,2 h @7m,5 @b,3 @a9,2 @7x,3 @88,2 g y u 15 z @j3,1 -1q @2,1 @d,5 @1e,3 @9,1 @lk,2 @o,6 u 15 10 @a,1 -w @c,7 @b,3 -t @b,7 q 11 r @7p,3 -1w @8x,5 @7p,1 \
@98,7 @8l,2 r @7p,2 -g @6,1 w @5,2 -e @5,2 11 u 15 -p7t57 -1b @c,3 @5,1 @c,3 @b,3 -h @6,1 x @b,5 x q 18 y @hd,3 -3g @ho,c g @5,2 2 @5,2 y @hd,3 @ho,5 \
@76,2 g r @71,1 0 -nf87l i 18 y @h7,3 -1a @15,6 g u -nf7tb 0 @2,1 i y u @m,1 -l @o,2 @5,2 g @2,1 j q 18 11 r @71,1 -1h @73,2 @5,2 g @2,1 j 11 r @6z,1 -m \
@2,1 j @73,2 @k,2 u @d,1 -t @k,2 @j,2 11 -p6frl -2 @2,1 z 2 3 1b 5 6 1c 8 1d a b 1e -lqr0j -ba @2x7,2 @5,2 @2xc,8 a b 1f @a,1 -r @c,2 @5,2 @h,8 1d a g \
@u,2 -v @z,d g @z,c 7 @h,1 e 8 1g a b -ls5kz -1l @2,1 f @d,2 f @d,2 @b,3 -r @b,6 f 1g a g @a,1 -w @c,7 @b,3 -s @b,7 1c k 1d a l 1e -nhykj @20d,3 @5,2 \
@2vq,8 a l @21v,8 @35,3 m @21v,6 @21k,3 @b,3 @21v,2 g @n,5 k 1g a l -njd4z -1n @2,1 @22v,6 @b,3 -t @2,1 @o,6 1g a m @a,1 @236,6 @n,3 @b,2 @n,2 @1m,5 g 6 \
1c n 8 1d @2tf,2 -3n -lqs07 f @5,2 3 @5,2 @b,3 -2 @b,4 2 @5,2 8 1d p -lpdmw -x @2th,2 e @2vm,3 -lqs7c -d @2ta,2 @e,3 @2ts,3 @b,2 2 @5,2 n 8 1g @y,2 -1m \
@1e,7 @b,3 @1e,5 @b,3 8 1g @v,2 -y -lqseh @10,3 3 @5,2 @b,3 -2 @b,7 1c n k 1d @2sh,2 -1v -nhzk7 @2sm,3 2 @5,1 g @b,3 @2sm,4 @2sx,2 @g,2 k 1d @2sm,a @b,3 \
@21y,5 @b,3 n k 1g @v,2 -1o @1b,4 @10,3 @b,3 -2 @1h,2 @1m,5 k 1g p -nhzrc @1b,4 @5,1 2 -nhzyh g @b,3 -2 @23k,3 @b,4 5 6 1h 8 1i @9a,3 -53 @8n,3 -ls5z8 \
@8y,4 @9l,6 @b,2 -ls66d f 1i @9a,3 -x @c,4 @39w,2 @9l,8 @n,3 g 8 1j a @a,1 -1n @a,2 u @a,2 @8,2 -s -ls5z9 u @e,3 -i @6,1 v @5,2 -d @5,2 1h k 1i @8j,3 -1h \
@7w,3 -njdj8 @9i,4 @86,2 @8,2 v -njdqd g 1i @9,2 -y @8d,2 w @h,5 -njdj9 v k 1j @7,2 -18 @7,2 @5,2 -e @5,1 w @b,3 -i @b,7 6 1h n 8 1i @7b,2 -38 @7g,7 @b,3 \
@7r,9 1i @7r,9 g @b,3 @7r,8 n 8 1j o -ls6di -1n @v,2 -ls6dj 3 @8,3 d @8,4 8 1j @p,2 -j @10,2 @u,5 @b,3 @15,2 g -lqs7d 2 1h n k 1i @72,2 -1i @77,7 @b,3 \
@7i,3 -nhzd3 2 k 1i @6z,2 -j @6z,2 @5,2 3 @5,1 f 1i -nhzrd -1 @2,1 i n k 1j @m,1 -1a -njdxj j @5,2 d @5,1 i k 1j @g,1 -i @i,2 @5,2 e @2,1 j 1b 5 x 1c y \
1d @2hk,3 -58 @fd,8 @b,2 @fd,7 g 1d @2hk,3 -x @n,6 @2hv,4 -u @n,4 @b,3 y 1g @10,3 -1q @d,6 @76,5 @8,1 v @l,2 1g a @17,2 -nhyyt @6g,4 @5,1 w 1c 11 1d \
@2h2,3 -1h @2gq,5 @2h2,2 a @2i0,2 -p96it w 1d @6,2 -i @6,2 @5,2 -f @5,1 x 11 1g @7,2 -1b @c,3 -pakoz -e @5,2 @b,3 @n,2 x @n,5 x 1c n y @e1,3 -3a @e1,4 \
@ec,6 @2ga,4 @b,4 y @ec,g g -ngl6x 2 n y @dy,3 -1a @6g,4 1g @3,1 e @2,1 i y @dp,3 -i @u,2 @5q,1 3 1g @r,1 @5v,2 i 1c n 11 1d -p7scn -1h -p96x3 i @5,2 f \
@5,2 @b,2 -p7sqx -j @2fe,2 @5,2 @2fj,3 n 11 1g @g,1 -1b @i,2 @2,1 f @8,2 @d,1 -1 -p97bd j @2,1 f 5 x 1h y @ca,3 -4f @4z,2 @bk,5 @b,3 -i @b,4 -f @b,1 x y \
@c7,3 -1a @i,2 @ci,8 -j @i,2 @n,5 1h 11 1i @54,2 -1j @4y,3 @5,1 @4y,3 @b,3 -j @6,1 y @5,2 -g @5,2 11 1j @7,2 -1c -pal39 @n,4 @5,1 @1m,3 @6,1 -k @6,2 @b,5 \
x 1h n y 1i @4e,1 -3c @4g,2 @5,2 @4l,2 j y @av,2 -j @4d,2 @5,2 @4n,2 i n y @av,2 -1b @b0,2 @2,1 e y @c,1 0 @2,1 @12,3 11 @44,1 -11 @2,1 x 11 @41,1 0 @2,1 \
y @b,3 -u @b,7 3 1b 14 @uw,4 15 b 1e @1p1,2 -8i @1pc,7 @b,3 @1pc,8 -lpeml e 15 b 1f @a,1 -q @2,1 9 @5,2 7 @2,1 8 @h,4 f 1d 15 g 1e @b,1 -u @d,2 @5,2 @i,2 \
9 @i,5 15 g @u,2 -r @z,6 @h,6 8 1g 15 b 1k @c,1 -1m @e,2 @5,2 6 @10,8 b 1l @1z,2 -lqsln 9 @5,2 @h,5 6 @h,2 @z,2 g @u,2 -w @d,2 @1h,2 @f,2 f @1w,4 @9,1 -s \
@2,1 g @b,5 @vk,3 15 l 1e -ngll7 -1w @1o3,2 @5,2 @1ok,4 @1p2,2 -ngm6l f 15 l 1f @152,3 @1ok,5 f @e,2 @w,2 m @154,3 h @c,2 e @c,1 g @b,3 @154,2 @b,6 k 1g \
15 l @b,1 -1p @15h,3 @10,4 @b,3 @1d,2 @o,6 @n,2 @1b,4 @n,7 @b,2 @n,2 g -nglzh f 6 1c 18 8 1d 19 -lpetq -3e @1nk,3 @5,1 @1nk,3 @b,2 @1nv,5 @b,1 4 @5,2 8 \
1d @1nc,2 -10 @1oz,2 @1p4,4 f @b,3 @1po,2 @1ns,3 @b,3 18 8 1g @v,2 -1o -lpf0v @10,4 @5,2 @b,3 -1 @b,4 3 @5,1 g 8 1g @v,2 -11 @10,3 -lpf80 @10,3 @b,3 \
@1qz,3 @b,2 @1p3,3 1c 18 k 1d @165,2 -1w @16a,3 -ngmdq @16a,3 @b,3 -1 @17f,4 @1ns,4 1d @1p3,3 -nf8ep g @1ns,5 @b,3 @1ns,2 @16p,2 3 18 k 1g @13,2 -1a \
-ngmkv @18,4 @5,1 g @b,3 @18,3 -ngmdr 3 k 1g @u,2 -l @1om,7 1g @10,1 @18k,2 j 14 @v5,4 15 b @91,1 -4t @2,1 f @8j,6 @b,2 -r @2,1 g 17 -lqszw e @b,1 g @n,2 \
g @a,1 -x @c,3 @n,3 g @b,3 -s @b,6 f 8 1j @10,3 -1o @10,4 @1b,6 @o,4 @b,2 -lqt71 g @n,2 @1b,6 @n,3 g 15 @m,2 -lqszx @vk,4 15 l -ni05n -1i @2,1 @8r,8 @9,1 \
-s @b,2 @84,2 @k,2 @6,1 -h @6,1 w @5,2 -d @5,2 k 1j @7,2 -1b -ni0jx @c,4 @5,2 @b,3 -i @n,5 @b,2 6 1h 18 8 1i @7b,2 -3g @7r,7 @b,3 @7r,5 @b,3 8 1i @7b,2 \
-10 -lpff5 @7r,3 3 @5,1 g @b,3 -1 @b,4 4 @5,2 18 8 1j @92,7 @8r,3 1j -lpetr -1 @2,1 j 8 1j @p,2 -m @10,2 -lpf81 4 1j @3,1 e @2,1 j 1h 18 k 1i @74,2 -1j \
@7a,2 @74,2 1i @3,1 f @2,1 j k 1i -ngms1 -l @2,1 j @5,2 f @5,2 18 k 1j @g,1 -1b @i,2 @m,2 k 1j @d,1 -2 @f,2 @j,2 1b 14 @ut,4 @1jz,3 -4u @d8,5 @1jn,3 @b,2 \
@ej,3 @54,2 @k,2 @6,1 @54,4 @5,1 -e @5,2 y 1g @7,2 -1b @c,4 @5g,3 @b,3 @54,2 x @n,5 @u5,3 @1j6,2 -1i -p7tjh @1jm,4 @5,1 x @b,3 @1jm,5 -f @b,2 11 1g @7,2 \
-1c @7,2 @n,5 @b,3 -i @b,7 x 1c 18 y 1d -nf7tb -3i @1it,2 @5,2 g @5,2 y 1d @1iy,3 j @5,2 @c9,2 i 18 y 1g @44,6 y @bm,2 -2 @k,2 @j,2 1c 18 11 -p6fdb -10 \
@2,1 z @1is,2 -3 @2,1 10 @b,2 -p7txr -u @2,1 @b,3 @1j3,3 14 @sk,4 @3e,2 -4k @9a,7 @b,3 @3u,4 @b,1 @3u,2 @sk,3 @7,2 -1c @c,5 @9a,1 x @9l,5 @n,5 y @sk,3 \
@3e,2 -1l @3e,1 y @46,4 @1m,3 @6,1 -j @b,6 z 11 1j 15 -p97pn -1e @c,3 @5,1 @n,3 @b,3 @4h,2 @b,5 z x 1h 18 y @3p,1 -3l @2,1 y y @7u,3 z @b,3 -t @2,1 z \
@b,5 @n,2 @3o,2 -11 @3o,3 -p7uc1 -1 @3z,3 @8,1 -v @7,1 y 1 2 1m 4 5 1n 7 1o 9 a 1p @3wi,2 -bj @3uo,a 1p @3uo,9 9 a 1q @3vd,3 @c,4 -p6dl1 g @b,3 @n,8 1o h \
@10,3 -1q @d,7 @1b,b h @1b,6 -p7ryd @18,4 -f @8,4 7 1r 9 a 1s @9,1 -1f -qyz43 g -qyzid g a @5,1 -f @5,1 w 9 @6,2 -h @6,1 x @5,2 -g @5,2 1r h @7,2 -1c \
@i,2 @n,4 x @b,3 -i @n,4 @b,3 1n 7 n 1o @3u2,3 -3b @3sr,3 @5,1 @3ud,9 -p6ds7 1 1o @3tz,3 -i @3so,7 9 -p6e6h 0 @2,1 h n 1o @3tt,3 -1b @3v4,5 @3u4,3 -p7scn \
0 @2,1 h 1o h @m,1 -j @2,1 i @5,2 g @t,2 7 n 1r 9 -qxlc7 -1f @2,1 h @2,1 g 1r 9 -qxlqh -1 @2,1 i @2,1 g n 1r h -qyzwn -v @2,1 @4,2 g 1r @g,3 z 5 1n q 1o \
r a 1p -p964j -4i @54,4 @3or,4 @b,2 @3or,3 @4v,2 r a @h,1 -h @6,1 @184,4 @5,1 x 1o u @7,2 -1c @c,5 @12v,2 @b,3 -i @i,2 @b,5 q 1r r @4n,2 -1h @4s,3 -r0doj \
@5f,2 y @b,3 @53,4 @b,4 1r u @7,2 -1d @c,5 -r0e2t y @b,3 @n,2 y @5,2 @6i,2 z 1n q n 1o r @4b,1 -3c @4d,2 @5,2 g @4i,3 r -p7sqx -i @178,2 @17c,2 n 1o \
@3ne,2 -u @3ne,2 @17w,2 1o @3n8,2 -1 @2,1 j @h,2 q n 1r @4a,1 -z @2,1 y 1r -qz0ax -1 @2,1 z @b,3 -w @b,7 4 5 1t 7 1u @8j,3 -4t @8j,7 @8u,4 -qxkxx y @8z,4 \
y 1u @8j,3 -1e @2t,3 @n,4 @b,3 @i,3 @5,5 7 1v @10,3 -1g @10,7 9 a -sq6o3 -h -sq72d y @5,4 z 1v @10,3 -1g @3z,2 @n,4 z h @i,2 -i @i,2 -sq6o5 -i 1t 7 n 1u \
@81,1 -2f @2,1 y 1u @7m,4 n 1u @38,1 -x @2,1 z @b,5 7 n -sq7gn -z @6,1 y @5,2 2 @88,3 1t q 1u @6d,3 -3t @5q,7 @6o,5 @2k,5 z 1u @6d,3 -1f @29,3 @n,4 @b,3 \
-j @b,7 q 1v @10,3 -1j @8,1 10 @15,4 10 r @2s,1 -j @2,1 i 1v u -r0dol -h @2,1 i -srl8l h 1t q @2r,3 -1y @2r,2 @60,2 n @5,1 2 @63,2 q @2o,2 -1 -sq7ux z \
@2t,3 @5,1 10 1m 4 14",
  "@hw,4 @28s,2 -7w -p50el v @2gr,5 @b,3 -f @b,4 -e @5,1 w 1o h @7,2 -1c @29k,7 @b,3 @29v,7 x @gn,3 15 -qxm4r -1g @v,2 @5,2 @15,2 x @b,3 -g @6,2 @b,3 \
-qxmj1 @gk,3 @7,2 -1e @7,2 @c,4 y @b,3 -h @b,7 1n 7 18 1o @2g5,2 -3j @2fi,2 @2,1 h 1o -p5175 -4 @2,1 10 @e,2 @9,1 -v @2,1 z @b,2 -3 @b,2 7 18 1r @a,1 -y \
@c,2 @b,2 @8,3 4 -qxmxb 10 @8,1 -2 14 @ez,4 @2t,2 -3o @2y,7 @b,3 @sv,4 @41,2 @5,2 1o u @7,2 -1d @2ct,6 x @b,3 @ti,6 @5,1 y @eq,3 @2t,2 -1i @2y,7 @b,3 -i \
@6,1 z @41,3 @b,2 1r u @7,2 -1f @7,2 @n,5 @b,3 @n,3 -qxm4t -g 1n q 18 1o @sw,1 -2m @sy,2 @3f,5 @b,3 -v @2,1 10 1o @t9,4 q 18 @3f,1 -z -qxnbl x @5,2 4 @5,1 \
z 4 14 @dw,4 @1c,2 -3y @2a,7 9 @1i,1 -h @2,1 i 1u @5p,5 y @1t,2 h @c,2 @2,2 @dh,3 @5,1 -j @9,4 1v @3,1 1 @2,1 10 1t 7 @1k,2 -25 @26,1 y @5,2 3 @1p,2 @b,3 \
2 @6,2 -qxmxd 3 14 @c8,4 @r,1 -2y @10,4 1u u @11,3 j @2,1 h q @19,2 -1 @2,1 11 @1e,4 12 1t @33,3 -27 @13,2 @33,4 10 q @19,1 0 @2,1 14 2 1m 1b 5 1n 1c 1o \
@1te,3 -am @1sr,4 @1ni,2 x @1tp,5 y @b,4 y 1o @1te,3 -1d @1te,7 @1tp,5 @n,6 1c 1r 1d @du,2 -1j @kt,2 @ky,5 @b,3 -j @6,1 @ea,4 @5,2 1r 1g @7,2 -1e @n,7 \
@b,3 @n,7 10 1n 1c n 1o -p96x3 -3e @1nr,2 1o @kt,1 0 @2,1 y @b,3 -v @2,1 y @b,2 @l8,2 z 1c @kv,3 -11 @kv,4 0 @l6,3 -r0eh3 -w @5,1 y 5 1n 1h 1o @1rb,3 -3p \
@1rb,7 @1rm,b 1o @1rb,3 -1d @1rb,4 -g @5,1 z @1rm,4 @i,1 z @b,5 1h 1r 1i @2q,2 -1l @2v,3 -r1s8z @3i,3 1i @h7,1 -j -r1s91 i 1r 1j @4,1 -f @6,2 @5,2 g @5,2 \
1n 1h @30,3 -2f @30,3 @1rd,5 @3a,2 @5,1 z 1h @2u,2 -4 -r0evd @2z,3 3 @5,1 10 1b 5 1t 1c 1u @57,3 -45 @57,7 1d @1p,2 @iy,2 1u 1g @4,1 -g @6,2 @5,2 g @2,1 j \
1c 1v @i,2 -l @7,2 @jg,1 g 1v @5,1 2 @5,1 z 1t 1c @jd,2 -1y @4l,4 @ji,2 10 1c @jd,2 -2 @jd,1 11 -srm15 1 5 1t 1h 1u @37,2 -2y @2w,2 @30,2 1u @3,1 3 @2,1 z \
1h @16,2 -3 @16,1 10 -sszt1 2 @n,2 @13,2 -z @2p,1 11 @18,3 @5,2 1h @13,1 -3 @2,1 13 1m 1b 14 @9t,4 @fl,2 -75 @g1,5 @19j,7 @152,3 @k2,2 z 1o @198,3 -1f \
@15p,7 @19j,5 z @n,3 @5,2 @9t,3 15 -qz0p7 -1k @g1,3 @5,1 @gd,2 z 1d -qz0p9 -i @2,1 j 1r 1g @4,1 -h @2,1 k @2,1 g 1n 1c @fv,3 -24 @fv,2 @18s,2 @152,2 4 \
@18v,2 @e,2 @cp,1 -1 @cu,7 14 @8t,4 @1q,2 -3v @1v,7 1i -p7t59 -j @2,1 k 1o 1j -p97pp -g @2,1 j 1j @9,1 g @5,1 k @8b,3 @1q,1 -n @20,2 @2,1 h 1r -r0f9p 3 \
@2,1 11 1n 1h @1r,2 -26 @1r,2 @5,2 5 -p7uc1 10 @b,2 -qz1hr -2 @1r,2 -qz1ht 4 1b 14 @7n,3 @w,1 -39 @2,1 11 @5,2 2 @5,2 1c -sq899 -2 @2,1 13 @h,2 @f5,1 -15 \
@f7,2 @2,1 11 @q,2 1h @i,1 -1z @2,1 14 @h,1 z @8,2 @14,1 0 @2,1 15 -sq91t 11"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block034
