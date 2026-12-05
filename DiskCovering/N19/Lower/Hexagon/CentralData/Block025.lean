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

/-! Deterministic central-range partition subtree with 2234 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block025
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (5 / 16), (616071428571 / 1000000000000)], ![(1109 / 1280), (11 / 32), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6837, "19 2 40l3e3nt 6dp3394w 0 8df 9vk 1 l 1s 2 3z1py8zf @9,2 gk7 jr4 1 15 3k 0 wxr 13i8 1 29 74 2 zkib2wt 1lf9rta8 0 d4z fsw 1 4h e8 2 7vsdqpy9 \
cre66i9s 2 7xbr6kmn @3,1 1 4j e8 0 1u25 270g 1 2b 74 1 4l e8 1 4n e8 0 6nt 7wg 0 1uff 270g 0 1usp 270g 2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 2 80ei29zf \
@x,2 17 3k 1 2d 74 1 4p e8 1 4r e8 1 2f 74 1 4t e8 1 4v e8 0 gxh jr4 0 xob 13i8 0 1v5z @16,2 2p9 35s 0 y1l @9,2 1vwj @9,2 1w9t @1f,2 1mg6qdqh @1c,2 \
82pk81zz @2c,2 108qfrkz @2o,1 2 41qmgzo3 @36,1 2 85sb3rcr @9,2 2195lgi5 @1u,2 439zwuch @3f,2 1 2 3 4 5 6 7 8 9 a b -lmjb6 1e3 -lmjib d @5,2 -5 @5,1 c \
@b,3 -6 @b,6 d c 9 -lmjpg -9 @2,1 e 9 -lmjwl -2 @2,1 f 8 9 @j,3 -12 @z,7 @6,3 @z,j 7 8 e @1o,3 -13 @p,4 @u,3 @1z,c e @y,1 -a @2,1 f e @10,2 -ll5c5 f 8 e \
@1z,8 @t,3 @1z,c @z,2 @1z,3 @z,3 @1z,2 6 f 8 9 g @l,2 -1v @q,7 @b,3 -7 @30,f -1 @2,1 e 8 9 h @3z,9 d @b,3 @20,5 @5,3 @z,5 f @3z,4 e f 8 e @1o,3 @3z,8 \
@b,3 @30,g @1z,4 e @1z,e @2y,9 @z,4 @4y,4 @3z,2 5 i 7 8 j a b -ndqv6 -1y -ndr2b d @5,2 -6 @5,2 @b,3 @6,3 @5,2 -5 @5,2 c j -ndr9g -9 @2,1 e j -nccw5 -1 \
@2,1 e 8 j @j,3 -12 @z,7 @6,6 @z,c -ndrgl -1 @2,1 f 7 8 k @1o,3 -14 @1z,j k @10,3 f k @1x,1 -2 @2,1 f 8 k @j,3 -13 @1z,c e @b,5 @z,7 @1x,1 -2 @1z,2 i f 8 \
j g @l,2 -1w @11,7 @b,3 @30,d f @30,2 @11,3 8 j h @20,9 e @b,3 -7 @20,8 @z,a f 8 k @1o,3 @3z,7 e @b,3 @10,9 @30,7 @4z,3 8 k @1o,3 @z,5 @2n,3 @b,3 @2y,5 \
@1a,3 @3z,b 4 5 l 6 7 m 9 -ll5ja -3s @2,1 f 9 -ll5qf -2 @2,1 e m 9 -lmk3q -c @2,1 @b,5 f 7 m e @l,1 -e @n,2 e @c,4 @b,3 -d @b,7 6 7 n 9 -ll5xk -1b @2,1 f \
9 -ll64p -2 @2,1 f @b,3 -c @2,1 e @b,5 7 n e @a,1 -d @n,2 e @n,5 @b,a l 6 f @2c,3 -1w @2c,3 -lmkav @20,4 @2n,4 e @b,2 -1 @2,1 e f m e @a,1 -d @c,2 @2c,2 \
-1 @2n,4 @b,3 f e @y,2 @2,1 f 6 @2c,4 @2n,j @2c,c @b,b 5 l i 7 m j -ncd3a -1y @2,1 e j -ncdaf -1 @2,1 e @b,3 -c @2,1 f @b,2 -2 @2,1 f 7 m k @a,1 -e @c,2 \
k @c,4 @b,3 @n,3 @b,5 i 7 n j -ncdhk -1b @2,1 f j -ncdop -2 @2,1 f @b,3 -d @b,7 7 n k @c,4 k @n,5 @b,9 g l i f m j -ndrnq -1y @2,1 @2c,6 @b,3 -c @b,3 \
-ndruv -2 @2,1 f f m k @a,1 -e @c,2 @2n,7 @n,4 k @n,4 i @2c,4 @2n,i g @2c,4 -e @2n,c g @b,5 3 4 o 6 p 8 9 q @ja,2 -51 @jf,3 -lnxvm @jf,3 @b,3 @lp,i f 8 9 \
r @u,2 @kp,4 @5,1 @o,3 @b,3 @z,4 @1a,4 @z,4 r @lp,2 @2,1 8 @12,2 -9 r @ls,2 @2,1 8 p 8 e @1u,3 -1c @lk,7 @25,c @lv,3 q @26,2 @16,2 @11,2 -a @28,3 e @1x,3 \
@nw,2 e @28,h e @26,2 @38,2 8 @5,2 6 @15,3 @29,2 -9 @29,2 @5,2 7 @2,2 6 s 8 9 t @x,2 -23 -lny2r @12,4 @5,2 @b,3 -7 @b,7 c 9 t @1d,4 @5,2 7 @2,2 9 t @1d,4 \
@5,2 @1d,2 8 8 9 u @v,2 -1b @10,7 @b,3 -6 @b,4 @5,2 e c 9 u -lny9w -9 @2,1 7 @5,2 7 @2,1 @z,3 @1b,4 @5,2 6 @5,2 s 8 e @2c,3 -1c @11,7 @2n,5 @4b,4 @2n,3 e \
@2n,9 @z,3 @1c,3 7 @2n,6 e @2n,n e @2n,4 8 @2n,4 7 e @2n,7 @1b,3 o i p 8 j q @l7,2 -28 @ln,7 @b,3 @ln,9 @rl,a 8 j r b -nf5fm @mm,2 e @5,2 @t,3 @b,3 @z,4 \
@5,1 @pk,5 r @10,3 8 @5,2 7 @5,2 j r @14,1 -a @2,1 8 @2,1 7 p 8 k @1x,3 -15 @oj,7 @28,8 @st,a @ou,6 @28,5 @1x,3 @2w,3 @b,3 @pt,4 @b,4 @st,c s 8 j t @l,2 \
-1x -nf5mr @11,4 @5,1 e @b,3 -7 @6,2 @b,5 c j t @12,3 7 @5,2 @39,4 t @16,1 -9 @39,2 @5,2 7 @5,2 8 j u @v,2 -1c @10,7 @b,3 @1b,2 @4k,4 @5,2 c j u -nf5tw \
-9 @2,1 8 @5,2 7 @5,2 j u @1b,4 @5,2 @1b,3 s 8 k @2c,3 -1e @1c,6 d @b,3 @6,3 @1c,6 k @2n,4 8 @2m,2 @4q,7 @23,3 -14 @3p,7 @2e,5 @3p,7 k u @12,2 @29,2 \
@2d,2 @12,5 4 o l 6 p @qp,3 -3u @r0,5 @q2,2 @r0,4 r @qp,2 @2,1 8 @e,2 -9 @e,2 p @qs,3 -e @r3,3 @rf,3 f m e @o,2 @r4,2 8 @5,2 7 @5,2 @h,2 -a @r9,3 p n 9 \
-lmki0 -1b @2,1 @r9,8 @9,1 -c @b,3 -lmkp5 -2 @2,1 f p n e @a,1 -e @c,2 @r9,7 @n,4 e @n,4 l 6 s m 9 t @1o,1 -1x @1q,2 @5,2 @1v,3 9 t @1w,3 8 @5,2 7 @5,2 m \
9 u @g,1 -k @i,2 @5,2 @n,4 u @n,4 @5,2 @n,3 s m e @16,2 -m @1b,7 e @1b,b e @1b,4 7 @1b,5 e @16,2 @4n,2 @1b,6 6 s @3o,3 -1j t @3,1 @36,2 8 @3r,2 -9 @34,2 \
n 9 u @a,1 -d @c,2 @5,2 7 @h,7 s n e @u,2 -f @d,2 @h,2 @40,2 -1 @w,3 e @w,a @h,2 @w,3 o l i p @ss,3 -21 @ss,4 -1 @s5,2 @b,3 -d @t3,7 p @t3,7 @n,5 @b,2 \
@n,3 @t3,6 p n j -nds20 -1b @2,1 @t3,8 @9,1 -c @b,3 -nds95 -2 @2,1 f p n k @a,1 -e @c,2 @ss,2 -1 @t3,4 @9,1 -d @b,3 @n,3 g l i s m j t @vr,3 7 @2,2 @2q,7 \
u @24,3 8 @5,2 @h,2 8 j u @g,1 -9 @2,1 8 @2,1 7 s @2z,8 @2o,3 @2z,8 @17,3 i s @2o,3 -1c @2,1 g @2o,5 @b,3 @2c,2 @b,6 s @2z,7 @2o,4 @2z,b 2 3 v 5 w 7 8 x \
@1ch,3 -59 @lw,7 @1cs,8 @j0,4 x @m7,4 x @1er,3 f 8 x @j,3 @18t,8 @1er,8 @z,8 f x @jz,4 7 8 y @1o,3 @ly,8 @1z,5 @b,6 c y @10,4 y @1z,5 y @1z,8 @t,3 @6,3 \
@1br,7 e @z,7 @1z,4 w f 8 x @1ch,3 @1iq,2 @1p,6 @1er,c @30,7 @j8,4 x @1ch,3 @2z,7 @1er,b @4y,8 @z,4 f 8 y @1o,3 @10,2 @1er,9 @4z,9 @30,7 @1z,4 y @1z,a \
@1er,6 @3z,h 5 z 7 8 10 @5p,3 -20 @60,9 -p4yf6 -6 -p4ymb e @5,5 c 10 @12,2 -p4ytg f 10 @1kr,2 -p4z0l f 8 10 @2k,3 @40,8 d @u,2 -7 @z,e @30,2 @z,2 7 8 11 \
@1o,3 -16 @p,7 @b,3 @10,9 11 @y,1 @10,3 11 @y,1 @10,3 8 11 @1o,3 @z,8 @b,3 @2y,5 @14,3 @z,5 g @z,2 @2y,2 g z @30,3 @5p,3 @3z,2 @60,8 @11,a @30,4 g @30,2 \
@3z,5 @7z,d @3z,k @30,3 @1o,3 @30,5 @u,3 @1z,8 @3z,g @1o,3 @3z,8 @1z,5 f @3z,g v 5 l w 7 m x -ncd3a -3w @1gh,2 x @1hf,3 f @b,3 -d @b,4 @1hf,5 y @1hf,3 g \
y @c,4 @b,3 @n,3 @b,4 g w 7 n x -ncdhk -1c @1e5,2 x @1eh,4 @b,3 @1eg,2 g @b,4 f 7 n y @c,4 @b,2 @8,3 2 @v,2 y @lx,4 l w f m x @ka,1 -1z @kc,2 @2k,7 @kn,4 \
x @1hc,6 y @la,3 @2k,8 @n,4 y @la,4 w f @2k,8 @nm,4 @b,2 @1hc,3 @2v,5 f @2k,5 @2c,3 @37,4 @b,2 @n,3 @b,5 5 l z 7 m 10 @48,1 -21 @4a,2 10 @2o,5 @b,2 @4w,3 \
@b,2 @4l,3 7 m -p4z7q -e @1n4,3 11 @6,1 1 @2,1 g -p4zev -2 z 7 n @1e,1 -x @1b,1 e @5,2 2 @5,2 @b,3 1 @b,7 l z @1f,3 @3e,1 -1l @y,1 @1q,8 @3r,2 @b,3 @3r,2 \
@1c,1 f f @1l,3 -e @c,2 @9,1 -1 @8,3 2 @8,4 z f n 10 @1u,2 @3a,2 @47,2 @8,3 @65,3 @8,2 f n -p4zm0 @1z,4 @5,1 2 -p4zt5 e 3 v o w p 8 x @18n,3 -4t @d1,7 \
@1b6,c @l0,c @18n,3 @d1,4 @18y,6 @l0,5 @b,4 @oz,b p 8 y @1o,3 -16 @e1,7 @b,3 @o0,g @l0,5 @1o,3 @1z,k @z,a w s 8 x @17z,3 -1z @1by,5 @1ax,6 @11,5 @b,2 \
@3z,d @17w,3 -15 @1al,c @z,8 @1ak,3 @z,6 s 8 y @1o,3 -17 @1o,7 @1z,c @30,4 g @o0,4 g 8 y @1o,3 -16 @1z,j y @1z,4 @3z,5 o z p 8 10 @5p,3 -22 @60,9 @i2,a \
@l0,9 g 8 10 @5p,3 @6z,4 @60,6 @l0,5 -p6czm @l0,d g p 8 11 @1o,3 -17 @l0,6 f @1z,5 @l0,g g 8 11 @1o,3 @z,4 @1o,4 @1z,5 f @b,2 @5,3 @z,b z s 8 10 @5p,3 \
@3z,2 f @4v,5 t @17,5 @11,3 -p6d6r f @o0,b 8 10 @60,d @u,4 @z,7 @60,2 @z,7 s 8 11 @1o,3 @30,8 @b,3 @30,7 @3z,4 -8 @oz,9 @1o,3 -16 @1j,1 @2n,6 @1z,5 @1a,4 \
@5,2 @oz,8 @3z,3 v o l w p @m4,3 -3y @m4,4 @17y,4 @mf,7 @b,3 p @mf,5 @m4,6 @mq,7 @n2,3 g w p n x @17p,3 @oz,8 @17d,3 g x @172,4 p n y @a,1 -f @oz,2 @mf,7 \
@n,4 @b,5 l w s @2c,3 -20 @2n,i s @2c,3 -f @2c,7 @2n,c s @2c,3 -1d @2c,7 @2n,b s @2n,4 @2c,3 @n,5 @2n,6 @9,1 -1 @1az,2 o l z p @n1,3 -23 @oa,2 @n1,2 -2 \
@mk,1 g @b,3 @n0,2 @b,6 p @n4,3 -f @ox,3 @nc,4 @p5,4 -1 z p @n4,3 -y @mt,1 @th,2 @nc,3 @1q,1 1 @8,2 @n1,1 -1 p @nc,3 @n7,2 @nc,5 l z s @1o,3 -1m @1z,i s \
@1z,h s @1r,3 -x @1g,1 f @1r,2 @8,3 2 @1z,3 -2 s @1z,4 @pg,4 @5,2 1 2 12 @312,4 13 9 a 14 -ll6bu -8p -ll6iz c @5,2 -5 @5,1 d @b,3 @6,2 @b,6 15 9 -ljs5o \
-a @2,1 f 9 -ljsct -2 @2,1 f 13 9 d @j,2 -12 @j,2 @o,5 @6,3 -6 @b,7 15 9 -ll6q4 -a @2,1 @z,3 -3 @z,2 7 13 e @1o,3 -13 @p,7 @b,3 -6 -ljryj @10,7 e @1z,4 e \
@1z,5 e @1z,n e @1z,4 @z,5 6 @30,3 g @l,2 -1w @3o,4 -4 @5,2 @b,3 @w,3 @16,5 @30,7 -ll6x9 -2 @2,1 @z,3 h @20,a @b,3 @3z,f @z,4 @30,3 @1o,3 @3z,5 @u,3 \
@1z,8 @30,a @1z,5 e @1o,3 @4y,8 @1z,5 e @2y,6 @z,4 g @z,2 -3 @2,1 g 5 i 7 13 j a 14 -ncdvu -1z -nce2z d @5,2 -6 @5,2 @b,3 -5 @b,4 @5,3 15 j @60,2 -ncea4 \
f j @60,5 j @j,3 -13 @o,7 @15,6 @z,7 @x,1 @z,2 g @z,2 -3 -nceh9 g 7 13 k @1o,3 -14 @p,7 @b,3 @10,9 @z,2 @u,1 d 13 k @d,3 -n @2s,6 @84,3 @t,a k @1t,4 @w,1 \
-3 i @2r,3 g @i,2 -1i @n,7 @b,3 @2r,d f j @z,1 -2 @2r,2 13 j h @3q,a @b,3 @z,j f 13 k @1o,3 -15 @2s,2 @2x,5 @1z,c @2x,4 f @z,2 13 k @1l,3 -o @w,7 @1w,8 \
@b,3 @w,6 k @1w,4 4 5 16 6 7 17 9 -ljsjy -3z @2,1 f -ljsr3 -2 @8,3 3 @8,2 9 @9,2 @2,1 f 7 17 @9,1 -d @6,1 d 17 e @h,4 @8,1 -3 6 7 18 -ljsy8 -y -ljt5d d \
@5,2 3 @5,2 @b,3 2 @b,7 16 6 f @1f,3 -1h @1f,7 17 9 -ll74e -c @2,1 @b,6 f @1l,3 -e @2,1 g e @1m,2 @2,1 g 17 e @l,1 -d @2,1 @b,3 @n,3 6 f 18 9 @1k,1 -1e \
@2,1 g @1m,1 -3 @8,3 4 @2,1 f 9 @9,2 @2,1 g f @23,2 -e @28,3 e @h,4 @8,1 -2 5 16 i @3f,3 -1k @18,1 c 17 j @3f,3 g @1t,2 7 17 -nceoe 3 @3t,3 @5,2 -ncevj d \
i @3f,3 -z @3f,4 4 @3q,e i f @19,3 -1j @y,1 @19,2 -2 17 j @6,1 2 @8,2 j @9,2 @19,1 @3n,3 @9,1 -d @1f,2 @1k,6 @2r,3 @5a,8 @b,3 @1k,2 e 18 -ncf2o @b,3 12 \
@2x2,4 13 9 q @fa,2 -4p @fq,7 @b,3 @hp,j 13 9 r @io,a @b,3 @z,j p 13 e @1o,3 -14 @1z,j @hp,a 13 e @1o,3 @io,8 @1z,c @z,7 @1z,3 6 s 13 9 t 14 -lmkwa -1x \
@q,3 @5,1 @q,3 @b,3 @11,4 @b,4 @3z,d u @j,2 -12 -lml3f @o,4 @5,2 @b,3 @z,6 @b,2 @z,a g s 13 e t @2k,2 -15 @1z,9 @30,5 @b,3 e @30,3 -b @30,7 13 e @1o,3 \
@3z,4 @1z,9 e @5,3 @b,1 @z,4 @nm,8 o i p 13 j q @fm,2 -21 @g2,7 @b,3 @ix,l r @ln,4 @z,6 @b,3 @mn,f @kv,2 @z,2 p 13 k @1o,3 @ix,2 @p,5 @1z,4 -7 @1b,7 \
@lu,6 @i1,2 @10,3 13 k @1z,e @z,g @2y,2 f i s 13 j t @qm,4 e 14 -ndsga @q,3 @b,3 @30,4 @b,1 @30,b @11,3 13 j u @j,2 @20,4 @o,2 -ndsnf @60,3 @15,3 @z,5 e \
@4y,b s 13 k @1o,3 -16 @1z,e @pt,a @m0,5 13 k @1o,3 @nv,4 @z,4 @1z,5 @b,6 @mz,c o 16 6 p @l1,3 -40 @l1,3 -ll7bj -2 @2,1 @lc,8 @b,4 p @l1,5 f e @n,5 @b,2 \
@n,3 @b,4 g 6 p @lc,5 @l4,3 -2 @2,1 @ln,3 -ll7io -c @2,1 g @lf,5 p @la,3 -e @la,4 18 e @i,1 3 @k,2 e @k,4 16 6 s @29,3 -1y @my,2 @29,2 -3 @1m,2 @b,3 \
@n9,3 @2k,5 s @29,3 -e @nl,3 @n,5 @nw,6 @n,4 6 s @29,3 -1e @29,3 -ll7pt -3 @2,1 g @2k,5 f @b,2 -2 @b,2 s @2c,3 -e @c,2 @2c,2 @37,2 g @b,3 -d @2n,3 @y,4 o \
16 i p @mm,3 -21 @2,1 f j @m9,1 @mm,2 g @b,3 -d @mx,3 @9,1 -3 @b,2 p @ms,2 -e @mx,3 k @my,2 @h,2 @r,2 i p @mk,2 @ok,4 @5,1 4 -ncf9t d @b,3 2 @6,2 @n0,3 \
@5,1 e 16 i s @1f,3 -1k @1f,4 @oc,3 @b,3 -c @21,7 s @1l,3 -e @c,2 @b,2 @1t,9 s 18 j @1u,2 @2,1 g @1g,1 -2 @8,3 3 @8,3 -3 s @1z,4 @oz,4 @24,2 2 12 @2pz,4 \
13 x a -ncdvv -4w @ap,2 7 @9q,2 @8,2 -6 @2,1 8 @11g,2 3 @9p,1 e 13 x @b7,3 -p @ec,7 d @n,2 @8,2 8 @126,6 e 7 13 y @13,2 -p @2,1 7 @5,2 8 @18,4 4 @12o,3 y \
@x,2 @h,2 8 @5,2 @h,5 @1p,3 w f 13 x @zz,3 -1k @10a,j @1u,4 13 x @zw,3 @2k,8 @b,3 @h7,9 @t,4 f 13 y g @1z,1 -q @33,4 e @8,2 @3y,5 @2q,5 @1e,c @n,9 5 z 7 \
13 10 @3s,2 -1l @f,2 @5,2 7 @k,6 e @h,2 @3x,7 @h,8 7 13 11 @28,2 @2,1 g @c,2 c @t,3 11 @o,2 @c,2 @4n,5 @e,3 z f 13 10 @2s,2 -1m @e,2 @5,2 @5n,7 @1q,3 \
@2m,2 @x,2 9 @5,2 @1q,8 f 13 11 @3z,3 @1f,9 @e,2 @w,4 @e,5 d @e,2 v 5 16 w @10g,3 -3n @yw,7 @b,3 @6,3 @5,5 w @14h,7 @yw,4 7 @6,5 @c7,6 w @107,3 -1l @v,1 \
e @5,2 2 @5,2 @b,3 @6,3 @5,5 w f @di,3 @b8,4 @bd,3 @b,3 @bj,7 e 5 16 z @2c,3 -1m @2c,6 e @b,3 @1c,8 z @2c,3 @1c,8 7 -ncf2p 3 @2,1 g 16 z @26,3 -18 @2h,c \
@2m,6 z @2h,c @15,4 12 @2et,4 13 x @sk,3 -4j @uu,a @ap,d 13 x @se,3 @a4,8 @uo,c x @1fi,5 -2 p 13 y @1f,3 -q @1q,8 @b1,8 e 13 y @19,3 @n,8 @1k,5 @2d,b w s \
13 x @rt,3 -1l @k,7 @s4,5 @v,7 @2f,7 13 x @rq,3 @1r,4 @s1,g @w,7 s 13 y @1i,3 -r @1i,4 @um,3 @b,3 @51,e y @1f,3 @51,4 @1q,6 @t,3 f @1q,6 @t,4 o z p 13 10 \
@4p,2 -1n @4p,2 @5,2 @d4,2 9 @dl,7 r @cp,4 @5,2 @e2,8 p 13 11 @u,2 -r @z,4 @i,2 @z,7 11 @z,5 -p500b @e2,5 f z s 13 10 t @1w,4 @5,2 @j,5 @x,2 @fy,3 @2y,3 \
@42,2 f -ndsgb -6 u @i,1 7 @2,1 @1h,6 s 13 11 t @b,1 -r @x,2 @z,4 @f6,3 @e,2 @r,2 @e,2 9 @e,3 -p50ek @1w,3 v o 16 w @rj,3 -3o @cx,7 @b,3 @bn,2 @b,6 w \
@rr,4 @bs,7 @rr,5 @e9,6 16 w s @e8,4 @d3,3 @10,3 @b,3 @fk,9 @qs,3 @1b,5 @10,3 @r3,8 @5,2 f o 16 z @2c,3 -1o @11,7 @2n,5 @ef,7 @2n,8 @1c,3 p @ed,1 2 @2,1 \
h 16 z @26,3 -19 @2h,f @b,3 z @26,3 -10 @21,2 @26,5 s @15,4"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block025
