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

/-! Deterministic central-range partition subtree with 2042 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block023
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (11 / 32), (117857142857 / 200000000000)], ![(1109 / 1280), (3 / 8), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6261, "19 2 1x7stch5 36ujjmkg 0 8df 9vk 1 n 1s 2 y821pkh 1lf9rta8 0 gk7 jr4 1 19 3k 0 wxr 13i8 1 2h 74 2 r83w6l5 19xtf1ts 0 d4z fsw 2 7l0rnr7l \
cre66i9s 0 1u25 270g 1 2j 74 0 6nt 7wg 0 1uff @9,2 4x e8 1 4z e8 0 1usp @9,2 51 e8 1 53 e8 2 3tnwwrm3 6dp3394w 2 7mk53lvz @x,1 2 1j7wiaih 2jvmu3nk 1 1b \
3k 1 2l 74 1 2n 74 0 gxh jr4 0 xob 13i8 0 1v5z 270g 0 2p9 35s 2 7jhe7wj7 @1o,2 y1l @c,2 1vwj @c,2 1w9t @1c,2 55 e8 1 57 e8 1 59 e8 2 7rxy539b @1c,2 \
7qekp8kx @3,2 rrhlj4h @2l,1 2 ywa6e8n @33,1 2 1kanwzl5 @1l,1 2 3wctfiar @1u,2 1yk92pth @3l,1 1 5b e8 0 1 2 3 4 5 6 7 8 9 -lqnub 1bl @2,1 d a -lqo8k d \
-lqofp d 8 9 -ls2er -p @2,1 @b,3 e @b,2 7 8 b @l,1 -s @n,4 @c,3 8 b @l,1 -q @2,1 e @y,4 e 6 c @10,3 -1h @d,7 @b,3 @o,2 d a -ls2t0 @z,3 c @10,3 -s @1n,7 \
@1b,7 @n,4 5 d 7 8 e f -nhveb -1m @2,1 8 @5,2 6 @2,1 7 a -nhvsk 7 -nhvzp d 8 e -nj9yr -q g @c,1 d @5,1 @e,5 e 7 8 h @r,2 -t @r,2 @5,2 7 @w,8 h @u,2 -q \
@u,2 @5,2 6 @z,7 d c @1f,3 -1i @2,1 e @d,2 e @1q,6 @2,1 d a -njad0 @b,2 e c 8 h i @b,1 -t @11,2 @5,2 7 @16,7 8 h @9,1 -r j @u,2 @2,1 8 @w,2 @e,3 4 5 k 6 \
7 l -lqomu -34 -lqotz d @5,2 1 @5,1 e @b,3 -1 @b,7 6 7 m -lqp14 -t 9 -lpant d @2,1 e @8,2 -c 9 -lqp89 d @2,1 e 7 m b @a,1 -f @2,1 e b @i,1 0 @k,3 @b,2 -d \
@b,3 @l,1 0 @p,2 k 6 c @1d,2 -1u @1i,4 2 @5,2 @b,3 @1t,2 e @1t,4 d 6 c @1l,2 -s @v,2 @5,2 2 @5,2 c @1c,3 -1 @1c,7 @27,3 @8,2 e @2,2 5 k d 7 l -nhw6u -20 \
e -nhwdz d @2,1 e @8,2 -d @8,2 @2,3 7 l h @a,1 -f @2,1 e h @a,1 0 @k,3 @b,2 -d @b,6 d d 7 m e -nhwl4 -16 @2,1 e e -ngi7t -1 @2,1 e @b,3 -c @b,3 -nhws9 -1 \
@2,1 e 7 m h @a,1 -e @2,1 d h @l,1 0 @n,3 @b,2 -d @n,2 h @l,1 0 @n,2 k d c @29,2 -1w @29,5 @2h,3 @5,2 @e,3 -1 @20,2 @2v,6 @8,2 @m,3 d c @28,5 d @1x,2 \
@1a,3 @28,5 @b,6 c @1x,3 -f @1x,7 @28,b 3 4 n 6 o @cp,3 -4w @cp,5 -ls305 @eb,4 @d0,6 @b,1 e o @cp,3 -t @c,7 @d0,5 @b,6 6 p 8 @ea,2 @a,2 r @l,3 @k,2 @8,5 \
p @u,3 -u @du,5 @15,5 -r @b,7 n d o @by,3 -1n @by,5 -njak5 e @b,3 -r @ck,3 @b,4 o @bs,3 -u @c,7 @c3,4 @b,7 d p @dk,5 @1b,3 f @1b,7 @b,6 p @1b,5 @n,7 \
@1b,4 @b,5 f 4 n k 6 o @b2,2 -35 @bi,3 -ls37a @bi,3 @b,3 @db,4 @b,4 6 o @bi,a @b,3 -1 @b7,5 @8,2 -d @5,2 k 6 p @y,2 -1h -ls3ef @13,4 @5,2 @b,3 -1 @6,1 e \
@5,2 1 @5,2 6 p @ep,3 @10,3 -ls3lk 1 @5,2 @b,3 -2 @b,4 @1p,2 e n k d o @9k,2 -1o @9p,3 -njara 1 @5,2 @b,3 -2 @b,6 f d o @9m,3 -t @bu,4 @9a,4 @99,2 @8,2 \
@2,3 o @9u,c @k,2 @8,2 @k,3 k d p @1d,2 -1x -njayf @1i,4 @5,2 @b,3 -1 @b,7 d p @y,2 -t @1i,5 m -njb5k -d @5,2 @e,3 -1 @1c,5 @e,4 f 2 3 q 5 r 7 8 s @lw,2 \
-4w @m1,a s @k1,2 @la,3 s @lz,2 -14 @m4,a @k,4 e 7 8 t f u -nhvea -17 -nhvlf e @5,2 -7 @5,2 @b,3 @6,3 @5,5 a t @y,1 -7 @mr,2 t @y,1 0 @m1,3 t g @j,2 -15 \
@j,2 @1i,1 -7 @8,3 6 @8,1 f u -nj9yq @w,4 @v,2 @t,2 @1t,3 r c 8 s @n8,2 -1x @nd,d s @nb,2 @a0,2 7 @5,2 @2w,2 @ng,6 c 8 t @u,2 @at,2 8 i @1m,2 @1r,2 @1z,3 \
@12,2 8 @1o,5 8 t @10,2 -16 @15,4 @1m,4 @15,3 f 5 v 7 8 w @3p,3 -1o @2t,3 @40,6 -p92ya -8 -p935f @5,6 a w @35,2 -p93ck e w @40,2 -p93jp e 8 w @3s,3 -16 \
@4o,3 @3s,3 f g @u,4 e @5,2 -7 @5,2 @z,3 -6 @z,7 7 8 x @1j,3 -18 @p,6 f @1u,5 @b,6 a x @y,1 @1z,3 x @y,1 @1z,4 x @1o,3 -16 @1o,7 @1z,5 @14,3 @1z,4 @w,1 \
-6 @w,2 e @2,2 v c 8 w @4y,3 -1y @2x,6 e i u -pahiq @y,4 @5,1 @y,5 -7 @2u,2 f @3t,4 @57,2 -17 @5z,2 j -pahir 6 @2,1 7 a -pahx0 8 @h,1 f c 8 x @13,3 -v \
@13,7 @1e,8 @5a,4 @1e,2 @2c,2 @1e,4 x @19,2 -17 @19,2 @5,2 7 @1e,7 q 5 k r 7 l s @f0,1 -36 @2,1 d s @rg,5 @b,2 @rg,3 @b,5 7 l t @s3,4 t @c,3 f @b,3 -e \
@b,6 e r 7 m s @ds,1 -17 @fe,2 s @rg,5 @b,2 @p8,3 @b,5 7 m t -ngi0o -e @2,1 e t @n,5 t @se,3 f @b,5 k r c @2c,3 -1y @2c,7 @rs,3 @8,2 @rs,3 c @2k,a e @b,3 \
@37,3 @2k,6 c @2k,7 @hy,3 f @b,3 @1x,2 @b,3 1 @sf,4 @29,2 @il,3 t @il,5 @b,2 @37,3 @b,5 5 k v 7 l w @1o,1 -22 -p93qu e w @1o,1 1 -p93xz e @b,3 -e @b,7 7 \
l x @a,1 -f @c,2 x @a,1 0 @n,3 @b,2 @n,2 f @b,5 v 7 m w @4j,1 -17 -p7pko e w @4a,2 -p7prt e m w @21,2 -p9454 @b,5 f 7 m x @l,1 -g @2,1 f x @a,1 @n,4 x \
@l,1 @n,3 @b,4 f k v c @2c,3 -20 @2n,i c @2c,3 -g @2c,7 @2n,a f v c @2c,3 -18 @2c,3 @4d,2 -p94c9 f @b,3 -e @b,4 1 @b,1 e c @2c,3 -f @2c,3 @a,1 @n,4 @b,2 \
@n,3 @b,2 @n,3 3 q n r o 8 s y @ci,1 -55 @ck,2 @5,2 @lx,4 @hw,1 8 @th,3 s @9,1 -s @us,4 @ts,3 o 8 t @o,2 @jc,2 7 @t,4 @ju,4 @tz,2 8 t z @185,3 8 @5,2 \
@h,8 r p @1c,3 -1k @1c,7 @1n,b p 8 t @a,1 -v @c,6 f @b,3 @1g,2 @b,6 n v o 8 w @27,2 -1p @2c,3 @eb,7 -pai45 f 8 w @2c,4 7 z @h,9 o 8 x @u,2 -v @d,2 @z,b x \
@u,2 -t @c,2 @z,a v p 8 w 10 @1g,1 -1l @1i,2 10 @1z,b @1y,2 @b,1 e @b,2 f @b,2 p 8 x @1s,2 @q,2 d @2,1 8 @1q,7 @1p,3 @q,6 q n k r @wa,3 -37 @ed,5 @uk,2 \
@16r,3 @e,3 -1 @e4,2 @e,2 f @e,2 -e @5,2 r o @dy,3 @wr,3 @e9,4 @gt,8 @b,4 o @e9,a f @gt,5 @b,3 @ew,3 k r @wm,3 -1z @wh,1 @1o,3 @wx,6 -2 @b,7 r @wx,4 \
@1l,2 @wj,2 f @wj,2 -e @5,2 p @1f,3 -2 @i8,3 @yk,7 @h,2 n k v o @cv,3 -1q @d6,8 -paiba -e @cd,2 o l @e,1 -1 @cm,2 e @9,2 @8,2 @e,3 v o @cg,3 -u @bt,1 f \
@cr,4 @fe,8 @d2,4 o @cg,3 -g @n,2 @cr,4 e m @cq,2 @8,2 f @2,2 k v p @1u,2 -20 @1z,4 1 -paiif f @b,3 -2 @1w,3 @5,1 0 @b,2 v p @y,2 -t @1i,2 @y,2 @16,3 -d \
@5,2 @e,3 -1 @e8,3 @5,1 @1y,3 1 2 11 @1q5,4 12 9 f 13 -lpauy -82 -lpb23 d @5,2 -6 @5,2 @b,3 -7 @6,1 e @b,5 14 9 -lpb98 -8 @2,1 e 9 -lpbgd -1 @2,1 e 12 9 \
g @j,2 -12 @z,7 @b,3 @z,g 0 @z,2 7 12 b @1o,3 -16 @p,7 @1z,c b @10,4 b @1z,3 f 12 b @1o,3 -14 @o,7 @1z,c @z,7 @1z,3 6 c 12 9 i @l,2 -1v @30,3 -lqpfe @q,2 \
e @b,3 -8 @11,3 @b,3 @30,c 12 9 j @j,2 -13 @z,5 -lqpmj e @b,3 @z,6 @b,2 @4y,b c 12 b @1o,3 @3z,4 @1o,4 @b,3 @30,4 @1z,5 @30,a 12 b @1o,3 @3z,4 @1z,d @5,2 \
@4y,a e 5 d 7 12 e f 13 -ngiey -20 -ngim3 e @5,2 -7 @5,2 @b,3 @6,3 @5,5 14 e -ngit8 -8 @2,1 e e -ngj0d 0 @2,1 e 12 e g @j,2 -14 @o,4 -6 @5,1 @60,3 @z,6 \
@b,3 @z,b 7 12 h @1o,3 -16 @p,7 @1z,8 @10,4 h @y,1 -7 @10,2 h @y,1 -1 @2,1 f 12 h @1o,3 -15 @1z,h e @z,3 @1z,3 @z,2 @1z,3 d c 12 @7o,3 @l,1 -1x @11,7 \
@b,3 @11,9 @30,7 @20,4 @5p,3 -nhwze @20,4 @5,1 @o,3 @b,3 -8 @b,7 @3z,b c 12 h @1o,3 -17 @1o,7 @b,3 @10,4 @30,f 12 h @1z,g f @5,2 @6x,4 @z,4 f @4y,5 4 5 \
15 6 7 16 9 -lpbni -3o @2,1 e 9 -lpbun -1 @2,1 e @b,3 -c @b,7 7 16 b @a,1 -e @c,2 b @c,3 f @b,3 -d @b,4 0 @n,2 6 7 17 9 -lnxhc -19 @2,1 e 9 -lnxoh -1 \
@2,1 f 17 9 -lpc1s -c @2,1 @b,5 e 7 17 b @l,1 -e f @o,2 @2,1 8 b f @e,1 -9 @2,1 8 @5,2 7 @2,2 17 b @u,1 -k g @i,1 @m,2 7 b g @d,1 -8 @f,2 @5,2 @k,2 8 15 \
6 c @2u,3 -24 @2u,4 @27,3 @35,b c @35,a e @b,3 @n,3 @35,6 c @2u,3 -19 @2u,3 -lpc8x -1 @2,1 @35,8 @b,3 e c @2l,3 -e @c,2 b i @3i,3 8 @5,2 @2i,3 @h,3 -l \
@2,1 f b @t,2 j @u,2 @2,1 8 5 15 d 7 16 e -ngj7i -29 @2,1 f e f -nf4u7 -1 @2,1 8 @5,2 6 @5,2 @h,3 -k @2,1 e e g -ngjen -1 @2,1 8 @2,1 7 7 16 h @d,1 -f \
@f,2 h @o,1 0 @2,1 e @b,3 -d @17,2 h @p,3 f d 7 17 e f -nf51c -19 @2,1 7 @5,2 7 @2,1 8 e f -nf58h -9 @2,1 8 @5,2 7 @2,2 17 e g @g,1 -k @i,2 @5,2 6 @n,3 g \
@g,1 -8 @i,2 @5,2 @n,2 8 7 17 h @g,1 -m @2,1 e h @10,2 -1 @d,2 @12,3 h @x,2 -d @x,2 @1o,2 h @u,2 @h,5 15 d c @3c,3 -1y @3c,3 @2k,1 0 @2,1 e @b,3 @2x,3 \
@b,2 @2x,3 c @3k,7 @n,5 @3k,b c 17 e -ngjls -19 @2,1 e e i @1s,4 @5,2 @2r,3 @h,3 -l @2,1 f e j -ngjsx -1 @2,1 8 @2,1 7 c 17 h @d,1 -f @w,2 h @o,1 0 @2,1 \
e @b,3 -d @q,2 h @p,3 f 11 @24n,4 12 9 y @lg,2 -51 @lr,1 @nv,6 @b,3 -7 @b,7 14 9 -lqpto -8 @2,1 @nv,5 f 12 9 z @mv,3 @j,2 @o,4 d @b,3 @z,2 @b,6 @z,7 \
-lqq0t 0 @2,1 e o 12 b @1o,3 -16 @1z,a -8 @10,6 @nv,3 @10,4 @ou,7 @1z,8 @1t,3 @1z,8 @5,3 @z,5 f b @1x,1 @ou,3 6 p 12 9 10 @l,2 -1w @1p,7 @b,3 @20,9 @30,7 \
-1 @2,1 @3z,3 18 @20,a @b,3 @4y,f @3z,4 p 12 b @1o,3 -17 @1z,j @3z,6 @10,4 12 b @1z,g @3z,f @2y,2 n d o 12 @5p,3 @lg,1 -23 -nhx6j @lw,4 @5,2 @b,3 -7 @6,1 \
d @b,5 @st,d z @j,2 -14 @z,4 @t,2 @b,4 @6,3 @z,7 -nhxdo -8 @2,1 @z,6 o 12 h @1o,3 -17 @10,7 @1z,5 @b,5 f @ou,d @1o,3 -15 @1o,7 @b,3 -8 @1z,8 h @1z,3 \
@ou,6 d p 12 @5p,3 @l,1 -1y @q,7 @b,3 @11,9 @30,6 -nhxkt 0 @2,1 @st,3 18 @20,7 @2o,3 @b,3 @z,5 @2z,4 @z,9 @7z,3 h @1o,3 -18 @k,2 @3t,5 @b,3 @3z,a @10,4 h \
@1z,5 h @1o,3 -16 @2n,7 @1z,8 @3z,a @1z,4 4 n 15 6 o @pd,3 -3p @po,i o @pd,3 -f @2,1 f @st,h o @po,8 0 @oj,2 @po,a f o @p7,3 -f @po,3 @n,5 @b,2 @n,3 \
@pi,3 @n,2 15 6 p 16 9 -lqq7y -1x @2,1 @2n,8 @9,1 -c @b,3 -lqqf3 0 @2,1 e p 16 b @a,1 @2n,2 @2c,6 @b,3 -d @2,1 @2y,6 6 p @sb,e -d @ri,2 @b,5 p @2c,3 -g \
@ru,5 @n,3 @b,2 @n,3 @b,5 n 15 d o @ny,3 -23 @o9,a -c @b,7 o @o9,a f @o9,5 @ok,6 d o @o9,7 @n0,1 0 @2,1 e @b,3 -c @b,7 o @o0,5 @np,6 @o0,b 15 d p @2c,3 \
-1z @ql,7 16 e -nhxry -d @2,1 @b,6 p @2c,3 -g @ql,4 @qw,5 @n,4 @qw,6 p @2c,3 -1a @qf,3 @2n,7 @20,3 @b,5 p @2n,m 2 11 @2k2,4 12 s @198,3 -5e @159,7 @b,3 \
@15k,9 s @gq,4 s @gq,5 s @19j,a @1bt,4 @1ch,9 @z,4 f @z,2 @gq,3 7 12 t @1o,3 @17j,5 @1dh,b @1z,4 t @1z,4 t @1z,3 f 12 t @1o,3 @1ch,5 @t,2 f @b,3 @2y,9 \
@z,4 f @z,2 @1z,3 r c 12 s @198,3 -1z @189,3 @1u,4 @1bi,8 @1c,3 @3z,d @19j,8 @o,3 @1bi,c @z,9 f c 12 t @1o,3 -18 @1bi,c @2a,6 @30,3 @1fh,3 @3z,4 e 12 t \
@1o,3 @3z,2 @1b7,6 @b,3 @2y,4 @2a,4 @3z,b 5 v 7 12 w @1l,3 -23 @1q,7 f 13 -p7pyy -7 -p7q63 e @5,4 f 14 w @12,2 -p7qd8 f w @12,2 -p7qkd f 12 w @60,d @u,1 \
-8 @z,4 -6 @5,2 @z,8 0 @z,1 e 7 12 x @1o,3 -18 @1j,2 @1t,5 @1z,8 @10,4 x @y,1 @10,3 x @y,1 @10,2 f 12 x @1o,3 -17 @2n,7 @1z,5 @14,6 @z,3 -7 @2,1 e @z,5 v \
c 12 w @5p,3 @1ng,7 f i @11,9 @3z,6 e @30,4 @3z,3 @5p,3 @ay,2 @60,8 -p94je @2z,4 @5,3 @4y,9 @z,3 c 12 x @1o,3 -19 @3o,7 @1z,c @3z,c j @4y,6 @1o,4 @b,3 \
@z,4 @24,4 @3z,b q 5 15 r 7 16 s @i1,1 -3r @i3,2 s @1de,3 f @b,3 -e @b,3 @i3,4 7 16 t @ld,3 f t @n,5 @b,2 @ld,3 t @lo,4 r 7 17 s -nf51c -1a @2,1 f s \
@19l,3 f @b,3 -e @b,7 7 17 t @a,1 -f @c,2 t @19d,5 @b,2 @1ce,2 @b,3 @n,3 15 r c @2c,3 @ld,2 e @2c,2 @nd,4 @2n,7 @l1,3 c @2n,7 @m0,5 @2n,b c 17 s @ld,4 \
@2n,7 @kq,4 s @kq,4 c 17 t @ld,4 @2c,5 @b,3 -e @b,3 @m0,3 f 5 15 v 7 16 w @qo,2 -p7qri e w @1hu,2 -p6ce7 f @b,3 -e @b,1 f w @2c,2 -p7qyn @5b,3 x @a,1 -f \
@c,2 x @l,1 @n,4 @b,2 @n,3 x @l,1 @n,3 v 7 17 w @5b,2 -p6clc f w @4o,2 -p6csh f @b,3 -e @b,4 -1 @b,2 7 17 x @a,1 -f @c,2 x @a,1 @n,4 @b,2 @n,3 @b,5 15 v \
c @2c,3 -21 @2n,3 @4d,2 @1p,2 @2n,8 @b,3 c @2c,3 -g @2c,4 @n,4 @2n,7 @b,3 v c 17 w @5b,2 -p7r5s @2c,6 @b,3 -e @b,3 @4o,2 -p7rcx @5b,3 x @a,1 -f @c,2 \
@2c,2 @n,2 g @b,3 @n,3 @b,5 11 @2o8,4 12 s @172,3 -5a @19c,a @12f,2 @13p,6 @po,8 @mo,5 @172,3 @13e,2 @o,6 @19c,8 @14d,4 s @13e,4 @qn,5 o 12 t @1o,3 \
@15d,2 @p,6 @1z,c @lp,7 @qn,5 @1o,3 @1ab,2 @1z,9 @z,7 @mo,3 @1z,4 @nn,5 r p 12 s @172,3 -1z @19c,c @3z,8 @z,1 -7 @17d,2 s @17d,5 s @172,3 @20,7 @19c,9 \
@17d,4 @3z,6 @19c,6 t @19c,5 @3z,6 @1z,a @30,6 e t @1z,5 t @1z,j @z,6 @2y,3 @z,5 n v o 12 w @5p,3 -24 @re,5 @60,4 @jl,1 @jq,6 -p94qj @mo,e @60,d @u,3 \
@mo,4 @z,4 @30,2 -p94xo @mo,6 o 12 x @1o,3 @mo,4 @p,4 @1z,c @mo,c @1o,3 -18 @j,2 @o,5 @b,3 -8 @b,7 14 x @1x,1 @1z,3 @qn,6 p 12 w @5p,3 -21 @60,9 @11,a \
@30,6 @51,2 -p954t @3z,3 @5p,3 @1gb,7 @60,3 @z,k p 12 x @1o,3 -1a @p,7 @1z,8 @5,3 14 @x,1 -7 x @v,2 @1w,3 x @1l,3 -19 @g,1 g @l,5 @1w,c @w,2 @t,2 q n 15 \
r o @ng,3 -3e @q3,7 @b,3 @n4,3 @o2,5 o @ng,3 @194,3 @ng,5 @b,3 @oe,3 @nr,6 o @nr,5 e @ng,2 @mt,3 @b,3 @n4,3 @b,5 o @ng,3 -g @ng,7 @nr,b 15 r p @2c,3 -21 \
@q3,6 @2n,3 -nhxry -e @1b4,2 @b,5 p @2n,d @n,4 @2n,6 p @2c,3 -1b @2c,7 @2n,b p @2n,m n 15 v o @ng,3 -25 @ng,7 @nr,b o @nr,n o @ng,3 -1b @ng,7 @nr,b o \
@nr,7 @a,1 -1 @2,1 @nr,8 @9,1 @n,3 15 v p @2c,3 -22 @2n,9 @4o,2 -p95by @b,6 p @2n,6 @2b,2 16 @h,1 1 @2e,3 p @23,3 -w @1g,1 g @23,2 @1r,4 @2e,a p 17 @9,1 \
-g @2v,3 @5,1 1 @5,2"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block023
