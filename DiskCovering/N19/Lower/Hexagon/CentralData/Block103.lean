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

/-! Deterministic central-range partition subtree with 2487 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block103
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(4111 / 6400), (1 / 2), (830357142857 / 1000000000000)], ![(87 / 128), (17 / 32), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨7629, String.intercalate " " [
  "1k 2 r w 0 6j1 9vk 1 x 1s 2 2o4u0rbt 36ujjmkg 0 cvf jr4 1 1t 3k 0 pk7 13i8 1 3l 74 2 5bhzblbf 6dp3394w 0 a6r fsw 2 24r4o7zt 2jvmu3nk 0 1fb1 270g 1 77 \
e8 1 3n 74 1 7b e8 1 79 e8 0 56p 7wg 0 1fob @i,2 75 e8 0 1g1l 270g 2 am89x9an cre66i9s 2 5d1crfzt @13,1 2 apb0synf @6,2 aque8tbt @3,1 1 1v 3k 1 3p 74 1 \
7d e8 1 7f e8 1 3r 74 1 7h e8 1 7j e8 0 d8p jr4 0 qar 13i8 0 1gev 270g 0 ak1 fsw 0 qo1 @9,2 1h5f @9,2 1hip @1i,2 auotug0r @1c,2 25tw2x2h @2f,1 2 2phaa4o5 \
@33,1 2 5e6vuc03 @1o,2 aw87aap5 @c,2 5fq9a6oh @6,2 63 74 2 auazhhcn @9,2 ocgf801 spmvwn4 2 asrm1mo9 @6,2 26d9s9lt @r,2 2q5ietcb @r,2 axdqd6pf @9,2 \
5fjc3pcf @3l,2 87mhoii3 @6,1 0 44cjmy6p @6,2 89rova8p @6,2 ioe5ji9 @r,1 0 1 2 3 4 5 6 7 8 9 -5lvax 23o @2,1 k a 9 -5lvp6 -7 @2,1 l 9 -5lvwb -e @2,1 l \
@h,3 -e @h,5 -6 @2,1 k @h,2 -d @2,1 k 7 8 b @g,1 -s @2,1 l a b @z,4 b @i,2 -5khbv k @h,3 -e c @10,2 @2,1 e @k,3 -k @k,4 @1j,3 6 d @1l,3 -1k @1l,7 @22,8 \
-5n9vd -e e @13,5 @k,2 @13,3 @k,5 d 8 b f @h,1 -t @j,2 @5,2 7 @1r,d 8 b @16,2 -f @i,2 @5,2 @n,2 f @n,3 -l @n,6 m 5 g 7 8 h i -5kgqh -2d @l,1 d @5,2 8 \
@2,1 d a h -5kh4q -k @2,1 l h @3m,1 -e @2,1 m 8 h @3m,2 -g @1d,2 @5,2 @1d,4 h @1d,2 @n,7 7 8 j @16,2 -t @2,1 e i -7boah 7 @2,1 e a j @1b,2 -7booq l j \
@o,2 -7bovv m 8 j c @l,1 @1b,4 @n,3 f @n,3 -l @n,1 m @n,2 -f @n,2 g d 8 h @3v,2 -1n @1v,2 @40,6 @20,3 @2,1 m h @40,5 h @40,b @n,7 -f e @41,2 @2,1 f d 8 j \
@19,2 -19 @1e,3 @23,2 -7d2ux f a j @r,2 @23,7 8 j e k -5lvaw -g -5lvi1 8 @5,2 7 @5,2 e @r,1 -1 @t,4 e @1l,3 e -7d396 @q,3 @x,2 @1l,2 @z,1 8 4 5 l 6 7 m 9 \
-5lw3g -6c @2,1 l 9 -5lwal -e -5khq5 l @b,3 0 @2,1 k @b,3 @2,1 l 7 m b -5khj0 -d @2,1 k b @l,1 @n,4 b @n,2 @b,1 l @b,5 6 7 n 9 -5khxa -2b @2,1 k 9 -5ki4f \
-e @2,1 l n 9 -5lwhq 0 @b,1 l 9 -5lwov @b,3 7 n b @a,1 -e @c,2 b @n,5 @b,2 @n,2 m @b,2 -f @2,1 m l 6 d @2c,3 -1l @2n,5 @2c,2 @2n,5 @b,5 m d @2c,3 -f @2,1 \
m b @a,1 -f @c,2 @2n,4 @n,2 @b,2 @n,3 6 d @2c,3 -2e @2,1 @2c,4 @2,1 @2n,5 @2,1 m @b,2 -f @2,1 m d n b @a,1 @2n,a @n,2 e @2o,2 @5,1 e b e @d,1 -t @r,1 f \
@5,2 7 @2,1 f 5 l g 7 m h @4k,1 -2s @4m,2 h @4x,5 @b,2 @4x,3 @b,5 7 m j @a,1 -e -7bp30 m j @c,2 -7bpa5 l @b,3 0 @b,4 -f @b,1 m g 7 n h @1w,1 -2e @2a,2 h \
@2a,5 @b,2 @4x,3 @b,2 @4x,3 7 n j @5k,2 -7bpha m j @c,2 -7bpof m @b,3 0 @b,7 l g d m h @4k,1 -1n @1r,1 m @2c,2 -f @2,1 m @b,3 0 e @c,2 @5,1 f h e @d,1 -u \
@51,1 f @5,2 7 @2,1 f d @2l,3 -t @2l,7 m j @u,2 @3k,2 f @e,1 7 j @r,2 @3n,2 e @h,1 8 g d @2r,3 -2g @2r,7 n h @5a,2 @33,2 e @5,2 8 @2,1 f h @5a,2 -u @5a,2 \
@5f,5 d @33,3 -t @33,6 n n j @u,2 -1 @u,2 @e,1 8 j @r,2 @1e,2 f @h,1 7 3 4 o 6 p 8 9 q @jk,1 -4w @2,1 f q @dn,1 6 @5,2 a 9 -5na9m @ib,3 @jm,4 m 8 9 r \
@g,1 -f @2,1 e @5,2 7 @5,2 @n,3 -k @2,1 l 9 -5nagr @fl,3 p 8 b @16,2 @k9,3 @5,2 @k9,d m 8 b @16,2 -g @1t,2 r @n,2 @1b,3 @n,8 r @g9,4 6 s 8 9 t @l,1 -22 \
@s,2 @5,2 @23,6 -l @2,1 m @23,3 @2,1 m 8 9 u @1f,4 @5,2 @n,2 @3d,5 @n,4 -f @n,2 s 8 b @16,2 -v @1b,6 f a b @o,2 t @id,2 @2,1 f b t @22,1 -u @24,2 @5,2 8 \
@5,2 8 b @1f,2 @w,3 @1k,3 k -5n9vc f -5na2h 8 @z,3 -t u @1o,2 @2,1 f b u @1p,1 -u @2,1 f u @z,2 @5,2 o g p 8 h @4j,2 -2x @4o,3 @iw,5 @5,5 @kg,3 -t q \
@24,4 h q @10,1 -t @2,1 e @5,2 @24,2 e 8 h r @s,2 -u @s,1 7 @x,5 @b,3 0 @18,4 6 @18,4 r @19,2 @16,2 @5,2 7 @1b,3 @5j,2 @1b,2 f @5,2 7 @5,2 p 8 j @29,3 \
-1a @29,7 q k -7d2uw 0 -7d321 8 @5,2 6 @5,2 a j @2i,2 @1c,3 q @lh,1 7 @2,1 f j @2n,4 f q @lk,1 7 -7d3gb f 8 j @2c,3 -v @1b,7 r @16,2 -1 @1b,4 7 @5,1 9 a \
j @2i,2 -u @2n,3 @ms,2 @1b,3 @2i,2 @62,3 r @19,1 8 @1b,2 g s 8 h t @18,2 -25 @1d,3 @62,1 @1d,3 @b,3 -1 @1o,6 9 a h @7a,2 @1d,3 @5,2 @40,2 g h @7f,7 @40,2 \
g 8 h u @16,2 -w @78,2 @1b,3 @5,2 @b,3 @5b,4 @b,4 a h u @1b,2 @7m,2 @5,2 8 @5b,3 @7m,2 @1b,3 @7r,3 @5,2 s 8 j @2c,3 -1b @40,7 t @5b,7 @40,2 8 a j @2n,6 \
@40,3 g j @2i,2 -v @2i,2 t @3y,1 @5b,2 g 8 j u @16,2 -x @3i,2 @3y,5 u @5b,4 9 @1b,7 @2n,3 @1b,2 u @1b,5 @2i,2 @1b,3 u @1b,4 4 o l 6 p @pa,3 -71 @pl,9 \
-5nanw @oy,2 m @b,5 p @pl,8 -e q @pb,2 @2,1 e @e,3 -e r @f,2 @2,1 e b r @d,1 -t @kr,2 @5,2 7 @5,2 6 p @pm,3 -2u @px,5 q @pn,2 @2,1 e @e,3 -e r @f,2 @2,1 \
f 9 r @d,1 @pd,3 @5,2 7 @k,2 p n b q @h,1 -t @j,2 @5,2 7 @5,2 b @13,2 -u @o,2 @5,2 @o,2 f n b @16,2 -f @i,2 @5,2 8 @qo,3 @1b,9 f l 6 s @3o,3 -22 t @2y,2 \
@5,1 f 9 -5nav1 -t t @3f,5 @h,2 -e u @3,1 @h,4 u @i,1 -u @2,1 f u @3f,2 @5,2 s m b @10,2 -u @op,2 @5,2 7 @5,2 b @13,2 @43,3 @5,2 @43,3 m b u @52,2 @16,2 \
@5,2 @n,2 g b @16,2 @ph,3 @1b,3 @4q,3 s n 9 t @2x,1 -2w @34,2 @5,2 @3r,3 9 t @3r,4 @5,2 @3r,4 9 u @50,2 -5nb26 f @5,2 @n,4 u @n,4 @5,2 @n,3 s n b @16,2 \
-u @1b,4 @4f,2 f b @1b,b b @16,2 @52,3 @5,2 @n,4 @1b,7 8 @5,2 o l g p m h q @37,1 -2y @3w,2 @5,2 @41,3 h @8j,2 @41,2 e @5,2 8 @41,3 h @8m,2 @93,2 f @5,2 \
@n,4 @8m,2 @41,3 @5,2 @n,3 p m j @16,2 @5c,3 q @t8,2 @2,1 f j q @u6,2 @u1,2 q @tb,2 @2,1 f m j @1b,6 -7d3ng 8 @2,1 f j @1b,6 @n,2 -7d3ul f g p n h @8y,2 \
-2y @93,3 @st,1 7 @tp,3 q @z4,3 e @5,2 8 @sy,2 n h @93,9 f h @8y,2 -v @2,1 g r @uc,2 @41,2 p n j @16,2 -u @16,2 q @u2,2 @2,1 f j @16,2 @v0,3 q @u5,1 8 \
@2,1 f n j r @l,1 -g @16,1 g r @l,1 7 @2,1 g j @16,2 -v @n,2 r @n,3 g l g s m h @97,2 -25 @9c,6 g h @97,2 -v @2,1 g @9c,4 g m h @97,2 -g @n,2 @5,2 8 @n,3 \
@97,2 @n,2 @9c,3 @5b,2 g s m j @16,2 -w @j,2 t @4m,1 7 @2,1 g j @1b,6 @4m,1 7 @2,1 g m j @1b,4 g u @5b,5 @1b,4 g u @l,1 @5b,2 g g s n h @97,2 -31 @9c,7 h \
@9c,7 @8p,3 n h @9c,9 g h @97,2 @5b,2 @9c,6 s n j @16,2 -v @j,2 t -7d41q 7 @2,1 g j @16,2 @5z,3 t @zg,2 @4o,2 n j @16,2 @5b,3 u @l,1 8 @n,3 @16,2 -w @n,2 \
u -7d48v 8 @2,1 g 2 3 v 5 w 7 8 x @1gb,2 -76 @1gb,2 @1dp,2 a x -7booq -6 @1dn,2 x @r2,1 @1dn,2 n 8 x @1g8,2 -h @1g8,2 @1gd,6 @n,2 @1ea,3 @n,5 7 8 y @g,1 \
-v @2,1 n a y @g,1 -7 @i,2 y @g,1 @1hi,4 @h,2 @14,2 @h,6 n @h,2 @z,3 w d 8 x @1ft,2 -1q @1j,2 @5,2 @1o,b @16,4 x @1fn,2 -h @1fn,2 @2w,2 8 @5,2 @n,3 -m \
@1c,2 @2b,5 d 8 y @16,2 @2c,2 @n,3 @1x,3 @3j,2 @1x,6 8 y @g,2 -i @1q,2 @k,d 5 z 7 8 10 @i,1 -2j @31,3 @30,2 -7aabf 8 @b,3 5 @b,4 -6 @1hg,2 7 8 11 @a,1 -9 \
-91ha1 o -91hob -7 @8,3 d -92vuh o a -92w8q -7 -91hvf 8 z d @x,3 -15 @x,7 @18,5 o a 10 @4k,3 o 10 @38,6 @16,2 -w @16,1 n @16,2 -6 -92wfv 8 @b,3 6 @1h,5 \
@b,2 v 5 l w 7 m x @go,1 -64 @1ae,2 x @fx,1 @1ae,2 n @b,3 -1 @b,4 @1dl,2 m 7 m y @a,1 -f -7aaik n -7aapp -f @8,3 m @2,1 n y @v,2 @b,1 n w 7 n x @em,1 -2i \
-7aawu m x -7ab3z -f @2,1 n @b,3 -1 @2,1 n x @a3,1 @b,2 m 7 n @k,1 -e @6,1 7 n y @q,2 @2,1 n y @s,4 l w d @23,3 -1q @1j,2 @2e,a @b,6 d @2e,4 @26,5 @n,3 \
@b,2 @n,3 @b,5 w d @26,3 -2j @1ca,2 @26,3 @1ca,3 @b,2 @1fo,2 @2h,3 -g @b,2 d n y @a,1 -f @2,1 o y @c,2 @2c,1 o @b,3 @34,2 @b,4 @2,1 o 5 l z 7 m @4c,1 -2k \
@41,1 8 @49,2 m @5,2 7 -91i2l 8 @2,1 v z @3o,3 -1p @3o,3 @3l,2 @5,1 8 7 -91igv 8 @2,1 v l z d @u,2 -x @lu,2 m 10 @2s,2 @2,1 o @8,1 -g d m -91i2k 9 -91i9p \
8 m -92wn0 n -92wu5 9 z d @13,2 -20 @13,2 n @2t,2 @23,1 9 d @18,2 n -91igu w -91inz 8 3 v o w p 8 x q @bu,1 -4o @bw,2 @5,2 @c1,5 @zj,1 -m @2,1 n x @zd,1 \
@ez,5 r @co,4 @5,2 @n,8 o @n,3 @2,1 n p 8 y q @9h,2 @1b,3 @c5,2 @dz,3 @c7,2 @dc,2 o @c7,2 -g @2,1 o 8 y @16,2 -i @2,1 g @1b,6 y @1b,2 @n,7 w s 8 x @13q,3 \
-1s @13q,7 t @t,1 0 @26,4 @13q,2 @27,2 g @12j,2 x @13n,2 @2a,2 f @17r,2 8 x @13e,3 -h @z,6 9 u @1vl,3 g a x @13e,2 @z,2 f @z,3 @13b,2 @z,2 g @z,2 s 8 y \
@1o,2 -y @p,2 @5,2 @2o,2 g @2o,3 -n @3z,2 y @q,3 o 8 y @1c,2 @3b,3 @5,2 @n,8 p @n,2 -g @n,2 o z p @em,3 -2p @em,c o 8 10 r @g,1 -j @12,2 @h9,3 @k,2 @h9,2 \
@k,3 @4f,2 p p @ev,3 -y @ev,4 @f6,b @b,2 9 z s 8 10 @2y,2 -18 @19,2 @2f,2 a 10 @2b,1 @19,5 @1t,5 @2v,2 @1t,2 h @k,5 -7 @2x,2 10 @2x,2 @1t,2 s 8 11 @g,1 \
-z @1i,1 p @go,4 9 @b,3 6 -94aex @b,3 @1t,3 v o l w p @ea,3 -6h @el,9 r @a,1 0 @s3,2 @4,1 8 x @xb,2 @f,2 f @bl,2 p @er,a o @er,5 o @b,2 -g @b,2 w p @eg,3 \
-2m @gx,5 @er,4 @w8,2 @es,2 @1r1,3 x @w5,2 @f,2 @1r1,2 8 p @ex,9 @em,2 @ex,5 p @b,5 l w s m x @ve,2 -1t @2o,2 @uv,2 x @vb,2 -f @uo,2 @us,2 m x @v8,2 -1 \
@vv,2 @h,3 @v5,2 @h,5 s m y @d,1 -h @2u,1 p @2u,5 @b,3 @3x,2 o y @l,1 @b,2 p w s n x t @20,1 -2p @z2,2 @2u,3 @ub,2 @25,2 g @2u,2 n x @u8,2 0 @u8,2 @uc,2 \
x u @h,2 @u5,2 @fi,2 s @30,3 -h @30,7 @b,3 @43,2 @b,3 -h @2,1 p o l z p @h4,3 -2q @57,2 10 @5i,5 @b,2 @5i,2 p @b,2 @2o,3 p @hd,2 -g @hd,2 @hi,6 p n 10 \
@1c,1 -21 @50,2 10 @1p,3 @b,4 @50,3 @b,2 @1p,3 p n -92x1a -g @hs,1 9 @5,2 o -92x8f 9 l z s @1o,3 -18 @1o,6 @2a,4 @1z,7 p s @1u,2 -h @1z,4 p @1z,3 s @1o,3 \
-23 @1o,7 @b,3 @3o,3 @2a,5 s @1u,2 -h @1u,2 @5,2 p @5,2 1 2 12 @2l2,4 13 9 i -5kibm -eq @2,1 e @5,2 7 @5,2 14 9 -5kix0 -m @2,1 l 9 -5kjba -e @2,1 l 13 9 \
c @g,1 -d @i,2 @5,2 @n,e 7 13 b @16,2 -r @1b,8 b @m,1 -l @o,2 b @m,1 -f @2,1 m 13 b @16,2 -e @1b,4 8 @n,5 @1b,3 @n,2 @1b,3 6 d 13 9 f @i,1 -1k -5lww2 e \
@5,2 @20,8 m @20,2 @1c,4 9 e @l,1 -e @2,1 f e 15 -5kibk 7 -5kiiq 7 15 -5lww0 @5,3 14 9 e @s,1 -t @2,1 e @5,2 8 @5,2 9 e @y,1 -t @2,1 e @5,2 7 @2,1 f d 13 \
b @1o,2 -16 @1o,2 @1t,4 f @2i,3 -n @1t,2 b f @1u,3 f @5,2 @u,3 13 b @1u,3 -t @1u,3 @5,1 8 @5,2 @b,3 0 @b,7 14 b @20,2 -u @2,1 f @5,2 7 @5,2 b @20,2 -u \
@16,2 @25,5 5 g 7 13 h @57,2 -2s @5c,6 f 14 h @40,2 -5j4ck l h -5j4qu -f @2,1 m 13 h @5c,4 f @6n,4 @n,4 @2u,3 h @4n,4 7 13 j i -5j3r6 -s @2,1 f i -7abb6 \
7 @2,1 f 14 j @19,1 -n -7abwk n j @19,1 -g -7acau n 13 j @16,2 -f @1b,3 @n,2 -7bpvm @n,3 @1b,2 @n,4 -f @n,1 m g d 13 h @4p,2 -1n @p,2 @4u,6 @20,3 f @21,2 \
@3m,2 h @4s,2 @3m,3 @5,2 8 @5w,2 13 h @4x,5 8 @6w,5 @b,3 1 @4x,4 @b,2 8 14 h @4x,a h @4x,a d 13 j @23,2 -18 @y,2 f @y,2 f @2y,1 0 @30,6 -7bqh0 n j f \
@3o,2 @s,2 @33,1 8 13 j @1u,3 -f @25,6 8 e @w,6 @1u,2 @58,2 f @z,1 8 j @1r,2 @z,3 e @10,2 -7bqva g 4 5 16 6 7 17 9 -5kjpk -6z @2,1 l 9 -5kk3u -e @2,1 l \
@b,3 0 @2,1 m @b,2 -f @b,2 7 17 b @a,1 -d -5j554 l b @c,2 -5j5je m @b,3 @n,3 @b,3 @2,1 m 6 7 18 9 -5kki4 -2f @2,1 l 9 -5kkwe -f -5j6by m @b,3 0 @2,1 m 9 \
c @c,2 @2,1 e c @f,1 7 @5,1 f 7 18 b -5j5xo -s @2,1 m b @c,1 -g @t,3 b @t,2 @b,3 @o,2 @15,2 e @2,1 8 16 6 d 17 9 f @1x,1 -1k @2,1 e @5,2 7 @2,1 f 9 f \
@23,1 -u @2,1 f @5,2 7 @2,1 e 17 9 e @g,1 -e @i,2 @5,2 @n,4 e @n,4 @5,2 @n,2 f d 17 b @16,2 -t @j,2 @1b,5 b @1b,4 e @5,2 8 @1b,3 b @1b,a b @1b,a 6 d 18 9 \
f @35,1 -2v @2,1 e @5,2 7 @2,1 f 9 f @3w,1 -u @3y,2 @5,2 @43,3 18 9 e @g,1 -e @n,2 @5,2 8 @5,2 9 e @n,4 @5,2 @n,3 d 18 b @16,2 -t @16,2 f @4j,1 @o,3 b \
@1b,6 @5e,2 @2,1 f 18 b @1b,4 f @5,2 @1y,3 b @16,2 -v @1b,4 8 @5,2 5 16 g 7 17 h @7j,1 -2t @2,1 m h @7j,1 @7l,4 h @7l,2 @b,7 7 17 j @a,1 -e -7acp4 n j \
@a,1 -g -7ad3e n @b,3 0 @b,1 m @b,2 -f @b,1 m g 7 18 h @2j,1 -2i @2,1 n h @7f,5 @b,2 @7f,2 @b,5 n 7 18 j @a,1 -e -7adho n j @c,2 -7advy m @b,3 0 @b,6 n \
16 g d 17 h @6j,2 -1n @6o,3 @1v,1 8 @5,2 h f @1w,1 -v @7z,3 @5,1 8 @2,1 f 17 h @6j,2 -f @6o,6 g h @6j,2 @n,3 @5,2 @7b,2 @7z,3 j @16,2 -u @2,1 f @33,1 8 j \
@13,2 -g @13,2 @36,1 8 17 j e @3i,2 @10,2 e @i,2 @2,1 f j e @1s,2 @k,4 g d 18 h @6a,2 -2k @2,1 @6f,4 @5,2 h @6a,2 -v @6a,2 @6f,6 h @6f,6 @72,3 f h @bj,2 \
@6f,4 @bo,2 @n,2 d @43,3 -u @43,6 o 18 j @u,2 @52,2 f @e,1 8 j @r,2 @55,2 f @h,1 8 12 @2rz,4 13 9 q @pf,2 -4x -5lx36 @pk,4 @5,2 @b,3 1 @b,7 14 9 q -5lxhg \
-t @2,1 e q @pv,2 @5,2 9 q @pv,2 -5lxvq e @5,2 @k4,4 9 r @v,2 -s @10,4 8 @5,2 @b,3 0 @b,7 14 9 r @14,1 -u @2,1 f @5,2 7 @5,2 9 r @19,1 -u @2,1 f @5,2 7 \
@5,2 p 13 b @2c,3 -18 @jb,3 @2n,6 @lg,5 @si,3 8 14 b @2i,2 @lg,3 @5,2 @qd,4 @2i,2 @lg,3 @5,2 @ro,5 @2c,3 -t @2n,c @1m,5 @1b,3 @2i,2 -v @2n,3 @tt,3 f b r \
@1b,2 @2n,3 @1b,4 6 s 13 9 t @x,2 -21 @50,6 8 @b,3 @40,a t @40,4 @5,2 @40,4 t @40,4 @5,2 @40,3 13 9 u @2o,4 @2d,6 @b,3 @1b,a u @1b,4 @5,2 @1b,2 g 9 u \
@14,1 -v 19 -5lxvp f -5ly2u 4 @8,2 4 @8,5 s 13 b @2i,3 -1d @17,6 @2t,d b @2t,9 g b @2o,2 @1i,6 t @47,1 @1i,6 13 b @2o,3 -y @2z,4 @16,3 @2z,5 @b,6 14 b \
@2u,2 @5n,2 g @2z,3 1a -5lxhf g -5lxok 4 b u @1a,2 -z @1a,1 3 @5,2 c @35,3 @6,2 4 @b,7 o g p 13 h @8g,3 -32 @yt,7 @b,3 @z4,2 @sd,3 @z4,4 h @8m,2 -v @2,1 \
g @8r,5 h @8r,7 @be,2 f 13 h r @v,2 -u @9r,4 @10,2 8 @b,3 @10f,7 @vi,3 @8m,2 @1b,2 @8r,6 h @8m,2 -v @16,2 @5,2 @1b,2 @2n,3 j @2c,3 -1a @up,7 q 15 -7bpvk \
0 -7bq2q 8 @5,2 8 @5,1 7 14 j @2n,6 @uw,1 7 @2,1 g j @2i,2 @1c,3 q @uw,1 @uy,2 f 13 j @2n,7 @2c,4 r @1b,c @2n,4 g r @w7,2 @2,1 f j @2n,6 @1b,3 g g s 13 h \
@8a,3 -26 @6t,7 @8l,4 @ed,4 @8w,3 14 h t @1b,1 -w @74,2 @5,2 @40,4 @8d,2 -v 19 -5kjb9 f -5kjie @8l,4 @43,2 13 h @87,3 -v @1e,6 @bh,b @1e,3 u @8b,2 -v \
@8b,1 3 @5,2 c @8g,2 @b,3 4 -5kj44 4 @b,5 h @8g,3 -10 @1o,2 @8r,7 @1z,1 4 @b,3 @5,1 c @5,2 s 13 j t @4m,2 -1f @hg,5 @5,2 t @4r,9 8 14 j @3e,3 @4r,2 t \
@4r,3 g j @36,2 -w @36,2 t @4r,4 13 j @30,3 -w @4e,5 1b -5lx35 8 -5lxaa 4 u @19,2 -4 @1e,3 -7d4g0 @1e,5 u @1e,2 1a -5kiwz g @35,2 u @1f,1 4 @1h,3 u @1h,2 \
@2r,2 g @2r,2 u @1i,1 4 @12k,3 o 16 6 p 17 9 q @pv,1 -7b @r2,2 @5,2 @z1,4 q @xq,4 @5,2 @xq,3 17 9 r -5lya0 -e @2,1 f r @n,2 @5,2 9 r @n,2 1c -5lyo9 f \
-5kkay 3 @8,2 4 1c -5kk3t @8,2 4 p 17 b @1c,2 -x @1h,7 b @1h,b b @1c,2 @zu,3 @1h,3 @s6,2 b @19,2 -v @19,4 @1h,4 @2,1 g 6 p 18 9 q @rd,1 -2y @rf,2 @5,2 \
@zx,4 q @ym,3 e @5,2 @xz,3 18 9 r 1d -5kki3 -e -5kkp8 3 @5,2 c @5,2 r @r,1 4 @8,2 f @8,1 4 9 r 1e -5kkwd -z -5kl3i 4 @5,2 b @5,2 @b,3 4 @6,1 3 @5,2 c \
@5,2 p 18 b @1r,2 -w @1w,7 b @1r,2 @tg,3 @1w,6 b @1l,2 -e @1l,4 @1t,3 5 @8,5 b @1i,3 -y @1i,7 r @x,1 5 @8,2 f @21,2 16 6 s 17 9 t @5q,1 -26 1f -5ly9z f \
-5lyh4 3 t @6,2 4 @6,1 4 @5,2 c @b,2 9 t @64,2 -y -5lyve 3 @5,2 c @5,2 @b,3 4 @67,2 @b,5 17 9 u @v,2 -i @10,4 b @5,2 @b,3 @1b,2 3 @1b,4 4 9 u @v,2 -z \
@v,1 @10,6 @b,3 4 @b,7 s 17 b t 1f -5kjpj -y -5kjwo @1c,6 @b,3 4 @b,3 @5,1 c @5,1 3 b t @7a,2 -z @2c,3 @5,1 c @7f,2 @b,3 @2n,4 @b,4 17 b @2n,5 @2c,6 \
@2n,4 @1m,4 @b,3 b @2c,3 -10 @2n,9 @1b,5 @b,2 @5,2 6 s 18 9 t 1d -5lz2j -34 @89,3 @5,1 c -5lz9o 3 t @6e,2 4 @87,2 @b,3 @g,2 9 t @6j,6 -5lzgt c 1g @6,2 \
@2,1 c @e,3 -8 @8q,4 @6x,3 18 9 u @y,2 -i @19,1 @13,4 1g @1f,2 @2,1 c @e,3 -8 @e,5 1h @e,4 9 u 1e 1g @1g,1 -1b @1i,3 -5lzny @1c,2 b @b,3 1 @2,1 b @b,3 \
@2,1 c u 1e 1h @1u,2 @1r,2 1h @l,1 @n,4 1h @n,2 @as,2 1h @y,3 c s 18 b @39,3 -1a @39,3 @bt,4 @3k,7 @b,3 4 b @36,3 -10 @36,7 @b,3 5 @ae,6 4 18 b u @v,2 -j \
@4k,5 1i @6,2 @2,1 @e,4 -7 @di,4 d @bh,3 u 1e 1i @1f,2 @11,2 1i @2r,3 c @b,3 0 @b,7 u @57,6 1j @f,2 @2,2 1j @h,4 o 16 g p 17 h @h1,2 -3f @h6,4 @1ac,4 \
@h1,2 @19p,3 @5,2 @19p,3 17 h @h1,2 @1ac,2 g @5,2 @n,4 @h6,3 @i,2 @5,2 @n,3 p 17 j @16,2 -u @1b,3 -7br9k 8 @2,1 g j @16,2 -w @hm,2 q @19w,2 -7brnu f 17 j \
@1b,6 @n,5 @16,2 -x @n,2 r @l,1 @n,2 g g p 18 h @gd,2 -32 @gi,4 @19y,2 g h @gd,2 -w @gi,3 @19y,2 @5,1 g 18 h @ga,2 -f @n,2 @5,2 @n,4 @g1,2 -w @g1,5 @8,2 \
4 @q,2 p 18 j q @1ap,2 @1e,3 @1ae,2 @2,1 g j @19,2 -w @1ag,2 q @1ah,2 @2,1 g 18 j @1e,4 g r -7bs24 8 @2,1 g j @16,2 -x @16,2 r @n,2 -7bsge g 16 g s 17 h \
t @3e,1 @hh,2 @ej,1 g @dd,2 @8,2 @er,3 f @8,2 h @er,5 3 @eg,4 4 t @nn,4 g @8,2 17 h u @s,2 -j @fj,2 @ed,3 @x,2 @b,3 @fz,7 4 h @ed,3 -10 @fo,6 4 @eo,7 \
@b,4 s 17 j @26,2 -10 @5u,2 t @5s,1 9 @5u,3 @1x,2 @5u,3 t @5u,4 17 j @1o,3 -g @1o,4 d @1z,3 @r,1 4 @t,3 @1i,3 -x @1t,8 @x,1 5 @6t,3 s 18 h @cg,3 -35 \
@b2,7 t @mr,6 4 h @co,g @g5,7 h @co,7 @do,4 @b,3 @dz,5 @1j,3 h @by,3 @1b,2 @do,3 d @15,2 @b,3 @pv,2 @1b,5 4 s 18 j @29,2 -z @7c,2 t @7c,5 t @7c,2 @m,2 g \
@m,2 t @7d,1 4 @2,1 h 18 j @1r,3 -g @22,8 @u,1 4 @2,1 h j @1l,3 @jf,2 @1l,3 @1w,4 @z,4 2 12 @3be,4 13 x -7abb6 -7a @2,1 m 14 x -7abwk -8 @23t,2 x -7acau \
@24g,4 x @24b,2 -f @24y,2 @2,1 8 @k,b 7 13 y @g,1 -t @2,1 n 14 @h,2 @c,1 @b,4 8 @b,7 w d 13 x @22k,2 -12 @21o,2 @1a,3 @26c,3 @1c,2 @25p,3 @1w,7 @22b,2 -f \
@n,2 @5,2 8 @2,1 g 14 x @zu,1 -o @2,1 o x @zl,1 @n,3 d @1o,3 -u @2,1 o 14 y @13,1 -9 @2,1 o y @15,3 o 13 y @x,1 -g @h,d 5 z 7 13 @h,1 -2k -7abwm f 13 10 \
@3n,3 o @8,1 -8 7 13 -91iv6 1 -904w6 g @5,2 f -91jgm g z d @l,3 -x @1a,3 @3f,3 8 @b,3 @37,2 @b,6 d @u,2 -7 @u,2 @5,2 g @5,2 v 5 16 w 7 17 x -7acp4 -65 \
@1w1,2 x @i2,1 @1w1,4 @b,2 @1w1,2 @b,5 o 7 17 @9,1 @1w7,2 8 @5,2 n @5,1 7 w 7 18 x @gf,1 -1y @1rb,2 x @fo,1 -g -78zbi n @b,3 @1vp,2 o @b,2 -h @1rm,2 7 18 \
@9,1 -e @h,1 @5,3 n @gc,2 16 w d @1o,3 -13 @2,1 o @1z,a @b,3 -h @1z,2 d @1z,6 y @f,2 @2,2 y @h,3 p w d @1u,3 -2o @25,5 @1tg,3 @25,a d @20,2 -f @20,2 18 y \
@f,2 @2,2 y @h,3 p 5 16 z 7 -78y4q -2l -7acp6 v 7 -905oq h @2,1 w z 7 -78yxa -1t @2,1 v 7 -906ha i @2,1 w 16 z @2c,3 -x @46,2 @5,2 o @2h,2 d -91k96 a \
@2,1 x z d -7adhq -1v @1q,2 w @1q,2 d @u,1 a -91l1q x 12 @388,4 13 x q @89,1 -4i @9d,2 @5,2 @9d,c @2,1 @a0,3 r @a0,2 @1a8,2 f @1a3,2 @8,2 1 @2cj,3 x \
@1g8,2 @r,2 g @1bl,2 x @1g5,2 @u,2 g @1bi,2 p 13 y @1f,2 -v @1f,2 @1j,2 14 y @m,1 @ct,2 @ac,8 @19,2 -g @k,8 @21,2 y @be,3 p w s 13 x @1dn,3 -1u @1dn,7 t \
@2ep,3 h 14 x",
  "@1dn,2 -p @26,3 9 x @1dk,2 -h @26,3 9 13 x @1d8,3 -h @z,4 9 @5,2 u @z,3 @3v,3 @1d5,2 @35,6 @1cz,2 @35,5 s 13 y @1o,2 -w @p,2 @5,2 9 @u,3 @2o,2 @1s,2 p \
@2o,2 @1p,2 q 13 y @1c,2 -h @i,2 @5,2 @n,2 h @n,3 -q @2,1 q @n,4 p o z p 13 10 @i,1 -2r @cp,1 p @d0,7 @67,3 p 14 10 @el,3 q @e,1 -h p 13 11 @o,1 -8 @d1,1 \
q @d1,1 -9 @8,3 g @8,2 14 -91jgk -9 -91juu 9 z s @10,3 -17 @10,4 @56,3 p 10 @1v,2 @13,1 q @h,3 -i @2,1 q @h,3 -9 @2,1 r @h,2 -i @2z,2 s 13 11 @g,1 -y \
-92xfm @1c,6 @b,3 8 @b,1 r 14 -92y10 -9 -92yfa 9 v o 16 w p 17 x @pv,1 -6r @d0,6 o 17 x @ww,2 0 @q9,2 @x0,2 x r @cn,2 @q0,2 @2,1 9 p @d1,3 -g @2,1 p @d1,5 \
17 y @s,2 @b,7 w p @d1,3 -2r @d1,6 @b,3 r @dd,3 g @we,2 x @vk,2 @f,2 h @bm,2 p @dd,3 -f @2,1 p @dd,2 -i @t,3 @b,2 @s,2 q @b,5 16 w s 17 x @tq,2 -1t @2o,5 \
@tn,2 -g @2o,3 8 17 x @te,2 @35,2 h @h,3 @t5,2 @35,2 h @35,2 s @2u,3 -h @2,1 q y @a,1 -i @2u,1 q @35,4 @2,1 p @b,2 @p,2 q w s 18 x @r5,2 -2u @q9,2 @r9,2 x \
t @2u,2 @ye,2 @4,1 9 18 x @qq,2 0 @h,5 @qh,2 @h,2 h @2,1 8 s @30,3 -g @30,6 q 18 y @s,3 q y @l,1 @b,3 o 16 z p @g7,2 -2r @kn,4 p @5,2 p @gc,5 p @ga,2 -1w \
@i0,3 @4k,2 @4t,3 @gd,1 @gf,2 y 16 z s 17 10 @v,1 -z @2,1 @14a,2 -h @8,2 @3i,2 @8,2 10 @9,1 @3k,2 r s @16,1 @e,2 -91k94 z -91kne 8 z s @16,2 -27 @1b,3 10 \
@2l,2 @2,1 @6b,2 -i s @1e,3 z"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block103
