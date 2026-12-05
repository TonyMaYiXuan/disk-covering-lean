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

/-! Deterministic central-range partition subtree with 4044 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block073
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (5 / 16), (642857142857 / 1000000000000)], ![(5067 / 6400), (3 / 8), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨12351, String.intercalate " " [
  "21 1 b w 2 49tc17q3 6dp3394w 0 1iz 1z4 1 l 1s 2 8dh6b0qn cre66i9s 0 f33 jr4 1 15 3k 2 22llutuh 36ujjmkg 0 tzj 13i8 1 29 74 2 44fizqcr @r,1 2 8bxsv629 \
@l,1 1 2b 74 0 uct 13i8 2 uge49t5 19xtf1ts 2 23r4xpur @o,1 2 129ettlh 1lf9rta8 1 17 3k 1 2d 74 1 2f 74 2 11l6p4xb @c,1 2 1niy52t5 2jvmu3nk 0 1ow9 270g 0 \
1oiz @3,2 c15 fsw 2 8fs8gsr7 @16,1 2 8hblwnfl @3,2 8iuzci3z @1x,2 fgd jr4 0 uq3 13i8 0 1pmt @l,2 1p9j @3,2 v3d @9,2 cef fsw 0 1qdd 270g 1 4n e8 1 4t e8 1 \
4v e8 1 4p e8 1 4r e8 2 883d9jdb @16,2 tx0ex9t @29,2 1qr8d615 @1r,1 2 8mpey4sx @9,2 8l61ia4j @3,2 8o8sdzhb @3,2 uzrtmch @f,2 13lv36xt @29,2 vj5iyvt @6,2 \
4f752p3f @39,1 1 n 1s 1 19 3k 1 2h 74 1 2j 74 0 1nsf @1o,2 53 e8 1 51 e8 1 4z e8 1 1b 3k 1 2l 74 1 2n 74 1 55 e8 1 57 e8 1 59 e8 1 5b e8 2 8e8v0y2t @4i,2 \
4x e8 2 12xmyi9n @1o,2 4ci8jyer @4u,2 253l7373 @4i,2 8s37zm69 @23,2 8tmlfgun @3,2 1rtzrv3t @49,2 1 2 3 4 5 6 7 8 9 a -eiz4j 16s -eizit l @5,2 -5 @5,2 9 a \
-ga6oj -9 -ga72t l @5,2 -6 @5,2 8 9 b -ehlcn -m -ehlqx k b -eizx3 -5 @5,1 l 9 b -g8swn -8 -g8tax k b -ga7h3 -5 @5,1 l 7 8 c @16,2 -23 @1b,7 c @1b,9 m 8 c \
@16,2 -n -ej0bd l @1b,3 @5,2 c @16,2 -9 -ga7vd l @1b,3 @5,2 6 7 d @2c,3 -2a @2c,7 @2n,5 m @b,5 d @2c,3 -m @27,2 @11,2 -6 @5,1 m @b,3 -9 @b,4 @2n,4 d \
@2c,3 -24 @2c,7 @2n,b d @2c,3 -n @10,5 @2c,2 @b,3 @3y,2 @b,6 e 5 6 8 9 f -ehm57 -34 -ehmjh k @5,2 -5 @5,1 l 9 f -g8tp7 -8 -g8u3h l @5,2 -5 @5,2 8 c @i,2 \
-y @i,2 @n,5 c @n,a 6 d @10,3 -14 @d,7 @1b,b d @10,3 -y @c,7 @1b,b 5 6 g 8 -ehmxr -37 -g8uhr t 8 -eg8rl -9 -g7gbl u @b,3 -i c @c,1 u @2,1 g 8 -ehnc1 -p c \
@f,1 t -g8uw1 h 6 g d @d,1 -15 9 -g7fxb u @2,1 g d @f,1 -p @w,3 d @u,2 -i @u,2 @5,2 @m,2 h d @x,2 -p @x,1 g @5,2 @p,2 h 4 5 h 7 8 i a -ekdoz -62 @8l,3 \
@5,1 -6 -eke39 l i a -gbl8z @5y,4 @5,1 -5 -gbln9 l 8 i @8g,2 -m @8l,7 i @8l,a 7 8 j @16,2 -24 @16,2 @5,2 -5 @5,2 j @1b,3 @16,2 @1b,6 j @1b,6 -ekehj @1b,3 \
j @1b,6 -gbm1j -5 k -ga7vc l -ga82h b h 7 d @2f,3 -2n @2f,5 @5,2 @2q,4 l -ga72s m -ga79x b a m @9,1 -h @2,1 e @b,2 8 @b,2 d @2o,3 -y @2o,6 m i b m @7,1 \
-a @2,1 f @1m,2 7 @1m,2 @b,3 -g @2,1 e @b,5 7 d @30,3 -2h @2v,1 m @5,2 -6 l -gbln8 m -gblud b j @1r,3 -k @1r,3 @c,1 @1r,3 @b,3 -i @2,1 f @b,3 @n,2 d j b \
n @23,2 @1g,4 8 @1r,3 @b,2 -h @b,7 j @23,3 -k @n,8 @b,2 @n,8 e 5 h 8 i f -ej0pn -3h @b0,3 @5,1 -4 @5,2 i f -ga89n -9 @9p,3 @5,1 @bn,4 j @i,2 -x -ej13x \
@n,3 -5 @5,2 j @n,3 -ga8nx m f o @o,2 @2,1 e p -ga8nw 7 -ga8v1 b h d @16,3 -1g @16,3 n @j,3 f @8,1 7 i f m @b5,1 -9 @2,1 e p -g8u3g 7 -g8ual b f m @i,1 \
-g @k,2 @b,5 d j @x,3 -1a @d,3 @1g,2 @o,3 @b,2 @o,2 @1r,6 j @10,3 -k @10,7 @1b,7 @y,4 5 h g 8 i @cm,1 -3j @2,1 g i @bp,4 8 i @cp,2 @2,1 g i @bs,1 d @cr,2 \
g 8 j @l,1 -y @n,2 j @n,2 q -g8uhq h -g8uov a 8 j @o,1 -z @q,2 j @q,2 r -g8uw0 h -g8v35 b h g d @1c,2 -1h @1c,2 @1h,3 @u,5 d @1f,2 -z @d9,2 @1k,3 @u,5 g \
d j @m,2 -1a @m,1 b @5,2 6 @5,2 @b,3 2 @b,7 d j @v,2 -10 @v,2 @5,2 6 @5,1 a @b,3 3 @b,6 b 3 4 s 6 7 t @lm,3 -6w @lm,6 m 9 a -i1e8j -9 -i1emt m a u @6,1 \
-7 @2,1 f l -i1ems 7 -i1etx b t @ls,3 -x @m3,9 -i00gn -9 -i00ux m b u @6,1 -6 @2,1 f k -i00uw 7 -i0121 b 7 t @ly,3 -2h @cz,2 l @b8,3 v @9,1 -h @2,1 @da,6 \
c @1r,3 -k @2,1 e @1r,2 8 @1r,2 @b,3 -h @b,7 t c b v @bv,3 f k -g8taw 7 -g8ti1 b @b,3 @b8,2 @dx,4 @b,2 c b u -i1f13 -k @2,1 @29,6 @b,3 -h @b,3 -i1ffc \
@b,3 6 7 w 9 a x @1o,1 -2o @3s,5 -i009h b @b,3 @21,8 9 a y @2o,7 @n,1 c @b,3 -i @n,7 w 9 b x @48,1 -y @4a,2 @4i,1 8 @8,3 -7 @4i,6 c 9 b y @a,1 -k @2,1 e \
@c,2 8 @2l,3 @b,2 -h @b,7 7 w c @29,3 -2k @2k,4 @4l,4 @b,2 @1x,2 @b,6 @29,4 -l @n,8 @2k,3 z @c,2 @2,1 7 @e,2 1 @2n,3 c b x @4b,1 -y @4o,4 @23,4 @b,2 -i \
@b,7 c b y @5b,3 @2q,8 @5b,3 @b,5 c e s 6 t @r7,3 -3i @ri,9 -i0197 -8 -i01nh m @5,2 -6 @5,2 t @r7,3 -z @n,3 v @o,2 @2,1 @es,6 c f u @p,1 -k @2,1 f @r,1 7 \
@8,3 -6 @8,2 p -i01ng 7 -i01ul b 6 w @1f,3 -1f -hyn31 l f x @6,1 -5 @2,1 e @r,1 8 @e,3 -9 @e,1 n f y @6,1 -7 @15,3 8 w c @o,3 -10 @17,7 @b,3 -h @b,7 c \
@x,3 -j @n,8 @b,2 @n,5 8 @b,2 s 6 g t @t7,2 -3l @2,1 h 9 -hynhb d @2,1 h t 9 @td,3 g 9 -hynvl e @2,1 g g t @td,2 -z @ti,3 -i021r e q -i021q g -i028v b t \
@tg,2 -10 @tg,2 c @q,4 6 g w @19,2 -15 @19,2 @5,2 e @2,1 @b,3 @h,1 -p @2,1 h @1e,6 w c @g,1 -10 @19,2 h -hynof b @8,2 3 @1h,3 @8,2 w @1c,2 -10 @t,2 @1h,4 \
h 4 s h 7 t i @ej,3 -6d @ej,7 a v @s4,9 i @ej,3 @9m,9 u -i2ssz -i @2,1 @b,6 t i @eu,7 @sg,5 @eu,8 @b,2 i @eu,7 @ej,2 -i1fmh @f5,4 @a6,4 @b,1 8 @b,1 b 7 t \
j @2c,3 -2j @sp,8 @2n,6 @sp,4 j @2c,3 -l 10 @2d,2 @2,1 8 l -i2t78 0 @2q,4 11 @2r,3 8 @5,2 7 @h,5 -i2ted b t j @2w,8 @sy,4 @2w,3 11 @sz,2 @2,1 8 @e,2 0 \
@to,4 u 10 @2n,1 -l @2,1 9 @5,2 6 @2,1 8 @2u,2 0 @2u,2 b u 11 @cp,3 8 @5,2 @h,2 9 @h,2 -1 @3m,2 h 7 w i @fa,3 -2r 12 @h8,2 @2,1 8 @en,5 a x 13 @f2,2 \
@2k,2 @5,2 6 @2p,3 @h,4 i a y @u,2 @69,2 8 @5,2 6 @z,8 y @z,f w i @g3,7 @5m,2 @g3,4 13 @5y,3 9 @5,2 @39,8 i @g9,4 12 @u,2 @f,5 @gc,4 @w,4 8 @5,2 7 @w,7 7 \
w j a x @6a,2 -2l @25,2 @5,2 @2a,8 a x @6f,7 @h,4 x @6g,1 1 @2,1 f x @l,1 -3 @2,1 e j a y @10,2 -10 @15,5 14 -i2ssy 8 -i2t03 c l y @19,1 -b @2,1 f y @r,4 \
a y @19,2 -x @l,5 11 @6,2 -5 @6,1 b @5,2 -3 @5,2 l y @1l,1 -b @1n,2 @w,4 f w j b x @7d,2 -1d @38,2 @7i,4 @71,3 @7i,4 x @7d,2 @3u,3 @5,2 @3u,8 j b y @8h,4 \
@z,3 @i,7 c b y @z,6 15 -i1f12 6 -i1f87 c @5,2 -3 @5,1 b k y @o,1 -b @2,1 f y @r,1 -4 @2,1 g e s h t i @kv,3 -3z @kv,7 f v @zl,1 -h @zy,7 i @ky,3 @j4,2 e \
@it,5 @b,3 @jr,8 t j @10,3 @11l,4 @1b,b -ga8nw 8 @b,2 j f u -i1ftn -l 10 @3,1 f @2,1 9 @13,2 -1 @1e,4 11 @a,1 -h @2,1 8 @5,2 7 @5,2 p -i1g7w 0 @h,2 h w i \
@lp,3 -1i @l2,7 @m0,a c i @lp,3 -l @n,8 @m0,a w j f x 10 @c,1 -1c @27,2 @5,2 6 @2c,8 x @2c,b @h,1 @2c,3 j f y @u,2 -l @z,4 @i,5 @z,2 c f y @u,2 -i @z,6 \
@1g,5 c s h g t i @12f,2 -3m @12k,4 5 @5,2 i @lz,2 3 @ng,2 @5,2 6 @nl,3 @13s,2 -10 @12h,2 g @12h,2 i r -i02g0 3 -hyo2p b @5,2 6 -i02n5 b g t @13s,3 -1b \
@143,9 @13,1 2 @18,8 @143,a b j @1b,3 @16,2 @5,2 5 @5,1 c h g w @29,3 -1i @11,7 @2k,b w i r -hynvk -10 @2c,4 5 @5,1 c @b,3 2 @6,2 @b,5 g w @2c,3 -1c \
@10,7 @2n,5 c @5,2 5 @5,2 w @2c,3 -11 @27,2 @2c,5 @b,3 2 @b,7 16 2 3 17 @1q0,4 18 -eg95v -8u -eg9k5 k @5,2 -4 @5,2 9 18 -g7gpv -7 -g7h45 k @5,2 -4 @5,1 l \
8 c @i,2 -y @i,1 l @n,5 c @n,a 6 d @10,3 -14 @d,7 @1b,4 -g62jp @b,6 d @10,3 -y @n,7 @1b,5 l @5,2 -5 @5,2 5 6 19 8 -eg9yf -3b -g62xz u 8 -eevs9 -a -g63c9 \
u @b,3 -h -g7hif u 8 -egacp @b,3 6 19 d @l,1 -n @n,2 d @a,1 @c,2 v 19 d @l,1 -i @2,1 v @b,5 17 @1ic,4 @37,2 -3c @3c,3 -ehnqb @3c,2 l i @1w,2 -8 @21,3 \
-g8vab @2c,2 k 8 j @i,2 -x @4m,3 @n,2 -eho4l l j @i,2 @n,6 -g8vol l h d @10,3 -15 @d,4 @31,2 m @1b,7 @3z,5 @10,3 -z @i,2 18 n @o,2 @2,1 f 1a -g8vok 7 \
-g7hb9 a j 18 m @a,1 -i @c,2 @k,1 6 @8,3 @k,2 g 1a -g7h44 6 @k,1 b 5 h 19 8 i @44,1 -3o @2,1 h i @3k,1 @3o,2 h @49,2 -q i -g7hwp u @2,1 @k,3 j @i,1 -y \
@k,2 j @k,5 j @l,2 @2,1 h j @l,1 d @n,2 h 19 d @13,2 -15 @j,2 @18,5 d @16,2 -q @j,2 i @4y,1 e @1b,3 d @16,2 -z @i,2 @5,2 e @n,3 @16,2 -r @i,2 @5,2 @n,3 3 \
17 @16u,4 @3x,2 -47 @81,1 @7e,6 9 18 -hyo9v @8c,2 m @5,2 -5 -hyoo5 l t @81,3 @4d,2 @4p,6 c @i,2 -8 @i,1 @n,5 m 6 w @10,3 -15 @d,4 -6 @5,2 @1b,4 @b,6 n w \
@10,3 -11 @10,7 @1b,b s 6 19 t @8y,1 -3e @2,1 v t @90,5 t @3h,1 -j -hyp2f w @b,5 6 19 w @a,1 -o @c,2 w @n,5 @b,2 @n,3 w -hypgp -a @2,1 w 17 @p6,4 @37,2 \
-3i @7p,3 v @40,2 @2,1 @7d,2 7 i @24,6 u @25,2 @2,1 f @8,1 7 t j 18 v @7r,1 -10 @o,4 @8,3 @8l,4 @81,1 @8l,2 b j @u,3 -j @u,4 18 u -i02ub -5 @2,1 f 1a \
-hyoo4 7 -hyov9 @o9,4 @1l,2 -1h @1l,3 x @1l,6 @1z,7 @43,3 n w j @l,3 -11 @1c,5 x @1c,3 g @1c,5 j 18 y @i,1 -k @2,1 g @k,3 y @i,1 -6 @8,2 @k,4 c s h 19 t \
@94,2 -3s @2,1 i i @4e,1 e @2,1 h t @94,2 @8m,3 @99,3 @4m,1 i 19 t @94,2 -10 @99,3 @n,5 @99,4 i j @l,1 @n,3 h 19 w @16,2 -17 @j,2 @5,2 f @5,2 w i @h,1 -r \
@j,2 @n,2 19 w @13,2 @66,2 @18,3 @k,4 @13,2 @k,3 @18,5 2 3 1b @k5,4 -eew6l -8v @2,1 h 9 -g63ql e @2,1 h 8 c 1c -eew6j -e -eewkt k @5,2 -3 @5,2 c 1c \
-g63qj -6 -g644t k @5,2 -4 @5,1 @jt,4 @s,1 -14 @2,1 g @z,5 d @o,3 -e @j,2 @o,5 @b,3 -7 @b,4 -3 @14,2 5 6 1d 8 -edien -3g -g64j3 v -edisx -c 1d 8 -eewz3 f \
@8,2 8 @9,1 -b -g64xd v 6 1d d @a,1 -n @c,2 @9,1 -b @8,3 e @2,1 w d @9,2 @2,1 w 1b @jb,4 @2p,2 -3d @2u,7 i @2u,7 @1v,3 8 j 1c -egaqz -y @i,1 l @5,2 -4 \
-egb59 l j 1c -g7iaz @2i,4 @5,1 @2t,3 h d @10,3 -15 @10,6 l @b,3 @36,5 @o,3 d @10,3 -z @10,6 m j @i,2 -8 @6,2 @1b,5 5 h @3l,3 -3i @3l,3 -eexdd @31,3 @b,3 \
-h @b,7 h @3o,3 -o @3o,7 @b,3 -i @b,7 3 1b @hn,4 @5z,1 -3r @61,2 @66,5 t @66,e @4b,2 @b,6 6 w @u,2 -15 @z,4 f @5,2 w @o,3 -f @31,3 @o,3 m @75,5 @b,3 -5 \
@5,2 s 6 1d t @2c,1 -3k @2e,2 @6l,3 @8,2 @6l,3 t @2m,4 6 1d @74,2 @6,1 l 1d w @h,3 x @8,1 -c 1b @gn,4 @19,2 -2m @1p,6 @5o,6 @b,6 t @5d,3 -10 @5d,7 @b,3 \
@n,4 -hypuz @2n,3 h w @10,3 -17 @d,7 i @6,2 @o,5 @30,2 n w j @7,2 -12 @7,2 @c,4 @6z,3 @n,2 -hyq99 @b,4 @5,1 m s h @3f,3 -3l @3f,6 x @b,3 -j @39,2 @b,5 h \
@3l,3 -p @c,2 @4b,3 @n,3 @b,2 @n,3 @b,5 1 2 1e 4 5 1f 7 8 1g @2ib,2 -e4 @2ig,7 1g @2fb,2 -a @2fg,a 8 1g @2ie,2 -x @2ij,5 k -ekevs l -ej0ih b 1g b o \
-gbm1j -k @2,1 @2e9,5 a @b,3 -g @b,3 -gbmfs @b,2 b 7 8 1h a -els9f -2g @1o,1 m @5,2 @2lk,2 m 1h a -gcztf -a @1o,5 a o @9,1 -h @2,1 @1o3,6 8 1h @1u,2 -y \
@1u,2 m -ekf2x b b 1i @9,1 -g @2,1 e @b,2 7 @b,2 1h @25,7 @1u,1 7 -gbmmx b @25,9 @b,2 1f 7 d 1g a n @3k,1 -2q @1pq,7 @b,3 @1q1,5 9 @b,2 1g @2j2,3 -m \
@2j2,7 @2lf,7 @b,4 d 1g b n @1o,1 -y @2,1 @1so,7 @b,2 @46,8 1g b m @a,1 -l @4t,6 b @b,3 -h @y,4 @4t,4 d 1h @2c,3 -2i @2n,9 @4l,9 1h @2c,3 -l @n,6 c a m \
@l,1 -i 1j @c,2 @5,1 8 @e,2 1 @2q,3 1h @2q,5 @4g,6 @2q,9 @b,2 1h @2q,4 1k @d,2 @2,1 9 @f,2 -1 @2t,4 1j @2u,3 9 @5,2 6 @2,1 8 @h,2 0 @w,2 e 5 1f 8 1g \
@2lk,2 -3i p -ej13w m -ej1b1 a f 1i @9,1 -f @2,1 e @b,2 7 @b,1 b 1g @2lt,3 @2jq,4 @2k2,4 @b,3 @2kd,8 8 1h @10,3 -19 @2,1 f @10,5 f 1i -ekfa3 -g @2,1 \
@1b,3 8 @b,2 1h @10,3 -l @1b,9 -gbmu3 -g @2,1 @b,6 1f d 1g @2m2,3 -1i @p,8 @2md,7 8 @b,2 1g @2m2,3 @1c,5 @c,3 @b,3 -h 1l @c,2 @2,1 8 @e,2 -1 @e,2 d 1h \
@2nr,9 @1e,4 @23,2 1j @r,9 1h f m 1k @45,3 8 @5,2 6 @2,1 9 @i,5 f m @u,2 @1n3,2 9 @5,2 @h,4 m @i,2 @2,1 f @k,1 -4 5 1f g 8 1g q -ej1i6 -3k -ehn4v b @5,2 \
6 -ej1pb a 1g q -ga926 @2lz,4 @5,1 6 -ga99b @fe,3 r -ehnc0 -10 -ehnj5 b @5,2 6 @5,2 1g @1i2,2 2 @2m5,2 @5,2 7 @5,2 g 8 1h @16,2 -19 @16,1 @1b,5 b 1h \
@1b,3 @16,2 @1b,6 1h r -ej1wg @1b,4 @5,1 6 -ej23l b 1h r -ga9gg @1b,4 @5,1 7 -ga9nl a 1f g d @2c,3 -1h @2c,7 1g @2om,6 @b,1 @1m2,3 d @2c,3 -z @2c,4 \
@1kj,3 @b,3 @2om,8 g d @2c,3 -1b @2c,6 c @b,3 1 @6,2 @1b,3 @5,2 d @2c,3 -11 @10,3 @2c,3 @2n,3 @3y,3 @b,3 @1b,3 4 5 1m 7 8 1n @iv,2 -6l l -elsno m -ekead \
b @8,2 -h @8,3 -elsut c 1n @iy,3 -m @ed,3 -gd07o @eo,4 @j9,6 @b,1 9 -gd0et b 8 1n @j1,3 -y @j1,4 8 @jc,a @b,3 1n @j1,3 -m @gd,3 @el,5 @b,2 @du,2 @el,6 7 \
8 1o @29,2 -2h @29,4 @2h,6 n @8,2 1o @2h,9 @26,2 @2h,c 1o b 1i -elt1z -y @2,1 @2h,8 @9,1 -g @b,3 -eltg8 @b,3 1o b o -gd0lz -l @2,1 @h2,7 @b,2 -h @2,1 \
@2s,6 1m 7 d 1n @iv,3 -2s @1q,5 @j6,5 -i @21,7 1n @iv,3 -m 1p @d,2 @2,1 9 @iv,2 0 @lw,4 @2r,2 1q @e,3 8 @t,2 1 @ow,3 @2,1 f d 1n @j1,3 -1d 1p @ip,7 @22,1 \
c @e,3 @x,2 @e,3 @im,6 1n b m @r,2 @m9,2 8 @5,2 @j4,2 9 k m @j,2 @2,1 e m @m,1 -3 @2,1 f b m @10,2 -w @n,2 @5,2 @jr,4 @n,4 f @n,5 7 d 1o @3f,3 -2z @3f,7 \
@3q,a c 1o a m 1r @b,1 -n @3a,2 @5,2 6 @3t,3 @i,1 0 m @j,2 @2,1 e a m 1s @d,1 -w @k,2 @5,2 @k,2 8 l m @40,2 @2,1 e @n,2 -2 @n,2 d 1o b n 1r @43,2 @34,2 \
@5,2 @md,6 n @3s,2 @36,3 n 1s @6k,1 -w @2,1 9 @5,2 6 @2,1 8 k n @36,4 @n,2 -4 @n,2 1o b m @13,2 -11 @18,3 15 -gbm1i 6 -gbm8n b @5,2 -3 @5,1 c @40,3 -c \
@40,7 b m @1c,2 -x @1h,3 @t,6 -gd0ly @t,e e 5 1m 8 1n @n7,3 -3y @n7,6 @ot,3 @9,1 -f @b,3 -ekfoc 7 -ekfvh b 1n @n7,3 -k @2,1 @mi,6 @ni,4 1q @c,2 @2,1 9 p \
-gbn8c @kx,3 8 1o @13,3 -1a @2,1 f @13,5 @ow,5 @b,3 8 @b,2 1o f o 1r @z,1 -m @11,2 @5,2 6 @16,5 -gbnfh b f o 1s @a,1 -h @c,2 @5,2 @h,4 o @i,2 @2,1 f o \
@l,1 -4 @2,1 f 1m d 1n f n 1p @j,1 -1y @2,1 8 @5,2 7 @5,2 @na,6 n @2p,2 @qa,2 8 @5,2 @17,4 n @17,2 @na,2 n @nb,2 @2,1 f 1n f m @10,2 -10 @j,2 1p @ny,2 \
@o,3 @ny,5 m @o,4 f m @16,2 -w @i,2 1q 1t -gbmu2 6 -ga8gr c @5,2 -3 -gbn17 b @t,3 -c @t,7 d 1o f n @3p,2 -1p @26,2 @3u,6 @26,3 @3d,2 n @3b,1 -3 @1i,3 n \
@3v,2 @1i,2 8 @5,2 7 @1f,2 8 @1f,1 c @q,3 -c @2,1 e @q,3 @43,2 1o f m 1r @k,2 -11 @k,2 @24,5 @b,3 -5 @b,7 p m @10,3 @2f,3 @1q,4 m 1s @j,2 -x @o,6 c @b,3 \
-6 @z,e @1z,4 5 1m g 8 1n @qs,2 -41 @qx,7 1n @qx,b 1n @qx,3 @qs,2 @qx,5 1n @qx,3 @og,2 @oa,3 @5,2 g 8 1o q -ekg2m -1a @1b,3 @5,1 7 -ekg9r b 1o q o @pm,2 \
@2,1 f o @1a,1 -4 @2,1 f q o -gbnmm -9 @2,1 @b,6 8 1o @1i,2 -1f @1n,4 7 @5,2 1o r o @1j,1 1 @2,1 f o @1m,1 -4 @2,1 f @b,3 -8 @b,7 1m g d @30,3 -1y @30,3 \
n @31,2 @1u,2 n @1j,4 1n q m @a,1 -d @c,2 m @26,5 @b,2 -9 @b,7 d @3i,3 -1f @3i,3 n @3j,2 @1p,2 n @1p,4 1n r m @a,1 -d @c,2 m @c,3 g @b,3 -a @2,1 g @b,4 f \
g d 1o @26,3 -1q @26,7 q n @40,2 @b,4 -3 @b,2 1o @26,3 -e @26,6 g @b,3 -a @2,1 g @2h,6 1o @2c,3 -1g @1p,2 @2c,5 @b,3 -9 @2n,7 1o @2n,m 1e 4 s 1f 7 t 1g \
@31t,3 -7m 1u @18i,2 @2,1 @18i,3 @pn,2 c @e,3 -i 1l @e,6 @18w,3 1g a u 1u -i2ssz -m @2ut,2 @5,2 @31w,7 c a u 1l @a,1 -j @2,1 9 @5,2 @2vy,4 u @2vy,3 e u \
@l,1 -3 @2,1 f t 1g b v 1u -ga7h3 @mn,2 8 @5,2 6 @2,1 9 @1bz,2 @19h,2 c b v 1l @f,1 -i @lw,2 @5,2 @n4,4 @32s,4 1g b u 1u @2ub,4 @5,2 @2ub,4 u @2uc,2 \
@2to,2 u @2to,3 f b u 1l -i2tlj -x @2,1 9 1l 15 -i2tli @2uh,4 @5,1 -4 @5,2 @t,3 -c @t,4 -3 @t,2 7 t 1h a v 1k @3z,1 -30 @41,2 @5,2 6 @2,1 @u7,4 v @tt,4 a \
v @1dh,2 -x @qt,2 @5,2 @qe,4 v @l,2 @2,1 f @n,2 -3 @2,1 e 1h a u 1k @2zp,4 1k @2yr,2 6 @2z2,2 @5,2 -4 @5,2 @4l,3 @2yw,2 @4l,6 a u 1j @j,2 -x @o,7 @b,3 -6 \
@b,4 @2zv,4 @z,4 f @5k,6 1h b v @1ew,2 @5k,3 @5,2 @vg,4 v @vg,4 v @57,1 -3 @2,1 f b v @1f2,2 -x @1f7,3 @rm,b @t,2 @qt,3 v @qt,3 e 1h b u 1k @55,2 -10 \
-i2tsn @5a,4 @5,2 @b,3 -5 @6,1 b @5,2 -3 @b,2 @5l,a e b u 1j @j,2 -w @o,7 @b,3 -6 @1a,4 @b,2 b k u -i2tzs -b @2,1 @7d,6 1f 7 w 1g a x @a4,2 -38 @a9,5 \
@34h,4 b @35t,3 @4b,3 x @5a,5 x 1l @j,2 -y @5a,7 @b,3 @355,2 @69,7 @z,4 e @z,5 1g a y 1u @k,2 -11 @p,7 @b,3 @10,9 @365,4 e y @1z,5 y @1z,8 @6y,3 @1z,c \
@374,6 @z,4 w 1g b x @bp,2 -1e @35g,2 9 @35g,2 1u @6,2 -5 @35r,4 @ba,4 x @5p,4 x @ba,4 b x 1l @j,2 -x @by,7 @b,3 @z,2 @60,4 @z,d 1g b y @1o,3 -11 @1o,7 \
@1z,c @37q,2 @10,3 @37q,2 @1z,4 y @1z,5 @1o,6 @b,3 -6 @2a,4 @1z,4 @z,a 7 w 1h a x @cv,3 -32 @3br,6 c @b,3 @c7,5 @6x,8 @7w,5 e a x @d6,e @3d1,7 @7w,c 1h a \
y @1o,3 @7w,8 @1z,8 @10,4 @6x,2 -c @6x,7 a y @1o,3 @9v,8 @1z,5 @7w,i 1h b x @dd,3 -1e @4q,5 @ce,2 @do,4 @b,7 @70,3 @3dq,3 @70,2 @3dq,3 b x @dd,3 -y @en,7 \
@b,3 @en,2 @b,6 k x @do,4 @z,4 f 1h b y @1o,3 @7z,4 @fn,8 @b,7 @3fp,8 @7z,5 @1z,n y @1z,4 @z,5 e s 1f t 1g f v 1u -ga89n -40 @1sh,2 @5,2 7 @1sz,7 f v \
@1u2,2 @1us,2 8 @5,2 @1sy,8 1g f u 1u -i1ftn -k @3c0,2 @5,2 @3fb,5 -1 -i1gf1 c f u 1l @3ch,3 9 @5,2 @3dx,4 u @i,2 @2,1 f u @l,1 -4 @2,1 g t 1h f v @1uh,2 \
-1r @1j,2 @1um,6 v @167,4 v @167,5 v @1un,2 -w 1t -ga89m 8 @164,2 1j @6,2 -5 @6,1 b @5,2 -3 @b,2 @w,3 @16a,3 @w,5 1h f u 1k 1t -i1ftm -10 -i1g0r c @5,2 \
-4 @5,2 @b,3 -5 @b,7 @2l,3 -c @2l,7 f u 1j @j,2 -x @j,1 b @5,2 -3 @o,2 @b,3 @z,g -3 @2,1 f 1f w 1g f x @4m,2 -1y @4r,9 @3hq,3 f x @4r,8 @1a,2 9 @1q,2 p x \
@1a,3 g x @29,3 f 1g f y @13,2 -10 @18,8 y @19,2 @1y,2 @1b,1 -3 f y @1b,3 @16,2 8 @2g,2 1l @2r,b @t,2 @2r,3 y @2r,4 w 1h f x @4g,3 -1s @q,4 @3s,2 b @4r,8 \
@b,3 @2i,b f x @4r,5 @o,6 @4r,8 @52,3 @z,3 -d @z,6 g 1h f y @1o,3 -12 @p,7 @6q,c @30,a f y @1o,3 -y @z,7 @6q,c @z,4 g @z,2 @1z,3 s 1f g t @20v,3 -43 \
@216,5 @5,2 1g @3lp,6 u @3je,2 @2,1 f @8,1 -4 t @20y,3 @3ls,8 1g @3j5,7 @3n3,5 1h q v @21a,2 @16q,2 v @17d,5 @b,2 @17d,3 @b,5 1h q u -i1gm6 -d @2,1 f u \
@1m,2 @2,1 g @b,3 -a @b,3 -i1gtb -3 @2,1 @ye,3 @1u,2 -1g @1z,3 v @19u,3 g v @9,1 -4 @2,1 f 1h @20,2 -d @3nx,3 u @26,2 @2,1 g u @9,1 -4 @2,1 f 1f g w \
@3f,3 -1z @3mh,3 x @3mi,2 @4e0,3 -4 @3t,5 c q y @e,6 w @3i,3 @3my,5 @3i,3 @3t,c w 1h q x @2t,1 -1c @2v,2 x @36,5 @b,2 @36,3 x @34,1 -4 @2,1 g 1h q y \
@3t,2 @5e,2 y @n,5 @b,2 @n,3 y @3t,2 @b,1 @ak,3 @1j,2 -1g @3c,3 x @3c,4 x @3c,3 g @h,3 -e @25,3 y @h,3 f @g,2 4 s 1m 7 t 1n a v @20b,2 -6w @15k,2 @5,2 6 \
14 -gczte 8 -gblg3 c @15s,3 -b @2,1 e @15s,4 f a v @20n,2 @16f,2 8 1q @o,2 7 -gd00j b @5,2 -3 @5,1 @t,3 -gd07o -c @2,1 @16l,5 f 1n a u 1p 14 -i47de -12 \
@qc,3 @5,1 @yj,3 @b,3 @qn,4 @5,1 @16r,b -2 @tl,3 u 1q @j,2 -x -i47kj @o,4 @5,2 @b,3 -6 @b,4 -3 @5,2 l u -i47ro @sl,3 @16r,6 1n b v @222,2 -1d @15w,2 8 \
@15w,2 1p @6,2 -5 @167,f @1yn,3 b v 1q @j,2 -w @o,7 @b,3 -6 @6,2 @b,4 b @z,3 -b @z,7 1n b u 1p @rj,3 @15w,7 @b,3 @qk,9 @167,4 e u -i2u6x -3 @2,1 f b u 1q \
@j,2 -x @o,7 @b,3 @z,b -c @176,3",
  "@z,4 7 t 1o a v @23z,2 -31 @244,3 @6m,2 6 @6m,2 @5,2 -4 @6r,5 -b @6r,3 -gd0et -3 @24d,3 v @248,2 @1dz,3 1s @t,f e @t,2 @24j,3 1o a u 1r @65,2 -11 @65,1 \
b @6a,5 @b,3 @6l,5 @6w,3 @6l,3 -b @2,1 f u -i47yt @1eb,5 1s @j,2 -y @79,6 b @b,3 -5 @z,g @2,1 f t 1o b v @255,3 -1e @6d,6 c @b,3 @6o,j b v @25b,3 -x @o,3 \
@25b,4 @b,3 @z,4 @b,3 @z,c 1o b u 1r @7n,7 @6d,3 @b,3 @6o,j b u 1s @7n,a @b,3 @8m,d @z,3 -4 @2,1 g 1m 7 w 1n a x @da,3 -3c @dl,6 c @b,2 @157,5 @dl,5 \
@1f2,c @da,3 @61,5 @dl,6 @ek,6 @61,3 @z,a 1n a y @1o,3 @fk,5 @1o,3 @1z,8 @176,6 @1f2,5 @fk,2 f a y @1o,3 -z @o,5 @fk,6 @1z,8 @176,b 1n b x @dd,3 -1d @4r,7 \
@do,c @167,2 @61,2 g x @52,3 f b x @do,n @z,4 f @z,2 @70,3 1n b y @fn,8 @1z,f @167,6 @80,5 y @1o,3 @176,8 @1z,c @z,a 7 w 1o a x @dp,3 -34 @70,7 @e0,8 \
@kl,4 x @d1,3 @1e6,3 @lk,4 x @e0,a c @b,3 @ez,7 d @z,3 -c @e0,2 x @e0,4 1o a y @1o,3 -12 @1z,a @f0,9 y @f0,4 @1f5,7 @1z,8 @o,3 @1z,5 d @z,c @1z,2 1s @10,2 \
@5,1 9 w 1o b x @ds,3 -1m @e3,a @1rx,2 d @82,f g b x @ds,3 @63,8 @e3,c @1f8,6 @63,4 1o b y @1o,3 -13 @1o,7 @g2,c @82,c @1z,l d @z,3 @a1,3 @z,4 g e s 1m t \
1n f v 1p @1c3,2 -42 @1c8,3 @2f4,2 @1c8,2 @b,3 @1cj,i g f v @2jh,3 -x @z,5 @2g8,2 @b,3 @z,2 @2ge,3 -4 @z,a @2hd,3 1n f u 1p @15d,2 -11 @15i,7 @b,3 @1cj,j \
f u 1q 1t -i2ue2 @18r,4 @5,1 @o,3 @b,3 @z,4 @5,1 @19q,4 @z,4 g @1eh,4 @o3,3 f v @2k2,3 -1r @2kd,j v @2je,4 @30,5 f v @2kd,l c @z,7 @2qf,4 1o f u 1r @2k,2 \
-11 -i2ul7 @2p,4 @5,1 @1z,3 @30,2 @b,6 c p u -i2usc @1hh,a 1s @j,2 -y @o,7 @b,3 -6 @z,b @2,1 f u -i2uzh @4y,3 1m w 1n f x @5p,3 -20 @1ds,7 @60,8 @1ds,6 \
@21,3 @1ds,5 f x 1q @1cs,6 @5p,3 @60,3 @b,1 -6 @b,7 @z,8 @21,3 1n f y @7z,5 @1ki,6 @7z,a d @1ds,3 @1fr,3 @1ds,5 f y @1z,8 @7z,5 @2y,a @1iq,b 1o f x @5p,3 \
-1t @2p,5 @4q,2 @60,4 @1c,5 @51,3 @1iq,9 g f x @60,8 @o,3 @b,3 @6z,9 x @60,4 @3z,5 1o f y @1o,3 @1iq,4 @1z,7 @4z,2 d @3b,5 @1hr,b f y @1o,3 -z @u,1 @o,4 \
@1z,e y @1z,4 @3z,4 g s 1m g t 1n @1h1,3 -45 @1h1,6 g @b,3 @2o2,2 @b,3 @2op,3 1n @1h1,3 -e @2,1 g @1h1,2 @1dv,2 f @b,3 -9 @1hc,4 @b,2 @1b,3 @1h7,3 @2op,2 \
f v @2op,5 @b,2 @2op,3 @b,2 -3 @2rc,4 u -i1h0g -e @2,1 @1hd,5 g @b,3 -a @b,3 -i1h7l -4 @2,1 f g t 1o @2c,3 -1s @2qe,2 @1jz,d @2rc,5 @2n,m 1o @2n,a g @b,3 \
@2qp,3 @2y,5 1o @2c,3 -d @2,1 f @2c,4 @2n,b g 1m g w 1n @1ij,3 -21 @21,2 @1ij,4 f @b,3 @21,3 @b,4 g 1n @1ij,3 @2o,3 @1ij,2 @c,3 @1iu,9 @b,2 w 1n r x @1o,1 \
-1h @21,2 @1ip,5 @b,3 @21,3 x @21,4 1n r y @5b,2 @1jc,2 y @n,5 @b,2 @n,3 y @n,2 @b,2 g w 1o @2c,3 -1u @2n,6 @1lh,9 @1on,3 1o @2n,g @b,6 w 1o @2n,5 @2c,6 \
@2n,5 f @b,2 -3 @7b,2 1o @2n,4 @2c,5 @n,3 @2n,8 @b,2 16 2 1e 17 @433,4 18 1i -ehnqb -9i @2,1 f -eho4l 6 @8,3 -4 @8,2 1a -eho4k 6 -ehobp b @k,2 o -g8vab -j \
@55k,4 6 -g8vvp b @b,3 -f @b,7 8 1h @10,3 -19 @10,7 @b,3 -f @b,4 7 @b,1 a @n,2 @1b,7 7 @10,1 a @1b,8 @b,2 @433,4 @57k,3 -1i @p,8 @b,2 @p,8 @n,2 @57n,2 -k \
@57n,3 @2c,2 @4zm,2 @b,3 @n,8 d 1h @10,3 -1b @o,5 @3b,3 @1b,a @n,2 @1b,4 @c,6 18 m 1j @a,1 -g @2,1 9 @5,2 6 @5,2 @h,2 -2 @h,1 c 5 1f 19 8 1g -ehoiv -3q 1v \
-ehoiu h -ehopz b 1g -g7hif 3 1v -g8w2u h -g7hpj a 8 1g -egacp -11 @591,2 1g @57q,2 1w -g7hwo h -g7i3t b 19 8 1h @u,2 -19 @u,1 a @5,2 7 @z,2 @b,2 @x,1 2 \
-g8w9z b @5,2 7 @5,1 a 8 1h 1w -ehox4 -11 -egajt a @5,2 7 -ehp49 b @b,2 @16,1 3 @16,1 a 1w -g8wh4 7 @1b,2 1f 19 d 1g 1v -g7hie -1i @1y,1 @11,4 @23,2 @b,3 \
3 @b,3 @5,1 @b,3 d @29,2 -11 @29,5 @8,2 3 @2h,6 d @26,3 -1a @26,4 6 @5,2 @b,3 @15,4 @2h,3 @5k,3 @v,2 -12 @26,7 @2h,5 b @5,2 @b,3 17 @3oi,4 18 1i -ej2ar \
-47 @2,1 @8x,8 @9,1 -f @b,3 -ej2p0 @b,3 @n,2 o -ga9ur -j 1p @6b,2 @5,1 8 @5w,4 @ab,3 1q @a,1 -f @2,1 9 @5,2 6 @5,2 @h,5 8 1o @19,3 -1a 1r @1a,2 @2,1 9 \
@1c,2 -2 -ej2w5 @1n,3 1s @1o,3 8 @5,2 7 @h,7 @w,2 o 1r @18,1 -l @1a,2 @5,2 7 @1w,3 o -gaa90 -2 @2,1 g o @1j,1 -5 @2,1 g 18 o 1s @g,1 -v @n,2 @5,2 @22,4 \
@n,6 -gaag5 -5 @2,1 g @3p3,3 18 n @34,2 -1z @90,2 @5,2 @95,7 @a9,3 @34,2 -g @39,4 @1u,4 @h,1 -1 @h,2 @z,2 m @u,2 @ag,2 8 @5,2 7 @z,8 m @z,6 @1g,2 @26,3 m \
@10,2 @2,1 f @k,1 -4 d 1o 18 n @3a,2 -1b @3f,4 @m,4 n @2s,2 @m,1 g n @3f,5 n @3a,2 -w @3f,4 @28,2 @n,5 @3f,2 n @3f,2 @n,2 1o 18 m @16,2 -10 @2r,2 @4q,3 1x \
-ga9uq 9 -gaa1v b @20,3 -d @1e,2 m @21,2 @2,1 f 18 m 1s @j,2 -w @j,1 c @5,2 -3 @5,2 @b,3 -5 @u,2 @5,2 -2 @z,4 @1o,1 -d @1q,2 @z,5 5 1m 19 8 1n @cp,2 -47 \
@cp,2 @cu,5 @b,2 @cu,8 b 8 1n @cp,2 -12 @cp,2 @cu,4 a @b,2 @aj,1 3 -g8wo9 b @ao,3 @5,1 a 19 8 1o @e5,4 b 1v 1i @6,1 6 @2,1 g @8,1 -5 @e,2 @br,2 @e3,2 1v o \
@1f,2 @2,1 g o @9,1 -5 @2,1 g 8 1o @1f,2 -1i @1k,6 b @b,2 @1f,1 2 @1k,6 b 1m 19 d @2l,3 -1j @2l,7 @2w,b d @2l,3 -12 @11,7 @2w,4 @d9,3 @b,4 19 d @2i,3 -1b \
@10,3 n @el,2 @2i,2 n @9,1 -4 @2,1 f @h,3 -d @h,3 m @2z,4 m @2z,4 d @2o,3 -1i @1n,7 @b,3 @4j,7 b 1e 17 @2v0,4 @5lh,3 -4r @lv,8 @b,2 @kj,2 @b,3 @mi,5 \
@5lk,2 -k @5k8,3 -i038k 6 @5jo,2 @b,3 -h @b,4 7 -i03fp b t 1h @10,3 @mi,2 @lv,7 v @lv,c @c9,3 @t,2 u 1k @1i,3 8 @2,1 7 @19,4 @1k,3 1j @1l,3 9 @5,2 7 @j,2 \
@h,2 -1 @1q,2 @2sc,3 @5mn,3 -1j @5mn,7 @b,3 @2f,6 @2q,2 @n,2 @5mq,2 @1k,2 @5om,3 8 @n,3 @b,2 @n,8 w 1h @10,3 -1d @3f,7 18 x @26,9 9 @26,5 @t,2 @1h,6 @c,1 \
8 @2z,3 y @o,2 -i @o,2 @3d,4 @e,2 b s 1f 19 t @n4,3 -3t @n4,6 b @b,2 -hyp2e 3 -hyp9j b @5,2 6 @5,1 c t @n7,2 -13 @lw,2 i @nf,3 -hypgp 3 @5p0,4 @n1,3 -11 \
@x,1 c @nc,7 @12,5 -i03mu 7 @5,2 t @nc,5 @n1,3 6 @5,1 c @b,2 -hypgo 3 -hypnt b @5,2 7 @5,2 1f 19 w 1g -hyp2f -1j @13,2 h @20,2 @8,2 3 @8,5 w @20,2 -13 \
@20,2 @5,2 f @25,3 w @1u,3 -12 @1u,7 @25,5 c @b,2 @37,3 w @1u,3 -13 @1u,7 1h @13,1 4 @8,2 i @8,2 17 @1q9,4 18 v @kh,2 -4f @ll,4 @km,9 v @kh,2 @km,5 7 1x \
-g8vaa 8 -g8vhf c 1a v @ip,4 @k2,2 1n 18 u 1p @9i,4 @5,2 @6y,8 18 u 1q @7f,2 1x -i02ua 9 -i031f c @8,2 @5vx,2 9 1a u @l,1 -2 @2,1 g @n,1 -4 t 1o 18 v \
@ke,2 -1c @jf,2 8 @jq,2 1r @jq,3 @1v,2 @k1,3 @20,7 f v @jq,3 g 18 v @ke,3 -x @kp,c @b,6 1a v @kp,3 @z,6 1o 18 u 1r 1x -i1heq -11 @2j,2 @5,2 -3 @5,2 @b,2 \
@2u,1 -5 @6,1 b @b,2 -2 @5,2 @2u,3 -d @2u,2 u @2v,2 @2,1 g 18 u 1s @j,2 -x -i1hlv @z,4 @5,2 @b,3 @z,6 @b,1 @z,c @1oi,3 18 x @4y,2 -21 @4e,2 @53,7 -2 @bp,3 \
x @53,3 @c,2 @5,2 @h,8 @z,2 y @u,2 -l @z,9 @62,4 y @z,f w 1o 18 x 1r @ec,2 @2n,2 @6l,2 b @8,2 -4 @3z,2 8 @45,2 1a x @2v,4 @2u,2 18 x @3g,3 -h @3g,7 @3r,5 \
@42,3 @4q,2 @w,4 -e @2,1 h x @x,1 -5 @2,1 h 1o 18 y @1i,2 -12 @24,2 @5,2 @2q,7 @fe,3 1s -i1her -i @27,4 c @8,2 -5 @2,1 9 1a y @l,2 @24,4 s 1m 19 t @od,3 \
-3v @oo,9 @cb,1 3 -i03tz @cr,4 @5,2 t @od,3 -13 @eg,2 @5,2 6 @mq,1 c @b,2 @el,5 -i0414 @cr,3 19 t @o7,3 -1c @1b,3 v @o7,4 v @o7,4 @h,2 @1c,1 -d @1h,3 u \
@1i,2 @2,1 g @8,1 -5 t @oa,3 @q8,8 @b,2 @1f,1 3 -i0489 @1k,4 @5,1 c 1m 19 w @2l,3 -1l @2l,6 c @b,3 2 @6,2 @fc,3 @5,2 w @2l,3 @fc,2 c @11,2 6 @5,2 @2w,5 c \
@5,2 @b,3 19 w @2f,3 -1e @10,7 @b,3 @47,2 @1b,7 @2c,3 -13 @2c,7 @2n,4 @47,5 @b,2 2 1e 1b @1gb,4 @63b,2 -9f -egb59 k @5,2 -3 @63g,2 @b,2 @63g,2 -g7ip9 \
@62g,4 @5,2 8 1h @643,3 @i,2 1c 1i @644,2 @2,1 g @8,1 6 @e,2 @l,1 -8 @q,3 o @6,1 -3 @2,1 f @8,1 6 @1f8,3 @g,2 -17 @16,4 -3 @5,2 @1h,4 @63x,5 @b,1 m d 1h \
1c n @8,1 -10 @2,1 g @y,2 @8,3 -4 @8,4 @1k,5 m 1c m @e,6 5 1f 1d 8 1g -eewz3 -3k -egbjj i 1g @60n,3 h @64d,2 -s @689,2 1d 8 1h @f,1 -g @h,2 1h -g7j3j d \
@2,1 i 8 1h @i,1 -t -egbxt j 1h @l,1 @64f,2 j 1f 1d d @10,2 -18 @2,1 @15,3 @69e,2 i @g,2 -t @656,4 @10,2 -i @10,2 1h @h,2 @5,2 d @10,2 @i,2 i @5,2 e @15,2 \
1b @1bk,4 @4m,3 -3z @4m,2 1y -egb58 5 -egbcd b @b,2 -ehpbf -e @2,1 @b,6 @n,2 @4v,2 -j @3b,2 1y -g7ip8 6 -g7iwd b 1c o -g8wvf -f @2,1 @b,6 8 1o @10,3 -1a \
@10,3 -ehppo @1b,a @b,1 6 -ehpwt a @n,2 @10,2 -j @10,7 @1b,7 -g8x9o @b,3 @1ae,3 @5p,3 -1j @20,8 @b,2 -f @b,7 @n,2 @5y,2 @2n,9 @b,2 @n,8 d 1o 1c n @1n,1 \
-1b @20,8 @b,2 @20,5 7 @b,2 @n,2 m @a,1 -k @n,4 @c,3 @b,3 -g @2,1 h @y,5 5 1m 1d 8 1n @74,1 -3w 1z -egbji i -egbqn a 1n @62,1 3 1z -g7j3i j -g7jan a 8 1n \
@7a,1 -13 @2,1 i 1n -g7jht e @2,1 i 1d 8 1o @r,2 -z @r,1 b @5,2 7 @5,2 @b,2 @u,1 3 @u,1 b @5,2 7 @5,2 8 1o 20 -egbxs -14 -egc4x b @5,2 8 @5,2 @b,2 -g7jhs \
3 -g7jox a @5,2 8 @5,1 b 1m 1d d @1x,2 -1j @y,2 i @y,2 @25,3 @89,3 @1x,2 -t @2,1 j 1n @89,2 @5,2 1d d @1r,3 -11 @1r,4 8 @5,2 @22,8 @b,3 d 1o @s,1 -15 \
@1o,2 j @1o,2 @8,2 3 @12,2 1e 1b @15z,4 @c5,2 -4i @6b7,5 @ca,2 @b,2 -hypuz -8 @6a7,5 @6a1,2 t @cs,3 -11 @cs,3 v @d6,8 @q,2 @6am,3 u @r,2 @2,1 h @8,1 6 \
@14e,3 @g,2 -18 @6ax,2 @5,2 -4 @l,2 @1h,4 @6bd,6 n w @13,3 -12 @c,7 @1e,7 @b,4 s 1f 1d t @d7,2 -3n @d7,2 @cu,2 t @6bg,5 t @d4,2 -j @4v,1 j @5,2 e -hyqnj j \
t @d4,2 -u @d4,2 @2,1 f @z,2 w @d,1 -q @2,1 x w @w,3 y 1d w 1h @a,1 -j @2,1 i @2,1 f w -hyr1t -b @2,1 y 1b @102,4 @3s,3 -3n @ab,6 c @b,3 -g @b,4 @9m,3 \
@n,2 @41,2 -k @41,4 @8,3 -4 @2,1 g @8,1 7 t 1o 1c v @a3,1 -12 @u,1 @a5,5 @15,3 @ag,3 @15,6 @n,2 @15,5 1y -hyq98 6 -hyqgd c 1c u -i04ff -g @2,1 g @b,2 7 \
@b,2 @wb,3 1c x @n,1 -1m @1u,5 @8,2 @1u,5 @h,2 @6,1 -9 @6,1 o @53,4 o w 1o @l,3 -13 @t,3 7 1c x @1d,1 @6w,2 @1f,6 @k,2 y @a,1 -l @k,5 @8,2 @7g,4 7 s 1m 1d \
t @am,2 -3p @am,2 1n @4w,2 @5r,3 @am,2 -u @ar,4 f @54,1 i 1d t 1o @l,1 -11 @de,4 b 1o @o,1 3 @q,3 @aa,2 @bh,3 1o @o,1 e @2,1 j 1m 1d w @19,2 -19 @69,2 \
@1e,5 @6c,2 -t @6c,2 1d w @10,2 -k @c,2 @5,2 @h,4 @10,2 -u @2,1 k @2,1 f"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block073
