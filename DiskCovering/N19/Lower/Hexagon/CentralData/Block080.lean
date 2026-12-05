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

/-! Deterministic central-range partition subtree with 2256 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block080
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (13 / 32), (642857142857 / 1000000000000)], ![(5067 / 6400), (7 / 16), (334821428571 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6903, "19 0 1iz 1z4 1 r 1s 2 8dh6b0qn cre66i9s 0 f33 jr4 1 1h 3k 2 22llutuh 36ujjmkg 0 tzj 13i8 1 2x 74 2 44fizqcr 6dp3394w 0 1nsf 270g 2 1niy52t5 \
2jvmu3nk 0 c15 fsw 2 8bxsv629 @u,1 2 11l6p4xb 1lf9rta8 1 5t e8 1 5v e8 1 2z 74 1 5x e8 1 5z e8 0 uct 13i8 0 1oiz 270g 0 1ow9 @10,2 tx0ex9t 19xtf1ts 2 \
uge49t5 @3,2 23r4xpur @1l,1 2 8fs8gsr7 @13,2 8e8v0y2t @3,2 129ettlh @16,1 2 8hblwnfl @6,2 8iuzci3z @3,1 1 1j 3k 1 31 74 1 33 74 1 61 e8 1 63 e8 1 65 e8 1 \
67 e8 0 fgd jr4 0 uq3 @1l,2 1p9j @1i,2 883d9jdb @36,2 1pmt @1r,2 v3d @c,2 cef fsw 0 1qdd @9,2 1 2 3 4 5 6 7 8 9 -eoleb 1hn @2,1 e a -en784 9 -en7f9 c \
@b,3 -i @b,3 -eolsk a @b,2 7 8 b -gfsyb -p @2,1 e a -gees4 a -geez9 c @b,3 -j @2,1 f a -gftck @b,3 6 7 c 9 -en7mf -z @2,1 e d -en80o 9 -en87t c @b,3 -i \
@2,1 f @b,5 7 c b e -gef6f -o @2,1 9 @5,2 5 @5,2 d -gefko 1 b -gefrt c @2,1 e c b f @d,1 -w @2,1 8 @5,2 6 @k,a 5 6 g @2u,3 -32 @2,1 f @2u,2 9 -eolzp c 8 \
@34,2 @8,2 o @8,2 g @32,7 @2r,2 -gftjp @32,a @b,2 6 g @32,5 @2r,6 c 9 -eom6v -i @2,1 @3d,3 a @b,2 g c b h @2b,1 -p @2d,2 @5,2 @2i,5 0 @2i,4 f c b -gftqv \
-x i @f,1 @31,2 @h,4 @e,1 d 4 5 j 7 8 k @20,1 -31 @5f,8 @b,2 @2d,4 @b,4 7 8 l e -geedv @31,2 8 @5,2 6 @2,1 9 a l @j,1 1 @2,1 f l @m,1 -3 @2,1 f 8 l f \
@l,1 -y @2,1 9 @5,2 6 @s,2 @n,3 2 @2,1 e @n,2 -2 @n,2 j 7 c k @5y,2 -1e @63,4 @31,4 k @2l,2 @2,1 f k @2o,1 -3 @34,3 k @30,2 -x @i,2 @66,6 @n,a 7 c l e m \
-gef6e -13 -gefdj c @5,2 -3 @5,2 @b,3 -6 @b,4 -4 @5,1 d d l @y,1 -c @10,2 l @10,2 -gd17d g c l f @j,2 -z @j,2 @o,5 @b,3 -7 @b,7 @z,9 @2,1 g 5 j g @50,3 \
-35 @7o,5 @5b,9 @7o,4 g 8 l @8b,2 h @o,2 @4q,2 a l @g,1 1 @2,1 @58,3 @4l,3 @k,3 -z i @x,2 @k,3 @j,2 l @10,1 d @2,1 f j g c k @7y,2 @52,3 @5,2 @b5,4 @4f,2 \
1 @52,9 @84,2 @52,3 @5,2 @n,b -2 @n,2 g c l h @3n,2 -15 @3s,7 @b,3 @43,g @10,3 c l i @52,5 @1l,1 -4 @8,3 6 @w,i n 3 4 6 7 o 9 e -eltuj -43 -en8ez @5,3 6 \
@5,2 p 9 -elu8s -1 @2,1 f 9 -elufx -3 @2,1 f o 9 f @g,1 -w @i,2 @5,2 @n,e 7 o b e q -gd1ei -12 -gd1ln b @5,2 -2 @5,2 @b,3 -6 @6,1 c @5,2 -3 @5,2 p b \
-gd1ss -c @2,1 f b -gd1zx -3 @2,1 f o b f q -gefyy -x @o,3 @5,1 @z,2 c @b,3 -7 @b,4 @z,2 d @z,3 -d @2,1 g @z,2 -4 @2,1 g 6 g o 9 h @2h,1 -1r @2j,2 @5,2 \
@2o,5 -en8t8 0 @2,1 @2o,3 -4 @3b,4 i @3b,4 @5,2 @n,a -en90d -3 @2,1 f g o b h -gefyz -13 @2,1 9 h @21,2 6 -geg63 @26,4 @5,2 p b -gegd8 @35,a i @r,1 -x \
@t,2 i @t,e @2,1 f b -gegkd @t,3 4 j 7 o k @4p,3 -24 @4p,6 d @b,3 @41,2 d @50,6 k @50,4 k @1v,5 k f @j,2 -y @o,3 @4p,3 c @b,3 @5z,4 @b,4 @z,b 7 o l @1o,3 \
-13 @6o,7 @6z,c l @10,4 l @10,3 g o l @1z,5 @1o,6 @1z,7 @z,9 g @z,4 f j g o k @5j,3 -1s @11,5 @4q,2 @b,3 @30,6 @51,3 @30,9 @z,3 @5p,3 -y @5p,7 @b,3 -6 \
@b,6 d p k @5y,1 -d @2,1 g @3z,5 g o l @1o,3 -14 @1z,c @5a,3 -4 @9z,3 @3z,c @1o,3 -z @1j,2 @o,3 @5,2 @1z,a c p l @7z,3 @3z,6 3 4 r 6 7 s 9 -elun2 -46 \
@2,1 f 9 -eluu7 -4 @2,1 g @b,3 -9 @b,4 -3 @2,1 f 7 s b -gd272 -f @2,1 f b -gd2e7 -3 @2,1 f @b,3 -9 @2,1 g @b,2 -4 @2,1 g 6 7 t 9 -elv1c -1h @2,1 f 9 \
-elv8h -3 @2,1 f @b,3 -9 @2,1 g @b,2 -4 @2,1 g 7 t b -gd2lc -f @2,1 f b -gbo81 -3 @2,1 f @b,3 -9 @2,1 g b -gd2sh -4 @2,1 g r 6 @2c,4 -1s @2c,7 @b,3 -8 \
@b,7 g @2n,n g @2n,e -8 @b,4 @2n,3 g @2n,7 @2a,1 -3 @2,1 @2n,c 4 r j 7 s k @1o,1 -24 @21,2 k @21,5 @b,2 @21,2 @b,5 g 7 s l @a,1 -g @2d,2 l @n,5 @b,2 @n,3 \
@b,4 g j 7 t k @1o,1 -1h @21,2 k @4o,5 @b,2 @21,3 k @21,4 7 t l @2o,2 -gbo0w g l @l,1 -4 @2,1 g @b,3 -a @n,2 l @2z,2 @b,2 r j g @2c,3 -1u @20,2 @2n,a \
@b,3 @4o,3 g @2n,a @b,4 -a @2y,7 j g @2n,7 @4o,3 @b,4 @2n,2 @b,6 @2c,4 -g @2c,5 @5b,3 @b,2 @3a,3 @b,2 @3a,3 2 3 u 5 6 v @11y,2 -7k @11y,2 p @126,4 -j \
@126,4 d v @11v,3 -q @ui,4 b @126,7 @12h,5 d 6 v @11v,3 -z @11v,7 @126,7 -eoml4 @b,3 v @11m,3 -p @2,1 f @11j,2 a @11z,2 @b,3 -j @b,3 -gfu54 @b,3 5 6 w 8 \
-epzyr -2p @29,5 @8,2 -j -eq0d1 o w 8 b -gh7ir -d @2,1 @23,6 8 @8,1 -j @8,2 p @14h,3 w @2b,5 f @20,2 9 -eoms9 d @b,3 -j @b,4 a @b,1 c w @20,3 -q @20,5 \
-gfuc9 @2b,4 -i @2,1 e @b,4 d u 5 j v @yj,3 -34 @4c,8 @yu,4 @b,6 v @ya,3 @4z,2 @z6,5 d @b,3 -k @b,7 j v c k x @1p,1 -z @2,1 9 x @xs,2 @5,2 @xs,b c k y \
@g,1 -y @i,2 @5,2 6 @n,3 @2j,1 1 @k,2 @175,3 v c l @13,2 -15 @18,3 @xa,6 -gftqu @xa,6 -b @129,6 f c l @1e,b @n,2 @21,3 @xx,5 5 j w @3r,3 -37 @42,9 @61,2 \
@6b,4 @b,2 d w @3r,3 -r @42,9 @l,1 -k @2,1 @b,3 @y,3 j w c k @41,2 z @64,2 @3c,5 @5v,2 @e,3 -k @6h,4 b @6h,2 w c l @o,2 @6u,2 9 @5,2 @2r,5 @u,2 @2,1 g \
@3e,7 10 @5f,3 a @5,2 @5f,2 a @1g,3 l @1h,2 @2,1 f n 3 u 6 v o 9 x @x3,1 -45 @x5,2 @5,2 @xa,e o 9 y @g,1 -x @2,1 a @5,2 5 @5,2 p @m,2 @k,2 c @k,2 v o b x \
@wz,1 -14 @x1,2 @5,2 6 @5,2 @wv,3 0 @ow,2 @wv,3 @2,1 f o b y @g,1 -y @2,1 a @5,2 5 @5,2 @n,5 @xi,4 @2,1 g 6 w o 9 @1p,1 -1s z @3,1 @134,2 9 @1u,7 g o 9 \
-eomzf -y 10 @h,2 @5,1 @2b,4 @g,2 w o b z @1e,1 -p @23,2 @5,2 @28,6 1 @1l,6 f o b 10 @28,2 -gfujf a @5,2 6 @5,1 @2v,c u j v o k x @sd,2 -26 @st,7 @b,3 -7 \
@b,4 @vr,5 @10s,4 k @3a,4 o k y @vr,5 @1p,1 -3 @8,3 @11o,7 @vo,4 @w,8 v o l @1l,3 -15 @p,7 @1w,8 @27,3 @up,5 f l @1w,5 l @1o,3 @vo,5 @2k,3 @b,3 @xn,9 \
@z,2 @xn,3 @z,5 j w o k @54,2 -1u @6p,2 z @q,2 5 @q,2 @32,2 @2r,3 @4p,3 @2r,4 f o k @5c,3 @5u,2 @5c,3 @7k,3 @n,a w o l @19,3 @3e,2 @33,6 @b,3 @5a,7 @2f,c \
o l 10 @3e,4 @5a,3 @8,3 @5a,2 @w,h 3 u r 6 v s 9 -en97i -49 @2,1 @w1,5 g @b,3 -9 @b,3 -en9en -3 @2,1 f v s b -gegri @wc,a @b,1 -9 @2,1 g b -gegyn @b,3 6 \
v @wc,5 @yo,6 @yz,5 @wn,5 g v @w1,3 @r1,3 @w1,5 @yz,d w @2c,3 -1s @2c,7 @2n,5 g @b,5 w @2c,3 -g @2c,5 @2,1 @2n,a @b,2 6 w t 9 -en9ls -1h @2,1 @2c,6 @b,3 \
-9 @2,1 g 9 -en9sx -4 @2,1 g w t b -geh5s -g @2,1 @2n,8 @9,1 -9 @b,3 -gehcx -3 @2,1 f u r j v @w1,3 -26 @yo,7 s k @1z,1 -a @21,2 @b,5 v @wc,8 @wo,3 s l \
@2o,4 @b,5 j v @w1,3 -1i @yo,4 @wc,6 @yc,3 @b,5 v @wc,8 @2o,2 h @yz,9 @5b,3 j w @2c,3 -1v @2c,3 @4d,3 @2n,8 @b,4 w @2c,3 @5b,3 l @5b,5 @2n,6 @n,4 j w \
@2c,3 -1j @2n,9 @4o,4 @11m,5 w @yz,a g t l @n,4 @2y,5 1 2 11 4 5 12 7 8 13 e 14 -geedu -8g -geekz c @5,2 -4 @5,1 d @b,3 -7 @6,2 @b,5 a 13 -gees4 -b \
@1xe,2 13 @1st,5 13 @1sp,2 -z @1y1,3 14 -gfsya 6 @t,3 @5,1 @t,2 c @t,5 f @t,5 7 8 15 e 14 -i5lxu -15 -i5m4z d @5,2 -4 @5,2 @b,3 -7 @b,6 c a 15 -i5mc4 -b \
@2,1 f 15 -i5mj9 -2 @2,1 f 8 15 f @j,2 -z @j,2 14 -i70ia -3 @5,2 @b,3 @z,4 @b,1 @1a,3 @z,b 12 7 c 13 @1yk,3 -1f @1sm,7 @b,3 @1tt,9 13 @1sx,4 13 -gd17d -2 \
@2,1 f c 13 @1yv,n @z,6 @vz,4 7 c 15 e m -i5mqe -14 -i5mxj c @5,2 -4 @5,1 d @b,3 -6 @b,4 -3 @5,2 d 15 -i5n4o -b @2,1 f 15 -i48rd -3 @2,1 g c 15 f @j,2 \
-10 @u,2 @z,5 @b,3 @z,f -i5nbt -3 @2,1 g 5 12 g 8 13 @205,2 -38 @6u,2 h @6u,3 -gft5f c @6u,3 @5,1 @7n,6 @6u,6 8 13 @20e,2 @7n,2 8 @5,2 @25o,2 9 a 13 \
@y0,1 2 @213,2 @n,5 g 8 15 h @62,2 -16 @67,5 -i70pf d @b,3 @6i,6 @b,2 @7h,d i @j,2 -10 @j,2 @o,5 @b,3 -7 @b,7 a 15 -i70wk -b @2,1 @7h,7 g c 13 @20z,3 \
@7h,8 @21a,c @6i,4 g @6i,2 @zq,4 13 @21a,6 @o,5 @b,3 @z,b @143,3 @z,4 g @6i,3 h @62,2 -16 @6i,7 @b,3 @6i,2 @b,6 @6i,3 -c @6i,4 -2 @2,1 f c 15 i @j,2 -z \
@76,6 d @b,3 -7 @z,c g @7h,5 4 5 16 7 8 17 @d7,3 -3l @d7,7 @b,3 -6 @b,4 -5 @cj,3 17 @61,4 17 @61,5 17 @d7,3 -10 @d7,7 @di,7 @es,4 @z,b 7 8 18 @fh,l d a \
18 @10,4 18 @1z,5 18 @1o,3 -11 @o,7 @1z,5 @14,3 @2y,2 e @z,3 -c @2,1 g @z,5 16 7 c 17 @d7,3 -1f @4r,7 @b,3 @52,9 17 -i48k8 -c @2,1 g 17 @di,5 17 @di,e \
@z,a @di,4 @z,5 7 c 18 @1o,3 -16 -i48d3 @p,3 @71,3 @1z,4 @b,4 @10,4 18 @1z,4 18 @1z,5 18 @1z,n 18 @1z,4 @z,2 -2 @2,1 f 5 16 g 8 17 @dp,3 -3b @e0,g @7z,f \
@e0,n 17 @e0,2 @z,7 g 8 18 @fz,9 @5,2 h @70,6 @b,1 @70,e 8 18 @1o,3 -11 @1z,b @z,5 @b,1 @z,4 @8y,8 16 @70,3 @dp,3 @7z,8 @b,3 @51,7 e @70,3 @e0,3 17 @e0,5 \
17 @dp,3 @60,8 @b,3 @ez,9 @z,4 g @z,2 @e0,3 @70,3 @fz,e @1z,2 @84,3 -5 @1z,3 @70,2 @10,3 18 @10,4 c 18 @1o,3 -11 @2n,7 @fz,c @7z,6 @2y,3 g n 11 4 12 7 o \
13 @2aq,3 -48 @2d0,j 13 @272,4 13 @272,5 13 @2aq,3 -z @o,4 @27q,3 @2b1,c @z,4 g @z,4 f 7 o 15 e q -i48yi -14 -i495n c @5,2 -3 @5,1 d @b,3 -7 @6,2 @5,2 -4 \
@5,2 p 15 e -i49cs -c @2,1 9 @2,1 7 15 e -i49jx -3 @2,1 9 @5,2 6 @2,1 a o 15 f @s,2 -19 @x,7 @b,3 -6 @1j,7 p 15 @13,1 -d @2,1 g 15 @14,3 g 12 @39,3 \
@2az,3 -1u @2ea,7 h @39,4 @2ba,7 @48,c @2ba,e @57,4 @1ih,5 @48,9 g g o 15 h @2k,2 -16 @30,3 -i5niy @2p,2 c @b,3 @30,2 @48,8 @47,3 @30,6 o 15 i @u,2 -10 \
@z,4 -4 -i5nq3 d @b,3 @z,4 @b,2 @z,7 f @z,5 4 16 7 o 17 @5y,3 -26 @1q,7 @b,3 @51,9 17 @51,4 17 @21,5 17 @5p,3 @21,4 @60,9 @30,7 @z,2 @30,3 @z,5 7 o 18 \
@1o,3 @40,4 @1o,3 c @1z,5 @10,7 18 @10,4 18 @1z,5 18 @1z,n @z,a 16 @30,3 @5p,3 -1w @q,7 @b,3 @a8,5 @3z,6 @30,8 o 17 @5p,3 -11 @6z,6 @60,4 @z,4 @60,3 e \
@4y,b @30,3 @7z,7 @1o,4 @1z,c @3z,c i @j,2 @1z,5 @1o,3 @b,3 @1z,9 @z,2 @1z,2 h @z,5 11 4 r 12 7 s 13 -gd272 -4b e @1gz,2 @2,1 a 13 -gd2e7 -d e -gbntr g \
@5,1 9 @h,3 -j @1gs,2 @e,2 @1ls,3 7 s 15 e -i49r2 -f @2,1 9 @5,2 7 @5,2 15 e -i2vdr -c @2,1 9 @5,2 7 @5,2 s 15 @f,1 -j @2,1 g 15 f -i49y7 -4 @2,1 a @2,1 \
6 12 7 t 13 -gbo0w -1i e @2fw,2 @2,1 a 13 -gbo81 -d @2fy,3 13 @1gz,4 @b,2 @2fy,3 7 t 15 e -i2vkw -g @2,1 a @2,1 6 15 -i2vs1 -3 @2,1 g t 15 f @a,1 -a @2,1 \
9 @2,1 7 @e,5 r 12 g @30,3 -1v @30,4 @1js,4 @b,2 @2ir,3 @3b,4 g g @2o,3 -g @2o,3 @2j,1 -3 @2,1 @b,4 -a @b,7 12 @2i,4 @1kf,3 13 @1mg,5 @b,2 @1p3,3 @b,4 h \
@2f,3 -i4a5c -g @2,1 g 15 -i4ach @2q,5 @9,1 -a @b,5 @2,1 g 4 r 16 7 s 17 @1o,1 -27 @1q,2 17 @4y,1 -3 @2,1 g @b,3 @21,3 17 @4z,3 h 7 s 18 @2o,4 18 @n,5 \
@b,2 @n,3 18 @2o,2 @b,2 16 7 t 17 @4b,1 -1j @2,1 h 17 @1z,1 -4 @21,3 @b,2 @4q,2 @b,5 h 7 t 18 @5g,3 g 18 @5e,5 @b,2 @n,2 @b,5 h r 16 @2c,4 -1y @2,1 h \
@2c,5 @b,3 -b @b,7 @2c,4 @2n,4 @5b,5 @2n,8 @n,2 16 @2c,3 @4b,1 -1k @2,1 @2c,6 @b,3 -b @b,3 @4o,4 @2c,3 @5b,2 @2z,2 @2c,2 @n,4 @b,2 @n,3 18 @5m,4 2 11 u 5 \
12 v 8 13 x -gfsyb -7z @1eb,2 @5,2 @1eg,a -gftjp -2 @3f2,2 8 13 y @g,1 -10 @i,2 @5,2 @n,4 @m,2 @k,2 @3fm,3 v 8 15 x -i70ib -16 @2,1 9 x @xr,2 6 @y2,2 \
@8,1 -4 @1ds,3 2 @1ds,3 -i713p -2 @2,1 f 8 15 y @g,1 -10 @q,2 @5,2 6 @5,2 @n,b 12 v c 13 @2h8,3 @1ef,5 @3kr,3 @b,3 @3kr,5 @b,2 @1kx,c c 13 y @2i2,2 \
@1ef,4 @2i7,4 @b,3 @1ef,4 @b,4 @1fe,a g v c 15 x @yg,a @b,3 @1dg,b @1kx,5 @1ef,5 y @10f,6 -i71au @o,3 @b,3 @zf,4 @b,4 @1ef,b 5 12 w 8 13 @5s,1 -3b z \
@3lj,6 2 @2ja,3 13 -gh7ir -l @2ja,4 c @2jx,4 15 z @58,1 -s @5a,2 @5,2 @5f,8 g @62,7 10 @g,1 -11 @2,1 a @5,2 5 @5,2 a @m,2 @h,1 d 12 w c 13 @2jk,2 -10 \
@2jp,3 @4m,2 6 -gftxz d @8,1 -3 d 13 @2j6,2 @5n,9 @2js,4 9 @5,2 @2kf,4 @n,2 2 @2,1 f 13 -gfuc9 @n,3 w c 15 z @3w,2 @5b,4 @41,2 -i71hz d @b,3 @5b,4 @b,3 e \
@1jq,a g c 15 10 @j,2 -11 @u,2 -i71av -3 @8,3 6 @8,3 -4 d 15 -i71p4 2 @2,1 @t,6 u 5 16 v 8 17 @ag,3 -3p @18n,7 @b,3 @1am,c @a7,2 17 @4s,2 -i5mj9 g 8 17 \
@ap,2 @4s,2 9 y @bk,8 @q,2 @5i,3 @q,3 @5i,2 v 8 18 @1f,3 -17 @19x,2 @1a2,5 @b,3 -8 @b,7 a 18 @1q,4 @1ad,4 g 8 18 @1l,3 -12 @o,7 @b,3 @2p,9 @z,4 g 18 \
@1z,4 16 v c 17 @am,3 -1g @192,4 @ax,f @1ic,6 @5m,5 17 @am,3 @19d,7 @ax,8 @1bc,c @bw,3 v c 18 @1o,3 -17 @1z,h @1bc,e @1z,a e @1z,5 @z,h 5 16 w 8 17 @c1,2 \
-3e @c6,6 a @6o,5 @7e,4 @2,1 @7e,3 @c6,4 9 @5,2 @ct,4 @c6,3 e w 8 18 @db,b @5u,2 3 @6t,3 @15,5 18 @10,2 -12 @15,6 @db,4 @k,2 e @6e,3 w c 17 @bp,3 @6e,4 \
@g1,4 @c0,9 @1hq,7 @1gr,6 c 17 @c0,5 e @bs,2 @c0,6 @cw,6 17 @c1,1 @w,8 w c 18 @1l,3 @6b,2 @1l,6 z @57,2 -8 @i8,8 @1go,4 @6b,8 @1o,3 -12 @1j,2 @1o,5 @b,3 \
@z,3 @dz,3 @w,2 2 @w,7 n 11 u 12 v o 13 @2sn,3 -4a @2od,7 @2sy,c 13 @3nn,4 @1gl,5 o 13 @2sy,8 @o,3 @2sy,5 @z,b f 13 -gegkd -2 @2rj,2 v o 15 x @13y,2 -15 \
-i5nq3 c @16d,3 @1cd,2 @b,3 -7 @6,2 @b,5 p 15 -i5nx8 -d @2,1 @1dc,8 y @1dc,3 @o,7 @b,3 @z,5 @1dn,2 e @z,7 -i5o4d -3 @2,1 g 12 w o 13 @2t8,3 -1v @2tj,j \
@30,9 g o 13 @2tb,3 -10 @z,7 @b,3 @z,d g @z,2 @2tm,3 w o 15 z @2k,2 -17 @30,7 @b,3 @30,i h o 15 10 @1bb,3 @z,7 @b,3 @z,b -c @3z,7 u 16 v o 17 @5p,3 -29 \
@r,7 @60,4 @1io,6 @1cd,b h o 17 @5p,3 @21,5 @o,3 @60,c 17 @30,4 @z,5 v o 18 @1o,3 -17 @1o,7 @1z,c @1cd,a o 18 @1z,n 18 @40,4 @1hb,6 w o 17 @5p,3 -1x @q,7 \
@60,c @30,4 h 17 @51,4 o 17 @60,8 @o,3 @60,c @z,2 @20,3 @z,5 w o 18 @7z,8 @1z,f @30,6 @7z,5 18 @1o,3 -12 @j,2 @o,4 @7z,6 @b,5 @z,4 @2y,3 @z,4 g 11 u r 12 \
v @1dj,3 -4e @1gu,6 @1du,4 @3ty,3 @b,5 v @1du,g h @b,2 @196,3 12 v @1dj,3 @2vm,3 @1dj,2 @2uz,4 @1gn,6 @2y9,6 @1du,8 @18v,2 @1du,5 h @b,2 -4 @2,1 h r 12 w \
s 13 -gegri -1w @2xb,2 @1gh,4 h @b,3 @2y9,3 13 @2y9,6 15 -i5obi -g @2,1 @2n,8 @9,1 -a @b,3 -i5oin @b,2 h 12 w @2c,3 -1k @2,1 h @1g6,5 @2n,b w @2n,j @b,3 \
u r 16 v @1dj,3 -29 @1g6,4 @21,4 @1gh,7 @b,3 v @1du,5 h @1dj,2 @1eh,4 @b,2 @1eh,3 @1e5,5 16 v @1dj,3 -1j @21,2 @1dj,5 @b,3 @21,3 @b,2 @4o,3 v @1du,4 @n,2 \
@1dj,3 @c,2 @1du,9 @5b,3 16 w @2c,3 -1z @2c,6 h s 17 @4o,4 @b,5 w @2c,3 -h @1g6,7 s 18 @l,1 -b @2,1 @2n,5 h 16 w @1gh,5 @2n,5 @1gh,b h w @2c,3 -h @2c,6 \
@1gs,4 @3a,3 @b,2 @3a,3"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block080
