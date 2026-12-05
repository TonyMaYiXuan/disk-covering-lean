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

/-! Deterministic central-range partition subtree with 3344 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block049
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (3 / 16), (117857142857 / 200000000000)], ![(3131 / 3200), (1 / 4), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨10221, String.intercalate " " [
  "1r 2 7v0p0sm3 cre66i9s 0 4nb 4xs 1 7 w 2 1x7stch5 36ujjmkg 0 93z 9vk 1 d 1s 2 y821pkh 1lf9rta8 0 pz sg 1 p 3k 0 zvz 13i8 1 1d 74 2 r83w6l5 19xtf1ts 1 \
1f 74 0 1zlb 270g 2 7l0rnr7l @16,2 1zyl 270g 0 1099 13i8 0 20bv @6,2 20p5 @f,2 3tnwwrm3 6dp3394w 2 7mk53lvz @i,1 2 1j7wiaih 2jvmu3nk 1 r 3k 1 1h 74 1 1j \
74 0 iel jr4 0 10mj @u,2 em3 fsw 0 21fp @x,2 7ed 7wg 0 21sz @6,2 2269 @13,2 7rxy539b @10,2 7qekp8kx @3,2 1kanwzl5 @13,1 2 ywa6e8n @2f,1 1 f 1s 1 t 3k 1 \
1l 74 1 1n 74 1 v 3k 1 1p 74 1 1r 74 1 3h e8 1 3j e8 2 3wctfiar @26,2 1yk92pth @3l,2 1w9 1z4 0 irv jr4 0 11d3 @1x,2 22jj @1o,2 ezd fsw 0 11qd @9,2 j55 \
@f,2 123n @6,2 12gx 13i8 2 40l3e3nt @x,2 3z1py8zf @3,2 zkib2wt @1x,1 2 1zwpc35t @13,1 2 1mg6qdqh @26,2 82pk81zz @2c,2 85sb3rcr @40,2 1 2 3 4 5 6 7 8 9 a \
b -p4v8z 18w -p4vn9 q @5,2 -e @5,1 r @b,3 -a @b,7 9 c @7,2 -17 @c,3 d @d,2 @2,1 f e -p4vn8 c -p4vud e c b f @a,1 -o @2,1 e @k,1 d @8,3 -f @k,7 8 g @1f,3 \
-1e @1a,2 b h @13,9 a b i @13,4 @c,2 d @c,2 @b,3 -t -qxhdf @n,3 @b,2 d g c @10,3 -1l @o,6 d @b,3 -s @o,7 c b i @a,1 -o @2,1 @1b,8 @9,1 @1b,4 -qxhro @b,3 \
7 8 j 9 a -p4w1j -35 @2,1 c @5,2 h @2,1 d 9 a -p4wft -g @2,1 d @5,2 h @2,1 c j 9 c @g,1 -17 @i,2 @5,2 g k -p4w1i d -p4w8n e 9 c @j,1 -t @q,2 @5,2 g l \
-p4wfs d -p4wmx e 8 j g @1c,2 -1e @u,2 @1h,3 @u,5 g @1f,2 -u @1k,4 i @1k,3 g c @j,2 -18 @j,2 @5,2 -1 @5,2 @b,3 3 @b,7 g @1o,2 -u @1o,5 c @6,2 3 @6,2 @5,2 \
0 @5,1 d 6 7 m 9 n @6y,3 -4r @4v,8 @b,2 -r @b,7 n @79,6 @4v,6 @b,2 @5i,2 @b,6 9 o @10,3 @66,9 @b,2 @66,8 o b f @a,1 -p @c,6 e @b,3 @66,8 m g n b h @c,1 \
-1f @6v,8 @b,2 @20,4 @p,4 n @77,3 @1c,4 @c,2 -qxhyt @7i,a @b,2 g o @10,3 -1n @o,8 @b,2 @o,8 o @1b,5 @1n,3 e @1b,7 @b,6 7 m j 9 n @66,2 -36 @66,1 d @5,2 0 \
@5,2 @b,3 @6m,8 9 n @69,2 -t @69,2 @6e,5 @b,3 @6p,8 j 9 o @v,2 -1l @1b,7 @b,3 @1b,9 o @1b,9 e @b,3 @1b,2 @b,6 m j g @2c,3 -1f @11,7 @2n,b g @2c,3 -u \
@2c,7 @b,3 4 @b,4 -1 @5,2 j g @2c,3 -1n @10,7 o k -qxi5y @1b,4 @5,1 -1 -qxid3 e g @2n,5 @10,6 @2n,5 @b,6 5 6 p 8 q a b r @5q,1 -4e @92,7 @b,3 @81,8 a b s \
@fj,5 @6q,5 @b,2 -u @7d,7 q c @10,3 @81,9 @b,2 @81,8 c @10,3 @9c,9 @1b,7 @1m,3 8 t a b u @ao,3 @e,6 @b,3 @20,7 f a b v @a,1 -q @2,1 g @1c,6 @b,2 @1c,8 t \
c @10,3 -1o @10,7 @b,3 -v @o,6 f c @1b,5 @1y,7 @1b,a p 8 j q a @6l,2 -38 @6q,7 @b,3 4 @6q,4 -2 @5,2 q @i4,2 @j3,3 @i9,4 d j q @hy,3 -1a @i9,9 @7p,9 q \
@i1,3 @7p,8 @ik,2 4 @k8,7 t a @t,2 -1f @t,2 @y,5 a -qxi5z 4 @2,1 d t @lv,6 -qxik9 j @2,1 d j t @1r,3 -1b @t,7 c @t,5 c @m,1 -f @o,2 @5,2 i @5,2 6 p m q n \
@7m,3 -4k @8l,8 @b,2 @4n,8 n @7m,3 @5a,9 @7x,a q o @10,3 @6l,5 @1b,e o @1b,m m t n @7m,3 -1g @7m,7 @7x,b n @7m,3 -r @98,4 @7x,6 @n,5 f @98,3 o @10,3 -1p \
@1b,i o @1b,5 @10,6 @1b,a f p m j q n @62,2 -39 @7y,7 @b,3 3 @6,1 f @98,3 @5,2 q @h9,8 @89,2 f n l -qxik8 @fy,4 @5,1 -1 -qxird e j q @gy,3 -1o @7i,6 f \
@h9,4 @7t,7 q o @v,2 @9k,4 @10,4 @b,3 3 @6,1 f @b,5 m j t @2c,3 -1g @1c,7 n @8s,1 3 @8u,3 n @8u,4 @5,2 @8u,2 e j t @1u,3 -1c @35,4 @1u,3 o @t,3 e t o \
@t,4 @5,2 @9n,3 4 5 w @11b,4 x -p4wu3 -7r -ncb3x r @5,2 -e @5,2 @b,3 -a @b,5 -p4x8d r 9 c @7,2 -18 @c,7 @b,3 -a @6,2 @b,5 8 g @10,3 -10 @d,6 s @1b,4 @o,7 \
g @1b,4 @c,7 @1b,5 s @5,2 -f @5,2 7 8 y 9 a -ncbi7 -2x @2,1 d @5,2 h @2,1 e 9 a -ncbwh -i @2,1 e @5,2 h @5,2 y 9 c @g,1 -19 @i,2 @5,2 h -p4xmn d 9 c @g,1 \
-h @2,1 d @5,2 i @n,2 8 y g @16,2 -11 @j,1 e a @3,1 i @o,2 g @1b,7 @o,2 d y g c @g,1 -19 @i,2 @5,2 @n,2 e g @16,2 @n,3 c -p4y0x i @2,1 d w @yw,4 @2x,2 \
-4h @3d,3 d @6,1 -d @2,1 f @8,1 c @e,3 @43,4 f @3s,2 @e,4 9 o @o,3 -18 @a,2 z -p4x8c c -p4xfh e @b,3 -s @b,4 d @b,1 d o @x,3 -o @x,3 d @8,3 -f @2,1 g \
@v,5 m g @1o,3 -1f @1o,3 h @1o,5 d @22,7 i @e,6 g o @o,3 -19 @2c,4 @w,8 o @r,3 -b @1o,2 @h,3 @z,7 7 m y 9 n @59,1 -2y @4h,2 n @3,1 @5x,4 n @5x,3 e @5,2 \
@6k,5 o @59,3 e @5,2 @n,2 e 9 o @59,4 o @57,1 h @2,1 e m y g @16,2 @6k,3 @1b,4 e g n @h,1 -i @j,2 @5,2 @5x,2 e y g @16,2 -1a @1b,7 g @16,2 -h @i,2 @5,2 \
@n,3 5 w @ut,4 @45,2 -43 @al,c @9y,6 q @aa,3 -1a @c,7 @al,a t 8 t @10,3 -11 @d,7 @b,3 -b @6,2 @z,5 t @10,3 -1b @c,7 c x -qxiyj @1b,2 t @5,2 -g @5,2 p 8 y \
q @ag,2 -2z @57,2 @5,2 j @5,2 q a @3e,3 d @2,1 j y q @ad,2 -x @ai,4 @k,4 @ad,2 @k,3 @5,2 j @3y,2 8 y t @13,2 @59,2 d @n,2 t @d,1 -4 @2,1 x y t @x,2 -y \
@e,9 w @qb,4 @2n,2 -4b @2s,7 @b,3 @3f,7 t q o x r @3g,2 @8m,3 d @8,3 @ai,2 @93,5 @3g,1 @t,4 @5,1 @t,3 m t n @8,2 -12 @3y,7 @b,3 @49,6 -qxjct u t @10,3 \
-1c @c,7 @1b,4 @6,1 @b,6 p m y q @8s,2 -30 @3a,2 @5,2 @4c,4 @8s,2 @8a,3 @8x,6 q @8s,2 -1b @8x,4 @fh,3 q @8x,a m y t @16,2 -12 @a8,4 @o,3 @4o,2 @n,2 x y t \
@10,2 -z @c,2 -qxjr3 @52,3 -3 @e,2 3 4 10 6 7 11 9 12 b d @qi,1 -at @14o,8 @b,2 @14o,5 e @b,2 12 @1e1,7 @150,4 @1e1,5 @we,6 9 13 @10,3 -1m @10,7 @1b,9 \
@o,2 13 @10,3 @vg,2 @xe,7 @1fc,8 @b,2 11 g 12 @1dq,3 @vg,5 @1e1,e 12 @1dq,3 @ws,9 @b,2 @ws,8 g 13 @1fc,a f @b,3 @o,8 13 @10,3 @vg,5 @1fc,d f 7 11 j 9 12 \
@13k,2 -37 @13p,7 @b,3 2 @b,4 @1ec,2 e 9 12 @1cp,a @b,3 @1be,8 j 9 13 @v,2 -1m @10,6 d 13 @150,a 9 13 @150,a @b,3 @1b,8 11 j g 12 @vg,3 @11,6 f @b,3 2 \
@vr,7 g @2n,a e 12 @y3,b g @2c,3 -1n @xs,7 @2n,4 @1b,8 13 @v,2 @1b,4 @5,1 0 @10,2 @b,3 2 @y3,7 6 7 14 9 15 @91,3 -4v @80,8 @b,2 @80,8 15 @9c,5 @n,7 @9c,7 \
@an,4 16 b d 17 @81,3 7 @2,1 8 @7g,6 d 18 @s,3 6 @5,2 8 @j,2 @h,2 7 @h,2 16 @19,3 @89,9 @1k,3 @q,2 e @q,6 f 14 g 15 @9d,3 -1i @s,8 @9o,9 f 15 @9o,e @n,8 \
g 16 @10,3 @192,2 @a1,3 @15s,4 @az,a 16 @1b,a f @b,3 @16f,8 7 14 j 9 15 @6l,2 @1fn,4 @71,4 @b,3 @154,8 9 15 @9o,a 15 @8c,9 f j 9 16 @8c,a @b,3 @9n,2 \
@14l,6 9 16 @16f,7 @8c,3 @b,3 @8c,2 @b,6 14 j g @2c,3 -1i @11,7 @2n,a f g @2c,3 -u @11,7 @2n,4 @b,4 @2n,4 g @2c,3 -1p @1b,7 @b,3 @1b,9 @2c,3 @1b,2 @ao,5 \
f @2n,5 @az,6 10 6 p 11 q 12 @1fh,3 -4l @1fs,i 12 @1fs,l f q 13 @10,3 @1eg,9 @b,2 @1eg,8 13 @10,3 @81,9 @b,2 @1fr,8 11 t 12 @1fh,3 -1h @1fs,f @p,3 12 \
@1fs,a f @b,3 -w -sq3hv @1he,5 f t 13 @10,3 -1q @o,8 @b,2 @o,2 @b,6 13 b v @a,1 -s @10,4 @1b,5 @9,1 @n,4 -sq3w4 @b,3 p 11 j q @ip,3 -3a @6q,7 @b,3 @1h3,9 \
@ip,3 @6q,7 @j0,5 @b,7 j q @ip,3 @81,8 @j0,b q @j0,4 @10,7 @b,3 @1b,7 f 11 j t @2c,3 @ao,5 @2c,3 12 @1h3,5 12 @1ga,3 e @5,2 @1ga,3 j t @1u,3 @1qq,2 @t,6 \
13 @t,5 13 @t,4 @5,2 @t,2 e 6 p 14 q 15 @81,3 -4p @1m5,8 @9n,9 @ho,3 @81,2 @29n,4 @5p,5 @8c,3 @6c,4 @9n,4 16 @9n,f @70,7 16 b s @70,3 @1b,8 @70,9 14 t 15 \
b u @c,1 -1j @7p,8 @b,2 @p,8 15 @8c,5 @c,5 g @b,3 -x @y,2 -sq3w5 f t 16 @x,3 -1c @l,4 g @18,b -sq439 @2k,3 @18,5 @x,2 b @5,1 -h @5,1 v p 14 j q @h1,3 -2v \
@hc,c @9b,7 @hc,5 @7p,6 @b,3 @g1,7 f j q @h1,3 -1q @1b,6 f @jz,a @5n,3 @hc,b @7g,1 2 @7i,2 14 j t @26,3 -14 @26,7 15 @1pf,5 15 @8c,4 @5,2 h @1q8,4 @1o,3 \
@1q8,3 @l,1 -1 16 -sq4af h @2,1 e t @1f,2 @q,3 @5,2 @92,3 4 10 w @14e,4 @1jq,3 -7v @1k1,i 12 @1k1,6 @c,5 @b,3 @n,2 @1k4,6 9 13 @10,3 -1m @1b,h e 13 @10,3 \
-p @c,7 @b,3 -t @1b,4 @b,3 @14e,3 @1ke,3 -1h @1p,7 @b,3 @1c,8 12 @1kk,3 @1c,2 @1c6,4 @8,2 @1c6,3 @k,4 @yc,3 @x,3 -1p @1m,7 @b,3 @1x,2 @o,3 e @2k,4 @10,2 \
-q @n,8 @b,2 -t -qxiyj @n,6 7 11 y 9 12 19 -p4xmm -3d -p4xtr e @5,2 0 @5,2 12 -p4xmn 3 @1lp,3 12 @1bh,4 @5,2 @1lp,3 y 9 13 @o,2 -19 @t,7 13 @t,2 @8,2 e \
@8,2 9 13 @p,1 -v @r,2 @5,2 @w,3 11 y g @1f,2 @1cd,2 d @5,2 @1si,4 @1k,b g @19,2 @1ml,3 @5,2 @n,4 @16,2 @n,3 @5,2 @1do,3 w @122,4 @6p,3 -4l @6d,8 @b,2 \
@6d,5 @5z,3 15 @70,a f @70,5 @y,6 9 16 @10,3 -1n @1b,a @6z,8 16 @8b,f @5r,1 @62,6 @11q,3 @8b,5 @20,7 @b,2 -u @p,6 f 15 x i @a,1 -q @6s,7 @b,3 @n,4 -qxjcs \
@b,3 g 16 x h @b,1 -1p @10,7 @b,3 @o,5 @b,3 16 @10,3 -r @10,7 @1b,9 -qxjjx e 7 14 y 9 15 @8e,a @b,3 3 @b,7 9 15 @7o,4 @5,2 @8k,5 16 @8k,a @b,3 @z,9 16 1a \
-p4y0w -v -p4y81 e @5,2 0 @5,2 16 @13,1 3 @2,1 f 14 y g 15 @7z,1 -14 @81,2 @5,2 @86,4 @1o,2 @86,3 @5,2 @1ve,5 16 @1mh,2 @a2,4 f @8,2 @b3,3 g @19,2 @q,2 f \
@5,2 @2j,2 f 10 w @zz,4 @1pw,3 -4a @1q4,8 @5v,2 @8,1 @ef,3 @6,1 -c @6,1 u @1ot,4 t q 13 x r @8,1 -1b @4u,2 @t,4 @1qk,2 @8,2 @i,1 d 13 @1pm,a @yz,3 @8,2 \
-13 @8,2 @16,5 @b,3 @o,2 @b,5 u t @10,3 -1d @c,7 @b,3 -c @6,1 v @5,2 -h @5,2 p 11 y q @d4,2 -31 @3l,2 @d9,5 q @d9,7 @1qx,5 @d4,2 @1qx,3 @d9,5 q @d9,9 f \
11 y t @16,2 @5r,3 @1qg,7 y t 13 @a,1 -z @2,1 @e,6 -qxk5d x w @vh,4 @44,3 -4e @4x,2 @2i,1 e @4c,5 @8,3 15 @31,4 @3c,6 q 16 @l,3 -1c @4x,3 @t,4 -g @8,4 16 \
@t,a @uh,3 @8,2 -14 @d,7 @1h,5 @4i,6 t @10,3 @55,2 @c,6 @b,3 -d @55,8 14 y q @9g,2 @55,3 15 @3h,1 i @3l,2 q @9l,4 f @4h,2 y q 16 @d,1 -y @f,2 @5,2 @k,2 \
@se,3 @52,4 @46,1 j 14 y t @d,1 -q @2,1 w t @a,1 -2 @4i,2 @b,3 @4v,2 x @b,5 2 3 1b 5 6 1c 8 1d a b 1e @ys,1 -a8 @z3,2 -qxhrp e @8,3 -h @2o2,2 @8,2 a b \
@6,1 -c @6,1 u @5,2 -h @5,2 1d c @l,3 -1c @t,7 -g @8,4 c @o,2 -b @6,1 t b 1f @e,6 8 1g @19,3 -11 @19,7 a @xp,2 @1k,4 @xu,2 @5,2 1g c @7,2 -1c @c,7 @b,3 \
-c @yc,1 @b,4 @5,2 1c 8 j 1d @2vk,2 -2v @141,2 @5,2 i @5,2 1d @2vk,2 @2l9,3 @2vp,6 1d @2ve,2 -1c @i,2 @5,2 @n,4 @2vj,7 @n,3 8 j 1g @16,2 -11 @1b,4 j @5,2 \
1g @1b,5 @n,2 j 1g @13,2 -10 @18,4 @k,4 @18,5 @k,2 6 1c m 1d n @4j,3 @35w,3 @4r,a n @4m,3 -c @12u,2 @h,3 @3r,3 v 1d o @5n,7 f @6g,4 @12k,2 @8,2 o @o,2 -d \
@o,2 @5,2 -i @12q,2 m 1g n @8,2 -13 @d,7 @b,3 @4x,7 v 1g @10,3 -1e @7,2 @59,5 @b,3 @n,2 @y,6 1c m j 1d @2rh,2 -2w @3k,2 @5,2 @3p,3 1d @2rm,7 @5k,5 @2rb,2 \
@5k,3 @5,2 @5k,4 @2rb,2 -e @2rg,4 @n,3 m j 1g @16,2 -13 @12k,2 @5,2 i @11z,2 1g @1b,5 @5k,4 @13,2 -10 @f,1 d @2,1 j 1g @c,1 -1 @2,1 w 5 6 1h 8 1i @8y,3 \
-3v @3e,4 @2r,3 @99,4 @32,7 1i @8y,3 @3p,5 @c,3 @99,5 @b,6 8 1j @10,3 -12 @8,1 w @5,2 -j @5,2 @b,3 -d @b,7 1j @10,3 -1f @c,7 @b,3 @n,2 x @5,2 -k @5,2 1h \
8 j 1i @34,1 -2y @32,1 w 1i @32,4 j 1i @9,1 -11 @2,1 x @b,2 -2 @2,1 x 8 j 1j @a,1 -p @c,2 1j -sq4op -1 @2,1 x @b,3 -12 @b,7 6 1h m 1i @7d,3 -4n @31,6 w \
@b,3 @2o,8 1i @7d,3 @2o,5 @3o,3 @8z,4 @b,6 w m 1j @10,3 -14 @10,6 x @1b,a x 1j @10,3 -1g @1n,7 @1b,5 @3z,5 y 1h m @3o,3 -2z @3z,5 @3c,3 @3z,4 w 1i @3c,3 \
y m @3o,3 -r @2,1 y @3o,4 y @b,3 -13 @3z,6 y 1b 5 w @iz,4 @l6,2 -7t @2ib,6 u @b,3 @2iz,2 @mk,3 @lm,2 @it,3 @2ib,a @b,3 @s1,5 @n,3 @ik,3 @8,2 -11 @d,7 \
@1b,4 @mx,6 @ik,3 @7,2 -1e @c,7 @1b,5 @nk,6 1c 8 y 1d @nh,1 -33 @2,1 x 1d @rb,5 @b,2 @mf,3 @b,2 @2n4,2 y 8 y 1g @a,1 -o @c,2 1g @n,3 y @b,3 -11 @2,1 y \
@b,2 -4 @n2,1 z w @he,4 @1l,2 -4j @vq,7 @b,3 @3c,7 @h5,3 @vd,7 @c,3 @b,3 @qv,7 u @gz,3 @wo,4 @31,6 @b,3 @rj,8 1g @10,3 @3z,5 -i @5,1 w @1b,a @gz,3 y 1d \
@2z,1 -33 @3o,4 @3c,4 @b,2 -10 @b,5 @3c,1 y m @3o,3 -p @3o,3 @a,1 @3o,3 @3z,7 @9,1 @n,3 5 w @fz,4 @1m,2 -3z @1r,7 @6o,8 @2d,3 1i @6d,3 -1g @n,7 @6o,8 \
@n,3 @fz,3 @40,4 w @d,5 @b,3 @3d,2 x @5,2 -j @5,2 1j @10,3 -1h @n,4 @c,3 c x -sq52z @n,2 w @5,2 @y,3 1h 8 y 1i @30,1 -35 @32,2 1i @32,3 z @b,3 -12 @b,7 8 \
y @3z,2 @6,1 w @5,2 @3z,2 w w @fn,4 @1k,2 -3s @2p,7 @6c,5 @2n,6 1i @61,3 @3n,2 @c,6 @6c,5 @2c,6 @fn,3 @d,2 @z6,2 x @d,2 @30,3 n @6,2 @yj,2 @b,5 y 1j o \
@7,2 -1i @n,7 @b,3 -d -sq5h9 y @5,2 -k @5,2 1h m @3c,3 -36 @3c,2 @3b,2 @8,3 -3 @2,1 z @8,2 m @3c,2 9 @yc,3 @3h,3 x 3 1b 10 6 1c 11 1d 12 b 1e @gu,1 -aw \
@rh,4 @8,3 @rp,3 @1u9,2 12 @r1,a 1d 13 @7,2 -1d @n1,7 @b,3 @i2,2 @b,6 11 1g @10,3 -13 @d,7 @b,3 @ko,8 1g @10,3 @on,2 @ko,6 @1b,5 @n,6 1c 11 j 1d @22q,2 \
-2x @r1,2 @5,2 @rp,4 @22q,2 @rp,3 @5,2 @sc,5 @22k,2 -1d @n,2 13 @j6,1 @ro,3 @b,2 @22p,9 11 j 1g 12 @h,1 -14 @rs,7 @kr,3 1g @kr,4 1g @9,1 0 @2,1 w 6 1c 14 \
1d 15 @2c,2 -4i @3f,7 @b,3 @43,7 w 1d 16 @3f,a @b,3 @n,8 14 1g @10,3 -15 @3s,7 @1b,5 @4q,7 @1b,a w @b,3 -e @oq,7 1c 14 j 1d 15 @30,1 @s3,2 e @5,2 @43,4 \
@1yg,5 @3a,1 j j 1d @1y5,2 @vr,2 e @j,2 @8,2 @40,3 @h,3 14 @43,3 -s @o7,2 @43,2 @4e,8 @b,6 10 6 1h 11 1i @7j,3 -42 @2t,7 @7u,a x 1i @7j,3 @v6,8 @7u,a x \
11 1j @10,3 @4f,2 @rk,3 @d,3 12 b -uipmb @3s,2 x @5,2 @rv,3 1j @10,3 -1h @c,4 @n,3 13 @n,a 1h 11 @si,5 x @s7,4 @si,4 @vu,3 @si,5 11 @si,6 @b,2 @8,3 -6 \
@8,3 0 6 1h 14 1i @6m,3 -3u @2i,7 @b,3 @1v,8 1i @6m,3 @v0,2 @c,5 x 16 @2i,7 @y,3 14 1j 15 @8,2 -16 @v,2 @10,5 @b,3 -f -uiq0l @b,4 @5,2 1j @10,3 -1h @c,4 \
-l @5,1 z @b,3 @n,8 1h 14 @3i,3 -30 @3i,4 @b9,2 @3t,9 @b,2 y 14 j @9,1 -t @w5,3 -uiqev -5 @vz,3 10 @e0,3 1d @1n2,3 -70 @1i8,7 @1ou,4 @no,7 1d @1nd,8 @c,3 \
@1nd,a w @gn,3 @8,2 -15 @l1,7 @b,3 @kd,2 @b,6 1g @10,3 -1f @c,7 @b,3 @l0,7 x 1c 11 @rp,3 -34 @rp,3 @r2,4 @s0,5 y @b,5 11 @rp,3 @1j1,2 @rp,5 @s0,b @vz,3 \
@fw,3 @1q,2 -4o @21,7 @b,3 @2o,8 1d @1lw,3 @yn,7 @1m7,6 @oc,3 @3z,3 @fw,3 @d,2 -16 @op,6 x 15 @oc,4 @b,6 1g 16 @7,2 @pn,4 @c,4 @b,3 -e @o7,1 @3z,3 -i \
@5,2 1c 14 @3o,3 @rz,2 @3z,3 @1m2,2 @vz,8 @b,3 z 14 @3o,3 -s @or,3 -2 @8,3 @oz,2 @p7,2 -2 10 w @fb,4 @2j,2 -37 @r8,7 12 @tv,4 @5v,6 1i 13 @7,2 @ui,2 @c,6 \
@b,3 @qv,2 @b,4 @qv,2 @fb,3 @8,2 -16 @d,7 12 -sq531 -d @2,1 e 1j @u,3 -l @c,2 @9,1 -j 13 @3,1 k @2,1 f 1h 11 @r5,2 -29 @ur,6 x 11 y -sq5vj @rl,4 @5,1 -4 \
-sq69t y w @ee,4 @14,2 -3y @4h,7 @5f,4 @1w,7 1i @54,3 -1i @n,7 @5f,5 @22,3 @eb,3 @5,1 -9 @24,2 @5,2 @29,3 1j 16 @4,1 -l @6,2 @a,2 1h 14 @21,2 -1u @26,7 \
@b,3 7 @6,1 z @5,2 -5 @5,2 1 2 1k 4 5 1l @49o,4 1m -nccar -hs -nccp1 r @5,2 -d @5,1 q @b,3 -8 @6,2 @b,4 r 9 c @7,2 -18 @c,7 @b,3 -9 @y,6 @49o,4 @8,2 -11 \
@d,7 @b,3 @o,2 s @5,2 -e @b,2 g @10,3 -19 @n,4 @c,2 s @b,3 -a @n,6 s 7 8 1n 9 -ncd3b -33 @2,1 w 9 -ncdhl -6 @2,1 x @b,3 -v @b,7 8 1n g @a,1 -n @2,1 x g \
@n,5 @b,2 -w @b,7 1l @48c,4 @1l,2 -46 @2o,7 @b,3 @21,2 @b,6 9 o @2o,7 @c,3 @b,3 @3z,8 m g @10,3 @3z,2 @31,6 n 1m -p4yf7 @3c,4 @5,1 @b,3 g o @7,2 -1a @c,7 \
@b,3 @n,6 -p4yth s 7 m @3o,3 -34 @31,2 @3z,d -5 @2,1 w m @3z,8 @c,2 @3z,4 -x @b,6 y 5 1l @45r,4 @2k,2 -3s @2p,7 a @1x,2 @6o,4 @5,1 -f @5,1 t q c @7,2 -1b \
@2p,7 @b,3 @2p,2 t @n,3 @2p,1 @45r,4 @8,2 @40,4 @d,4 @1b,4 @38,2 @b,5 t @10,3 -1c @7,2 @c,5 @1b,4 @6,1 u @5,2 -g @5,2 p 8 1n q @30,1 -36 @32,2 q @40,3 y \
@b,3 @3d,3 @b,2 @3d,3 8 1n t @a,1 -o -p4z7r y t @c,4 1n t @9,1 -y @b,7 1l @450,4 @1l,2 -4f @31,7 @6o,4 @2c,7 q @6d,3 @2o,8 @6o,4 @b,7 m @10,4 -12 @d,7 \
@1b,5 @3c,6 @10,4 -1d @c,7 @1b,a u p m @3o,3 -37 @31,1 @3o,6 @3z,4 @b,7 m @3o,3 @3z,6 -p4zm1 z @b,3 -z @b,3 @9,1 -4 @2,1 y 4 5 1o @fz,4 1p -ljrrf -86 \
-ljs5p r @5,2 -c @5,1 q @b,3 -8 @b,4 -d @5,2 9 c @7,2 -19 @i,2 @n,5 c 1p -ncdvv @n,4 @5,1 @b,2 @fz,4 @8,2 -11 @d,4 @10,3 @b,3 -7 @b,5 -ncea5 r g @10,3 \
-1a @c,7 @1b,4 @6,1 s @5,2 -e @5,2 7 8 1q 9 -ljsjz -39 @2,1 x 9 -ljsy9 -7 @2,1 y @b,3 -v @b,7 8 1q g @a,1 -m @2,1 y @b,2 @8,3 2 -nceof @8,3 1o @ft,4 \
@1f,2 -3b @2i,7 @b,3 @36,5 @26,2 s 9 o @2i,a @b,3 @2i,2 @n,6 m g @10,3 -12 @2v,4 @o,3 @1b,4 @36,7 g @10,3 -1b @n,6 s @b,3 -9 @b,7 7 m @3i,3 -3a @3t,b \
@39,2 @b,5 m 1q g @a,1 -n @2,1 z -ncf2p @3t,3 @6,1 @3t,3 @8,1 -6 5 1o @fn,4 @1g,2 -2v @28,7 @b,3 @2j,5 @1w,3 @7c,4 -1c @n,7 @6c,a @fn,4 @7n,3 @d,7 @b,3 \
@37,2 t @b,5 t @10,3 -1e @c,7 @b,3 @n,2 u -ncdvx -f p 8 1q @2t,1 -2j @2t,1 r @5,2 2 @5,1 s @b,3 d @6,2 @5,2 1 @5,1 t 1o @ew,4 @z,2 -3i @1x,7 @b,3 @1x,8 q \
@5g,3 -1d @c,7 @b,3 -a @1x,2 @5,2 -f @5,2 m @10,4 -13 @o,4 @d,3 n @2g,1 -9 @2,1 f @u,4 -l @u,7 o @f,1 -a -p500d f p m @2z,4 @2o,6 @b,3 c @6,1 u @5,2 0 \
@5,2 1k 4 10 1l @3df,4 @ls,2 -ad @lx,7 @b,2 @om,9 9 13 @om,a @b,3 @om,8 @3c3,3 @hy,3 @d,7 @1b,4 @i9,7 g @10,3 -1b @m9,4 @n,2 t @b,3 -b @n,4 @b,3 7 11 \
@pm,3 -35 @pm,6 @px,3 13 @py,3 e @2,1 i @e,5 @q,2 @pp,2 -o @pp,7 @q0,4 @io,2 @b,5 1l @396,4 @1o,2 -4a @2r,7 @b,3 @24,7 s 9 16 @42,3 @2r,7 @b,3 @n,5 @3e,3 \
@37u,3 @8,2 -13 @o,7 @1b,8 @ld,3 g @10,3 @nb,5 @1b,d u 7 14 1n 9 15 @43,3 e @5,2 i @2,1 f @3u,2 -j @48,4 16 @xi,3 e 16 @3m,1 i @2,1 @h,6 @z,2 g @a,1 -p \
@40,4 @m1,3 @b,3 @4b,4 @mc,4 10 1l @34l,4 @1y,2 -3y @31,7 @b,3 @2e,2 @op,3 @qc,4 @6s,3 @qc,7 u @73,5 @pc,6 @349,3 @4c,4 @o,6 @1b,a u @83,4 -1e @c,7 @1b,5 \
v @1b,5 p 11 1n q @30,1 -38 @pe,2 @q1,3 @pp,3 @b,2 @to,2 x q @3d,4 @n,2 @q1,2 @40,2 z @q1,2 @qc,d z 1l @33f,4 @1l,2 -4j @2o,7 @70,5 @3c,5 v q @6p,3 @t0,7 \
v @b,3 -c @2z,7 @333,3 @8,2 -15 @31,6 v @b,3 @o,2 @b,6 @80,4 @3z,2 @c,3 -h @1b,4 -qxkjn @3z,4 @5,1 @b,2 w p 14 @3o,3 -39 @3z,3 @3o,4 @3z,5 @b,6 @n,2 \
@3o,2 -q @3z,2 @b,2 @8,3 -1 @8,4 4 10 1o @g8,4 @hd,2 -7c @pe,7 @b,3 @oe,8 9 13 @p1,a @b,3 @ja,2 @b,6 @g8,3 @ja,7 @jy,3 @b,3 @o,2 @b,6 g @10,3 @nt,5 @10,2 \
t @1b,5 @n,6 7 11 1q 9 @j7,1 -3b @q1,7 @b,3 -w @q0,2 @b,3 @jn,1 z @n,2 @q4,2 -o @qc,9 @8,2 -6 1o @fz,4 @1f,2 -3f @n3,7 @b,3 @36,7 t 9 16 @2i,4 @27,6 @b,3 \
@2i,8 @fz,3 @8,2 -14 @d,7 @1b,5 @b,5 @fz,3 @oe,9 u @b,3 -b @nk,7 7 14 @3i,3 -3c @3t,3 @2z,2 @2,1 @3t,8 @b,4 @n,2 @3t,6 -6 @8,3 1 @2,1 10 @8,2 10 1o @fh,4 \
@1g,2 -32 @1l,7 @6c,5 @b,6 q @61,3 @su,2 @c,6 @6c,5 @b,6 @fh,3 @3u,4 @1b,7 @qe,1 @qg,2 g t 13 @4,1 -l @qm,2 @5,2 l @qr,3 11 @qb,2 -2k @qm,2 @qr,4 u @b,3 \
b @qr,4 @b,3 1o @eb,4 @1d,2 -3n @1i,4 @4p,3 @b,2 -p500b @4p,2 v @5,2 @2t,4 16 @7,2 @2t,4 @c,3 v @b,3 @n,3 @1x,1 -g @e8,3 @2f,3 f @5,2 k @2k,3 16 @2k,3 g \
@5,2",
  "@b,3 p 14 @24,2 -2l @29,6 v @b,2 -p50sv a @6,2 @5,2 @b,3 2 1k 1b 5 1l @2wi,4 @ew,2 -9q @oc,7 @1dy,5 @ha,6 1d @1dn,3 @fo,2 @c,6 @1dy,b 8 1g @10,3 @1ba,2 \
@d,6 @b,3 @o,2 @gn,6 1g @10,3 -1f @ia,7 @1b,5 @n,6 1c 8 1n 1d @gz,4 1d @ky,5 @b,2 -10 @gf,2 1d @km,4 8 1n @1b9,2 @6,1 v @5,2 -2 @5,2 1l @2w6,4 @19,2 -3o \
@2c,7 @1dm,a v 1d @1db,3 @2c,2 @mz,6 @b,3 @na,7 @3d5,4 @8,2 -14 @d,7 @b,3 @jz,8 1g @10,3 -1g @c,7 o @km,4 w @5,2 -i @5,2 1c m @3c,3 -3a @jr,3 -5 @8,3 \
@jz,5 m @3c,2 a @3h,4 -1 @5,2 5 1l @2vo,4 @1k,2 -32 @4w,6 w @b,3 @1k,5 @57,3 1i @5j,3 -1h @c,7 c -qxkjp -a @2,1 e 8 1j a @5,1 -7 @7,2 @2,1 m 1j @f,2 @8,5 \
1h @5i,3 -22 @1w,1 w @5i,5 8 1n -qxlc7 c @6,1 x @5,2 -3 @5,2 1l @2uc,4 @1j,2 -3x @1o,2 @z,1 -h n @3,1 l @16,2 1i o @4,1 -l @2,1 f @5,2 @b,2 f m 1j @4,1 -8 \
@2,1 10 @5,2 @1s,2 11 1h @3r,3 @1q,4 @1f,1 @1q,2 w m @1q,3 -qxlqh @1q,4 @5,2 1b 5 1o @b8,4 -ncdvx -7q @160,2 @5,2 l @5,2 1d c @4,1 -l @2,1 e @5,2 @f8,3 \
@ak,3 @7,1 -8 @7,2 @fj,2 1g @3,1 -7 @2,1 11 1c @191,3 -27 @162,7 @b,3 e @b,6 v 1o @9b,4 @13,1 -3r @13,2 n @gn,4 1d o @gy,4 @a,2 m @1f,2 6 @1f,2 @5,2 -6 \
@2,1 10 1c @17m,3 -26 @19,7 m @eh,2 @1aw,2 @em,3 @b,2 w 5 1o @7e,3 @u,1 -34 @11,2 @5,2 @2l,3 8 1j @4,1 8 @2,1 @is,2 -8 1h 8 @t,2 -16 @t,2 -p50sx -1 8 @3,1 \
1a @2,1 v @z,2 m @u,2 -33 @o,2 @z,4 12 m @3,1 7 @2,1 v 1h m @m,1 -16 @o,2 @2,1 1b 1k 1b 10 1l @2gu,4 @8j,2 -9s @c1,7 @zy,5 @bo,6 1d @zn,3 @co,7 v @b,2 \
@7t,1 @wm,2 @9h,5 @2gu,4 @8,2 @xa,2 @9u,6 @b,3 -b -qxkxx @8h,3 1g @x,3 -l @k,5 @e,2 13 @f,1 -b @8t,2 1c 11 @c7,3 -2f @2,1 10 @cf,3 @c1,4 @e,2 @cc,3 @8l,5 \
x 1l @2g0,4 @15,2 -3t @27,7 @b,3 @2i,6 @1l,2 1d @yt,3 @ei,2 @c,6 @b,3 -c @6,2 @b,5 @2g0,3 @8,2 -16 @2u,4 15 @3,1 k @b0,2 1g 16 @4,1 -k @6,2 @5,2 @b,2 g 1c \
14 @2f,2 -2g @2f,4 @2q,2 w @b,2 @6,1 9 @b0,4 -2 @5,2 10 1l @2ex,4 @v,1 -39 @dp,3 l 1i @3y,2 -6 @1a,2 @8,2 11 @cd,2 7 @cd,2 @ci,6 11 @12,2 -22 @c7,6 @14z,3 \
@6,1 a @6,2 -qxlc9 -3 1l @2df,3 @q,1 -33 @df,2 @5,2 @1a,2 11 14 @13,2 6 @18,4 -6 -sq6o5 11 @n,2 @18,4 y @2f,4 y 14 @13,1 a @2,1 v 1b 10 1o @8h,4 @8z,1 -6y \
@bj,4 1d @3,1 -5 @bd,2 @bj,3 @bo,7 11 @q,2 @af,2 @d8,2 @bd,6 @b,3 c -p5175 @aq,2 0 1o @6n,3 @q,1 -2z @13,2 @18,4 11 14 @13,2 5 @ar,2 @18,4 12 @n,2 @x,2 \
-28 @x,2 @18,3 @5,1 x 14 @13,1 b @2,1 x 10 1o @52,3 @o,1 -2e @cf,3 -7 11 -qxm4t 1a @2,1 @2kd,3 @k,1 -17 @m,2 @bo,2 @n,2 14 @d,1 -2b @f,2 @j,2 1h @c,1 -a \
-qxmxd 29"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block049
