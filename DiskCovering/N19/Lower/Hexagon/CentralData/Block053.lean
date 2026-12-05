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

/-! Deterministic central-range partition subtree with 3021 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block053
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (1 / 4), (267857142857 / 500000000000)], ![(6023 / 6400), (5 / 16), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9267, String.intercalate " " [
  "1w 1 9 w 2 76epz5rz cre66i9s 0 93z 9vk 1 h 1s 2 vj5iyvt 1lf9rta8 0 pz sg 1 x 3k 2 1du3gt55 2jvmu3nk 0 zvz 13i8 1 1t 74 2 6vn3w71b @r,1 2 p2l2sft \
19xtf1ts 1 1v 74 0 1099 13i8 2 73bz3gf7 @c,2 71slnlqt @3,2 74vcjb3l @3,2 w7dnnjz @13,1 1 z 3k 1 1x 74 1 1z 74 0 iel jr4 0 10mj 13i8 0 7ed 7wg 2 3oa3va8r \
6dp3394w 2 q5chhih @16,1 2 1sziur43 36ujjmkg 0 1zlb 270g 2 78ps4xsj @29,2 1zyl 270g 0 20bv @3,2 20p5 @c,2 wvlsc85 @19,1 2 7a95ksgx @1f,2 7bsj0n5b @i,2 \
em3 fsw 0 21fp @i,2 21sz @3,2 2269 @l,2 7fmym9u9 @i,2 7e3l6f5v @3,1 1 3l e8 2 qoq6u1t @2l,2 3n e8 1 3p e8 1 3r e8 2 7h6c24in @l,2 xjtx0wb @19,2 3qz0e0xf \
@20,1 1 3t e8 1 3v e8 1 3x e8 1 3z e8 1 j 1s 1 11 3k 1 21 74 1 23 74 1 13 3k 1 25 74 1 27 74 1 41 e8 1 43 e8 1 45 e8 1 47 e8 1 49 e8 1 4b e8 1 4d e8 1 4f \
e8 0 1 2 3 4 5 6 7 8 9 a -su6fu 122 -su6mz s @5,2 -h @5,2 @b,3 -f @b,6 t 8 9 b -sss9o -8 -sssgt s @5,2 -h @5,1 t @b,3 -f @b,7 7 8 c @v,2 -2r @v,2 @1b,5 \
@b,3 -g @b,6 t 8 c b -su6u4 @1b,4 @5,1 -g @5,2 @b,3 @1b,4 @5,1 @1b,3 6 7 d @2c,3 -2o @11,4 -i @5,2 9 a -uldzu -g -ule6z t @5,2 -h @5,2 d @2n,5 t @11,5 9 \
b -ujzto -g -uk00t t b -ulee4 -h @5,2 7 d @2c,3 -2s @1b,7 c @1b,b @2c,3 -7 @1b,4 -i -su719 t c @16,2 -f @1b,4 -i -ulel9 u e 5 6 8 9 f -sssny -2b -srean s \
@5,2 -g -sssv3 s @b,3 -f @6,1 t @5,2 -h @5,2 8 c @7,2 -16 @i,2 @n,5 @b,3 @n,8 6 d @10,3 -13 @d,7 9 f -uk07y -g -uk0f3 u @5,2 -i @5,2 d @10,3 -17 @n,4 -i \
@5,1 u c @n,a 5 6 g 8 9 -srehs -2d @2,1 c @5,2 d @2,2 8 9 -sreoy -a @2,1 c @5,2 e h -sreox c -srew2 f g 8 c @j,1 -1l -sst28 c c @3,1 e @5,2 8 c @q,2 @l,2 \
d @l,1 e c @6,2 -1 @r,2 @5,2 -2 @b,2 6 g d @1i,2 -1i @1i,2 9 -uim1s e @2,1 c d 9 @k,2 -a @p,7 9 h -uim8x 0 -uimg2 e @5,2 -2 @5,1 f g d @1r,2 -1m @1w,3 \
-uk0m8 e @2,1 c d @1o,3 -9 @u,2 @z,4 f c @u,2 -1 @u,2 @z,4 e 4 5 i 7 8 j @7k,2 -7u @a1,7 @b,3 @6,3 a -svl0a @ac,4 j @ac,3 @7k,2 @90,3 @5,2 @b,3 -g @b,7 7 \
8 k @v,2 @90,4 @10,2 -svl7f t @b,3 @bn,4 @5,1 -i @b,2 8 k @90,3 @10,7 @b,3 @1b,8 i 7 d @2c,3 -2q @11,5 @2n,4 -umska @ac,4 @5,1 @ac,4 @2c,3 @1c,8 j @a7,2 \
-g @a7,2 @ac,4 t 7 d @2c,3 -2t @2c,6 u k @16,3 -umsrf u @5,2 -i @5,2 d @2n,8 @bn,2 u k @1b,4 @bn,8 i 8 j @9k,2 -2a @b0,6 t @b,3 @6,3 @bn,6 k f -su78e \
@bn,2 t @5,2 @c,3 @b,3 @n,4 @b,3 u i d @10,3 -15 @8,2 @d,2 @b0,3 j @b0,6 -ulese @bn,4 @10,3 @bn,4 @1b,6 @i,1 @n,6 -ulezj u 5 i g 8 j @8z,1 -2d @91,2 @5,2 \
@ax,4 j @91,6 -sst9d @91,3 @b,3 @b0,4 @b,1 -3 @bw,4 k @s,1 @bw,3 @5,2 @z,4 k @j,2 -9 -sstgi @z,4 @5,1 f @b,3 -1 @b,7 i g d @1u,2 -1j @1z,3 @b0,3 d d j \
@k,2 @bz,4 @1z,6 -uk0td @b0,4 @5,1 -3 -uk10i f g d @1u,2 @bz,3 k @bz,5 @1z,5 @z,4 @1z,4 @z,2 @u,2 @z,5 3 4 l 6 7 m @kp,3 -7s @je,4 -i @5,1 u @l0,8 @b,3 m \
@kp,3 -8 @je,1 @92,4 @5,2 9 @82,3 @jp,5 @b,2 7 m @kp,3 -2u @10,7 @b,3 @aj,2 u @1b,6 @kp,3 -7 @kp,7 @b,3 @ao,7 u 6 7 n @2c,3 -2s @11,7 9 a -wclju -h \
-wclqz v @5,2 -j @5,1 u n @2c,3 @1c,2 @2n,8 -wcly4 -g -wb7kt u @5,2 -j @5,1 v 7 n @2c,3 -2x @1b,3 @bp,2 @2n,4 @1b,5 -we04a @1b,4 @2n,4 @27,1 v @5,2 -j \
@5,2 c @16,2 -h -wcm59 v @1b,3 @5,1 u e l 6 m @m1,3 -2b @le,7 @mc,b m @m1,3 -18 @c,7 @mc,b 6 n @10,3 -14 @1b,9 -wb7ry -g -wb7z3 v @5,2 -j @5,2 n @10,3 \
-19 @1b,9 @n,9 l 6 g m @lv,2 -2e @lv,2 @5,2 f @92,2 m @lp,3 -9 @lp,7 @b,3 @l1,7 f g m @lv,2 -1o @u,2 @5,2 @z,4 @lp,3 @z,2 @o,3 -3 @5,2 @b,3 @mz,2 @b,6 6 \
g n @1u,2 -1j @v,2 9 -wb868 f @2,1 c n 9 -uim8y -8 @2,1 c @5,2 f @5,2 g n @1i,2 -19 @1n,3 @n,5 @1n,a g c @r,1 -1 -wb8de d 4 l i 7 m @kj,3 -7q @kj,4 @7j,3 \
@b,3 @a6,4 @b,4 m @kj,3 @7j,2 @9v,6 @b,3 -h @7u,6 u 7 m @kj,3 -2v @kj,4 -j @5,2 @ku,5 v @b,5 m @kj,3 -6 @1b,7 @b,3 @1b,2 @b,6 i 7 n @2c,3 -2t @2c,5 @11,2 \
j @a1,2 @a6,6 -we0bf u n @2c,3 @1c,8 j @bh,3 @a1,2 @a6,4 v 7 n @2c,3 -2y @2c,6 v k @16,2 -i @16,1 @1b,5 v n @2n,8 @bh,3 k @bh,6 -we0ik @1b,3 e l i m \
@lv,3 @bh,4 @lv,4 @m6,b m @lv,3 @bh,4 @lv,4 @m6,a v i n j @8,2 -15 @10,6 v j f -wcmce -h @au,3 @5,1 @bh,4 @10,3 -19 @v,2 @5,2 -j @5,2 k @n,3 -wcmjj @n,4 \
@5,1 w l i g m @ld,2 -2e @8v,2 @li,5 m @l7,3 @8v,4 @k8,4 @b,3 @ai,4 @li,5 m @ld,2 @bh,2 d @li,5 m @l7,3 -8 @l7,7 k -uk0te 0 @2,1 c i g n @1o,2 -15 @1t,3 \
@ao,5 j @h,1 -8 @j,2 j @ag,1 f @ai,2 g n @1c,2 -1a @n,2 k @n,5 @16,2 @n,3 k @n,4 o 2 3 p @150,4 q r -srf37 -6u @2,1 d s -sq0pw f -sq0x1 f @b,3 -v @2,1 e \
@b,4 e 9 q t @a,1 -s @n,6 e @b,3 -u @b,4 g @b,2 8 c @10,3 -1l @d,3 -srfac @1b,8 @b,3 g -srfhh e c @10,3 -t @1n,3 @n,5 @b,2 @n,8 6 d 9 q u @c,1 -1i @2c,6 \
f @b,3 @p,6 @2n,4 v -uimn7 -t @2,1 e s -uimuc @n,4 @b,2 -w @b,4 g -uin1h e d c @10,3 -1m @1p,6 @1b,4 -w @2b,4 @2n,5 @1b,4 d @10,4 @1b,b f 5 6 w 8 9 x \
-sq146 -2x -sq1bb e @5,2 -2 @5,2 @b,3 1 @b,6 f 8 9 y -sq1ig -q -sq1pl e @5,2 -1 @5,2 @b,3 0 @6,1 f @5,2 -2 @b,2 w 8 c @v,2 -1l @10,7 @b,3 0 @b,4 -1 @5,2 \
8 c @1b,4 @10,5 f @b,3 @1b,2 @1m,6 6 w d @2c,3 -1i @17,2 @2n,g d @2n,5 @2c,6 @b,3 1 @1c,7 w d @2c,3 -1n @1b,6 f c x -uin8m @2n,2 f @5,2 -3 -uinfr f d \
@2n,g @b,6 p @140,4 @91,3 -4r @9c,5 @6p,3 @9c,a j @9c,5 @7c,7 @9c,a 8 k @an,8 @d,3 q r -sstnn -v @2,1 @z,6 k @bn,7 @c,1 h @n,3 t @n,9 i d j @91,3 -1j \
@9c,h f j @91,3 -u @9c,i d k @10,3 -1n @20,8 u @1y,1 -w @2,1 @1b,6 k @1b,4 -uk17n @1b,3 h @1b,4 @9,1 -x @2,1 @1b,3 @b,3 5 i w 8 j x -srfom -2y @6e,3 @5,1 \
-2 -srfvr e @b,3 @6p,4 @b,3 f 8 j @an,a @b,3 @6p,8 w 8 k @v,2 -1m @16,2 @5,2 -1 @5,2 @b,3 0 @16,2 @1b,6 k y -srg2w @1b,4 @5,1 -1 -srga1 e @b,3 @1b,4 @5,1 \
-2 @b,1 f i w d @2c,3 -1j @ac,3 @11,4 j @9c,3 @97,2 @5,2 -2 @9c,3 @2n,5 @2c,6 @2n,7 -uinmw @2n,4 d @2c,3 -1o @2c,7 k @1b,b @2n,5 @2c,6 k @16,2 0 -uinu1 \
@1b,4 @5,2 3 p @12o,4 q z @63,1 -4m @hq,7 @b,3 @7e,8 9 q 10 @81,3 @c,6 @b,3 @n,2 @71,6 m c @10,3 -1o @d,7 @b,3 -x @z,7 c @1b,m 6 n 9 q 11 @c,1 -1j @1c,8 \
@b,2 @1c,7 g 9 q 12 @a,1 -v @c,4 @n,4 @b,2 @n,8 n c @10,3 -1q @o,8 @1b,7 @b,3 c @1b,j @b,3 l 6 w m 9 @6a,2 -2z @h2,4 @6f,3 @b,3 @6q,8 m @io,a f @lb,7 \
@81,5 m @id,3 -1p @10,7 @io,4 @6,1 g @io,5 m @io,7 @10,4 c @6,2 1 @81,7 6 w n @2c,3 -1k @1c,7 @b,3 1 @b,4 @1c,2 g n 9 @w,2 -q @11,4 -3 @5,1 g @b,3 @9d,2 \
g @b,5 w n @2c,3 -1q @10,7 @2n,5 @1m,6 n @2c,3 @1b,2 @10,5 @2n,c p @11u,4 @91,3 -4y @9c,f @b,3 j @91,3 @6p,5 @7p,3 @b,3 @n,2 @an,7 k q z @ho,1 -1o @hq,4 \
@a0,4 @b,2 -w @ic,7 k q 10 @a,1 -v @id,7 @b,3 @io,8 i n j @91,3 -1l @2c,6 g @b,3 -y @2n,9 @9c,9 g q -wb8rn -y @8,2 v @ak,3 k q 11 @1k,1 -1q @1x,8 @b,2 -y \
@b,4 i @2k,4 @x,1 -w -uimud w @5,2 -j -wb8yt w l i w m @hy,3 -2k @5z,7 @i9,b m j @7l,7 @5z,3 @b,3 @7l,9 m @hy,3 @a8,8 @i9,b m @hy,3 @1b,7 g @i9,b i w n \
@2c,3 -1l @b9,6 g @2n,8 @a8,4 @2n,5 @2c,6 @2n,c n @2c,3 -1r @1b,7 @b,3 -1 @6,2 -uin8n -3 n @29,3 -a @x,7 k -uinmx 0 @2,1 d 2 3 13 @15z,4 14 r 15 -sq1wr \
-77 @2,1 7 @5,2 7 @2,2 16 -sq2b0 8 -qxgdp e 14 r 17 @a,1 -u @c,2 @5,2 @h,2 6 @h,2 9 -sq2i5 e 9 14 t @u,2 -s @d,2 @5,2 8 @i,7 14 t @z,4 6 @5,2 @h,8 8 c 14 \
r 18 @c,1 -1m @e,2 @5,2 @10,9 r 19 @10,4 @5,2 @h,8 c 14 t @u,2 @1z,3 @z,b t @z,f 6 d 9 14 u @c,1 -1i @2,1 e @e,2 f @e,1 f 14 u @2p,2 -v @q,2 @u,2 @e,5 9 \
14 v @a,1 -t @q,4 g @1l,3 @b,2 @p,2 @b,6 d c 14 u @2a,2 -1n @13,9 14 u @27,2 @1h,3 @2c,9 f c @1k,l f 5 6 1a 8 9 1b -qxgku -33 -qxgrz e @5,2 -1 @5,2 9 1b \
-sq2pa 1 @6,1 f @5,2 -1 -sq2wf e 8 9 1c -qxgz4 -s -qxh69 f @5,2 -1 @5,1 e @b,3 1 @b,4 -2 @5,2 1a 8 c @v,2 -1n @10,4 -2 @10,1 f @b,3 1 @16,2 @1b,6 c @v,2 \
-r @16,2 @1b,4 f c 1c -sq33k @1b,2 e @5,2 @b,3 6 1a d @2c,3 -1j @17,2 @1c,5 @2n,4 @b,7 d 9 @w,2 @2n,4 @5,1 @2c,3 @b,3 1 -sq3ap @b,3 -1 @5,1 e 1a d @2c,3 \
-1o @10,4 @2c,3 @2n,5 @b,6 d @2c,3 -r @v,2 @10,4 @2n,5 @1b,4 -2 @5,2 13 @17n,4 14 r 1d @5q,1 -4v @6f,2 @5,2 @ac,a 1e @9d,4 @5,2 @h,8 j 14 t @u,2 @ac,3 \
@z,9 f 14 t @u,2 @80,3 @z,9 f 8 k 14 r 1f @8x,4 @5,2 @10,9 r 1g @10,3 7 @5,2 @er,6 @h,2 k 14 t @u,2 @91,2 @z,c t @z,c @2y,3 i d j 14 u @2v,2 -1j @30,d u \
@30,f j 14 v @u,2 @20,3 @bw,4 @as,3 14 v @r,2 -w @1u,6 @e,3 d k 14 u @2p,2 -1o @2u,6 @2d,5 @1t,3 @2p,2 @x,3 @2u,9 @3t,3 v @u,2 @il,3 @5,2 @i,7 g 14 v \
@u,2 -x @c,2 -uio17 @2a,6 5 i 1a 8 j @8o,2 -33 @bg,7 @b,3 @af,8 8 j @94,3 @bg,7 @b,3 0 @af,6 @d2,3 k @af,a @b,3 @1b,9 k @af,a @b,3 @1b,8 i 1a d @2c,3 -1k \
@11,7 @2n,b d @2n,4 @1c,7 @b,3 @br,8 1a d @2n,8 @10,3 @2n,b d @2n,5 @10,6 @b,3 @ed,7 f 3 13 @1a2,4 14 z @5s,1 -4p @lf,8 @b,2 @74,2 f @lc,7 10 @8r,3 @c,6 \
@b,3 @n,2 @js,6 m c @10,3 -1p @o,8 @1b,9 g c @10,3 @89,2 @10,5 g @b,3 -x @81,1 @b,3 h @y,2 6 n 9 14 11 @e,1 -1k @p,8 @b,2 @p,5 @b,3 9 14 12 @a,1 -u @2,1 \
@1o,3 @bc,4 @b,2 @n,2 f 16 -uiofg @b,3 n c 14 11 @b,1 -1q @1p,7 @b,3 @1b,4 @o,1 @b,3 c @1b,7 @10,3 g @b,3 -y @b,5 -uioml g l 6 1a m @ks,3 -35 @l3,f @9o,2 \
f m @l3,4 @6q,7 @l3,5 g @81,6 m @ks,3 -1q @10,7 @l3,8 @1m,3 m @ks,3 @1b,2 @10,6 @l3,5 @b,6 6 1a n @2c,3 @ao,8 @b,3 2 @b,6 g n @2c,3 -t @11,7 @b,3 2 @2y,6 \
g 1a n @2c,3 -1s @v,2 @qd,a @b,6 n @2n,c -sq33l 2 @2,1 d 13 @19w,4 @8v,3 -4o @8v,4 @77,4 @96,3 @7u,6 @j9,3 10 @7u,a @b,2 @7u,4 @ah,5 k 14 z @b,1 -1p \
@8u,7 @b,3 @7u,8 k @10,3 -v @7u,8 @1b,4 @n,4 @7u,1 @19w,4 @8v,3 -1l @p,8 @b,2 @8j,8 j @8v,3 @1c,5 @11,3 @96,6 -uiofh h n k @x,3 -1c @l,8 @ae,8 @18,2 k 14 \
@17,2 @u,1 v @5,2 -i @5,1 w l i 1a m @hs,3 -2q @74,7 @b,3 0 @64,7 m @hs,3 @64,8 @i3,5 @a2,8 @hs,3 @a2,5 @1b,3 @b,3 @1b,7 g m @hs,3 @bd,7 g @i3,8 @b,3 i \
1a n @2c,3 -1m @2c,7 j 1b -uiotq @8r,3 -uiotr -2 n @29,3 -d @29,6 g j @8m,1 1 @8o,2 1a n k @r,2 -1c @12,3 @5,1 -2 -uip0v g k @x,1 0 @2,1 e n @1x,3 -c \
@28,8 @z,2 -uip81 e 1 2 1h 4 5 1i 7 8 1j @3a6,2 -hl @3ci,2 @3ab,5 @b,3 @3d4,3 @5,5 8 1j @3ab,6 -svlek @3bm,3 @b,3 @3cy,4 @b,1 @3am,3 7 8 1k @3bm,3 @10,7 \
@b,3 @6,2 u @1m,5 8 1k @v,2 @1b,6 -svllp t @b,3 @1h,2 u @1b,3 @b,1 u 1i 7 d @2c,3 -2s @11,7 1j @2qy,5 @5,5 d @2n,5 @11,4 @5,2 1j b -umsyk @2s4,4 @5,1 \
@2r3,3 7 d @2c,3 -2u @3y,7 1k @3e9,b @2n,5 @2c,6 1k @1b,4 v @5,2 -j -umt5p v e 5 1i 8 1j @3c6,2 -2b -su7fj @3cb,4 @5,1 u @b,3 @6,3 @5,4 t 8 1k @3cy,3 \
@c,7 @b,3 -g @y,7 1i d @10,3 -15 @o,4 -i @1b,4 -ulese -h @2qg,4 @2rr,3 d @10,3 -18 @1b,6 u 1k @n,4 @2s3,6 5 1i g 8 1j -sst28 -2e @2,1 d @5,2 d @2,2 8 1j \
@3da,a @b,3 @3da,2 @3e9,4 @5,2 g 8 1k -su7mo -1m @2,1 d @5,2 d @2,2 8 1k -sst9e -9 @2,1 c 1k @o,2 e @o,2 @8,1 -2 1i g @1l,3 -16 @1q,3 @2rj,2 -ulf6o c d \
@1q,5 @3d1,6 1j @3d1,9 g g @1l,3 -1o @1q,3 @x,1 @z,4 @1l,3 @z,2 g @2e,5 1k @z,5 -uk0te -2 4 5 1l 7 8 1m -swzkr -7m @2,1 c 1m a -swzkq c @95,3 @5,1 @a6,4 \
1m @7j,3 @a1,2 @a6,4 u @b,3 @ac,3 @b,5 7 8 1n @13,1 -2u @15,2 @5,2 c @2,2 8 1n @j,2 n @j,2 @8i,5 @b,3 @u,3 @b,5 1l 7 d @20,3 @9u,2 @20,6 1m a -uo74q \
@9u,4 @5,1 @30x,3 d @2b,5 v @11,5 1m @b0,3 @9p,2 @5,4 u 7 d 1n @16,2 -2w -swzrv @1b,4 @5,2 1n @16,2 -i -uo7bv v @1b,3 @5,2 d @2c,3 -6 @2c,6 v 1n @1b,7 \
@b5,5 1l 8 1m @b5,4 u f -svlsu @9u,3 @b,3 @b5,4 @b,1 @5,3 8 1n @7,2 @b5,4 @n,2 -svlzz u @b,3 @n,6 @b,2 1l d @10,3 -16 @1b,6 v 1m @ai,6 -umtcu @ai,3 d \
@10,3 @b5,4 @1b,3 v 1n @i,5 @5,3 -umtjz v 5 1l g 8 1m @8e,1 -2e @8g,2 @5,2 @a6,4 1m -su7tu -9 @2,1 d @5,2 d @2,2 g 8 1n @g,1 -17 @i,2 @5,2 @n,2 @6z,3 \
@g,1 -8 @i,2 @5,2 @n,3 1l g @16,3 -16 @j,2 1m @9r,5 @16,2 @o,3 1m -ulfdu e @2,1 c g @16,3 -18 @1b,3 @l,1 d @2,2 @16,3 @n,2 c 1n @n,3 d 1h 4 l 1i 7 m \
@iv,3 -7n @hk,7 @b,3 @hv,5 @81,3 m @iv,3 @38n,4 @6f,2 @hp,2 @j6,a v 7 m @iv,3 @39y,4 @91,4 @b,3 @1h,2 @b,6 m @iv,3 -7 @91,7 @j6,4 @81,7 1i 7 n @2c,3 \
@3dx,7 v 1j @3cl,3 @3ba,4 -k @5,1 w n @2c,3 @3mr,4 @2n,6 -we0ik @3ba,6 -we0pp v 7 n @2c,3 -2z @2n,9 @3cl,5 -wfeoq @3cl,4 @2c,3 -6 @27,1 w @5,2 -k @5,2 1k \
@16,2 -i @16,1 w @5,2 -k @5,2 e l 1i m @k7,3 -2c @3an,7 @ki,8 @b,3 m @k7,3 -18 @k7,7 @ki,5 @n,6 1i n @10,3 -16 @li,6 @1b,3 @3by,8 @2o,3 @3cl,9 w 1k @i,2 \
-i @3cg,2 @n,5 l 1i g m @jy,2 -2e @8l,2 @k3,5 m 1j @3a5,4 @5,2 @iv,2 c g m @jm,2 -19 @n,2 @jr,5 m 1k @n,2 @98,2 @5,2 @9d,3 1i g n @16,2 -16 @j,2 1j \
@3bg,2 -wcmqo c n @1b,6 @3c3,6 @16,2 -1a @n,2 @k,1 f n @13,2 4 @18,3 @k,2 -wcmxu c 4 l 1l 7 m @ia,3 -7x @6m,7 @b,3 @99,6 @ha,2 m @ia,3 @6m,2 @a9,4 @8y,2 \
@il,8 @99,3 7 m @ia,3 -2y @ia,7 @il,b m @ia,3 @1b,2 @10,6 @il,5 w b -uo7j0 @b,3 1l 7 n @2c,3 -2x @2c,7 1m @94,2 @99,6 -wfevv v n @2n,5 @99,3 @11,3 1m \
@99,a 7 n @2c,3 -31 @16,1 w @5,2 -k @5,2 1n @16,4 w @5,2 -k @5,1 x n @2n,5 @2c,3 @ak,3 1n @1b,6 -wff30 @ak,5 1l m 1m @iu,2 @ak,4 @j4,4 @b,3 @6,2 w @5,2 \
@ak,4 @jm,3 @99,4 @jm,4 @jx,4 @6,1 @n,4 @b,2 1l n @10,3 @ak,4 @10,3 w 1m f -we0wu @9x,4 @5,1 -k @5,1 @2o,3 @i,2 -1b @10,6 w 1n @n,3 -we13z @n,4 @5,1 x l \
1l g m @js,2 -2f @9x,2 @jx,4 d m @js,2 -9 @8p,2 @jx,4 d g m @aj,3 q m @jm,2 5 @c,2 @jr,5 1l g n @g,1 -17 @9o,1 r n @u,2 @i,3 @9l,1 e @e,3 -y @e,1 s n \
@d,2 @b,1 r o 2 1h p @110,4 @39n,3 -6j @390,7 @39y,7 -sstus @b,3 1j @39n,5 @37n,6 @b,3 @37y,2 @n,3 @389,2 f 8 1k @10,3 -1n @o,3 @10,2 -ssu1x @1b,4 @o,6 \
@b,2 1k @3ay,7 @c,4 @1b,9 @b,2 @12c,3 @39n,3 -1l @20,8 @39y,4 @20,6 1j @39n,3 @2ra,5 @2sl,4 @39y,4 d s -uk1es @2q9,3 d 1k @10,3 -1o @20,8 @b,2 -x @2y,4 \
@2n,5 @1b,4 @10,4 -uk1lx @1b,4 @2qo,4 @b,4 5 1i w 8 1j @376,2 -2z @37b,7 @b,3 @39y,9 1j @37b,3 @376,2 @37b,5 @b,3 @3a4,2 @b,3 @5,2 e w 8 1k @v,2 -1n \
@10,3 -ssu92 @3b9,3 @b,3 @1b,4 @b,1 @1b,4 1k @1b,a @b,3 0 @b,7 1i w d @2c,3 -1l @2n,9 @39y,a @2n,d @2rp,8 g w d @2c,3 -1p @2c,6 g 1k @2qd,4 f x -uk1t2 \
@1b,4 @2c,3 -p @2n,9 @2t0,9 p @10i,4 @91,3 -4v @6p,8 @9c,a 1m @9c,e @7c,8 8 1n @an,5 @1b,8 -su883 -w @2,1 @b,6 1n @ac,4 @c,1 @10,6 q t @9,1 -x @b,7 \
@11u,3 @91,3 -1m @1p,7 @9c,b 1m @91,3 @329,2 @91,6 @9c,b d 1n q u @1n,1 -1p @1p,6 g @b,3 -y @b,7 1n q v -ulfs3 -x @2,1 @1b,7 @8,1 -y @8,2 w @8,1 f 5 1l w \
8 1m @6h,2 -2y @6m,5 -ssug7 f @b,3 -1 @6,2 @b,5 8 1m @6m,a @b,3 @ak,7 f w 8 1n @v,2 -1o @10,6 g @b,3 @6,3 @1b,6 1n y -ssunc @98,4 @5,1 -1 -ssuuh f @b,3 \
@1b,4 @5,1 -2 @b,1 g 1l w d @2c,3 -1n @11,7 1m @94,2 -1 -uk207 g @5,2 -3 @5,2 d @2c,3 @ak,7 g 1m @94,2 -1 @300,3 -uk27c @99,3 w d @2c,3 -1p @2n,9 @1b,3 \
@ak,4 @1b,3 @2n,8 @2c,3 1n @16,2 @1b,6 -uk2eh f 1h p @10f,4 @39k,3 -4t @37b,8 @b,2 @398,4 @hy,3 @il,3 @39v,4 @ha,3 @37n,3 @b,3 @7y,6 @il,2 m 1k @10,3 -1p \
@o,5 @73,2 @1b,5 @b,6 1k q @98,2 @9,2 v @7v,3 @17,2 @8,5 @11l,3 @b,2 -1m @b,3 @kc,3 @j,7 1j @39m,3 @39h,2 @39m,5 n @1c,3 -1b -uk1et v @5,2 -i @5,2 1k \
@i,2 -g @n,4 -k @5,1 x l 1i w m @gy,3 @3a9,8 @h9,b m @gy,3 @37m,5 @6e,3 @h9,c m @gy,3 @3hu,4 @gy,4 @b,3 @3kh,4 @80,2 @5,2 m @gy,3 @3a9,8 @b,3 @6p,4 @1m,4 \
1i w n @2c,3 -1m @38y,7 1j -uin8n -1 @2,1 e n @26,3 -b @v,6 g 1j -uinmx -1 @2,1 e @4c,3 @u,2 -1c @u,2 -uk1t3 -3 1k -wb9d3 g @2,1 d n @1r,3 @39r,3 @o,1 \
@e,2 @3,1 @5,2 d p @yc,4 @52,2 -4m @5s,4 f @8,2 -x @60,5 @h,3 -x @5j,1 w @5,2 -j @5,2 m 1n @ez,2 -1a @7c,6 @f7,2 @63,2 @e,3 -h @q,3 @5,1 @q,3 @yl,3 @y,2 \
-17 @13,7 1m @6m,2 -i @6m,2 q -wcnc3 @7e,4 @10,3 @7e,2 @10,6 1n @i,2 -h @7e,3 @n,3 @yl,3 w m @ds,3 -2l @ds,7 @e3,6 @43,1 -2 m @dp,3 @4u,4 @dp,3 @e0,9 \
@3hk,5 @dp,3 -1q @18,7 1n @13,1 -1 @2,1 d m @dj,3 @3eu,4 @dj,3 g 1n -uk27d -1 @2,1 e 1l w n 1m @n,1 -18 @p,2 1m @5v,1 f @2,1 e n 1m @5n,1 -a @j,1 d 1m \
-wb9rd g @2,1 d @3l,3 @l,1 -1c @2,1 e 1n @n,5 @16,2 @n,3 1n @n,3 e 2 1h 13 @108,4 14 r 1o -sq1wr -7b @2wm,2 @5,2 @30f,8 14 r 1p -srgh7 -v @2,1 7 @5,2 7 \
@2,2 @h,4 f @z,2 t @u,2 -u @d,2 @z,3 @i,7 14 t @u,2 -w @z,c 8 1k 14 r 1q @c,1 -1n @2,1 6 @5,2 8 @5,2 @33u,7 1r @1z,4 @5,2 @10,4 -srgvg @h,3 @z,2 t @u,2 \
@1z,2 @z,8 a @1z,4 @u,2 @1z,3 @z,a @11k,3 14 u @2v,2 -1l @30,b g 14 u @30,4 6 @5,2 @1i,8 @z,2 v @3z,3 -uio17 6 @31k,7 14 v @9,1 @2lb,4 @2k0,4 d 1k 14 u \
@2m,2 -1p @1l,2 @5,2 @2a,7 @1q,3 @2m,2 -x @2r,9 @1q,3 @z,2 @1c,2 @2l0,9 @b,2 @2l0,8 5 1i 1a 8 1j @2g0,2 -34 @2rj,7 @b,3 @2hh,2 @327,7 1j @30v,a @b,3 \
@30v,9 8 1k @33i,9 f @b,3 @1b,5 @b,3 8 1k @2is,7 @1b,3 @b,3 @33i,8 1i 1a d @2c,3 -1l @2c,7 @b,3 @2u6,7 g d @2c,3 @1c,8 @b,3 @1c,2 @2j6,6 1a d @2c,3 \
@2vh,8 @2n,b d @2n,5 @10,6 @2n,b 13 @12b,4 14 r 1s @6d,1 -4z @85,2 @5,2 @8a,4 @6k,2 -srh2l @ar,3 1t @9s,4 @5,2 @7i,6 @h,2 @z,2 t @u,2 @ar,3 @z,b t @z,c \
@h,3 8 1n 14 r 1u @c,1 -1o @v,2 @5,2 @1z,a 1v @10,4 @5,2 @10,8 @z,2 t @u,2 @d8,2 6 @y,2 @f,2 g @f,1 g 14 t @r,2 @9w,3 @t,4 h @t,2 @13h,3 14 u @c,1 -1m \
@2,1 e @e,5 @b,3 @r,2 @b,5 g @n,2 @bu,4 @2ui,6 @ai,a @xl,3 @10,3 -1q @1b,a @2y,2 @b,6 @n,2 @1b,7 @10,3 @b,3 @2vh,2 @1b,3 i @b,2 5 1l 1a 8 1m @34n,6 \
-srh9q @8v,3 @b,3 @7q,2 g @b,4 f 8 1m @3bd,7 @7k,3 @b,3 @3fb,a 1n @v,2 -1p -srhgv @1b,3 -1 @5,2 @b,3 0 @b,7 8 1n @1b,6 -srho0 @10,3 @b,3 @1b,4 @b,4 1l 1a \
d @2c,3 -1n @2c,6 @2n,3 -uiotq @ai,4 @2tu,4 d @2c,3 @ai,8 @2n,a @bt,3 @2c,3 -1r @27,1 @1b,4 @5,2 @b,2 @16,1 -1 @16,2 @1b,6 @2c,3 @1b,4 @2c,1 @1b,3 @b,2 \
-uip80 @d4,4 @5,1 @b,3 1h 13 @13k,4 @338,3 -4x @hw,8 @33j,8 @hw,2 @n,2 @33j,4 @7q,6 @b,3 @32u,5 @b,3 m 1k @10,3 -1r @o,8 @b,2 @o,7 @ju,3 @1b,l @13q,3 \
@33b,3 -1n @8q,8 @b,2 -z @347,4 @k,2 @6,1 -g @33e,2 @33j,5 n",
  "1k @7,2 -1c @c,4 -j @5,1 x @b,3 -h @6,2 @b,4 w l 1i 1a m @ig,3 @346,2 @31j,6 @b,2 @31j,3 @6y,6 m @ir,5 @33v,6 @le,5 @ir,7 m 1k @v,2 @3bl,4 @10,4 @b,3 0 \
@6y,7 m @le,e @1b,3 -uip81 -2 1i 1a n @29,3 -18 @t,2 @33s,2 1j @3,1 h @2,1 d n 1j @k,1 -c @32n,2 @5,2 h @5,2 1a n 1k @g,1 -1d @33g,2 @5,2 @s,2 e n 1k @n,4 \
@5,2 @n,3 13 @13b,4 @6m,3 -4s @6x,h @g9,3 @6m,2 @s3,5 @en,3 @b,3 @68,4 i m 1n @x,3 @3af,7 @18,6 @w,6 @n,2 @9r,2 @6w,7 @13z,3 @8,2 -18 @d,7 @b,3 @6x,7 x n \
@10,3 -1d @c,7 @b,3 @n,4 -wba5n @b,3 l 1l 1a m @e7,3 -2r @5y,7 1m @381,4 m @e1,3 @381,2 @cq,6 1m @4k,1 0 @59,3 m @dv,3 -1c @z,7 1n @z,5 @dp,3 -c -uipf5 \
@6r,3 1n @3,1 @5,2 e 1l 1a n @1l,2 -18 @m,2 @65,2 n @1c,2 2 @g,2 @62,2 1a n @13,2 -z @h,5 @c,1 3 @2,1 v"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block053
