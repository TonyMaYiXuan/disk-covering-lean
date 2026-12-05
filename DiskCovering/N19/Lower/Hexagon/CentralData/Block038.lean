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

/-! Deterministic central-range partition subtree with 2878 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block038
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), 0, (267857142857 / 500000000000)], ![(3131 / 3200), (1 / 8), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8817, String.intercalate " " [
  "1p 1 1 g 0 4nb 4xs 1 1 w 2 76epz5rz cre66i9s 0 93z 9vk 1 1 1s 2 vj5iyvt 1lf9rta8 0 pz sg 2 73bz3gf7 @f,1 1 3 3k 0 iel jr4 1 1 3k 2 1du3gt55 2jvmu3nk 2 \
3oa3va8r 6dp3394w 2 q5chhih 19xtf1ts 2 7fmym9u9 @10,2 7ed 7wg 2 7h6c24in @r,3 1s 1 5 3k 1 7 3k 2 74vcjb3l @c,1 2 wvlsc85 @1c,2 10mj 13i8 1 f 74 0 1w9 1z4 \
0 irv jr4 0 j55 @3,2 12gx 13i8 0 123n @i,2 7 74 0 11qd @9,2 11d3 @9,2 1 74 1 3 74 2 1sziur43 36ujjmkg 1 5 74 2 7e3l6f5v @1o,2 9 74 1 b 74 2 71slnlqt @9,2 \
d @o,3 w 1 5 1s 1 9 3k 1 b 3k 0 1099 @16,2 j 74 1 l 74 1 n 74 0 zvz @c,2 h 74 1 7 1s 1 d 3k 1 f 3k 1 r 74 1 v 74 1 t 74 1 p 74 2 p2l2sft @3r,2 6vn3w71b \
@3r,2 1 2 3 4 5 6 7 -nc4d9 jx -p4qhp 1c 8 -nc55r 13 -nc5k2 18 6 7 @9,1 -2n 9 @c,2 @2,1 j 8 -p4ra7 m @e,1 19 5 6 a b @b,1 -21 @2,1 i b c -p4qhn w -p4qvx \
1b @5,2 -s @5,2 8 a @p,1 -n @2,1 1g a @s,1 -6 -p4roi 1h 6 a 9 @j,2 -4b @o,7 9 c -qxcm3 -g @6,1 1c @5,2 -t @5,2 @z,7 @x,1 -5 @z,2 d 4 5 e -nc65h -49 7 \
-ljkmh 18 -nc6qx 1i e 7 @9,1 -1m @2,1 1h 7 @9,1 -9 @b,2 5 e a @a,1 -w -p4s9x 1i a @a,1 -8 b @3,1 1j @2,1 k @e,3 -29 9 @f,2 @2,1 k @h,2 -r 9 @u,2 -p4svd l \
4 5 f 7 -ljlf1 -50 @2,1 1i 7 -ljm7l -b @2,1 1k @b,3 -1m -nc7jh @b,3 -a @b,2 5 f a @a,1 -v b @3,1 1k @2,1 k a b @e,1 -v @2,1 l b -nc8c1 10 @2,1 l f a 9 \
@g,1 -2a @2,1 l @5,2 z g @o,2 @2,1 t a 9 @j,1 -1n @l,2 9 h -nc8bz 10 -nc8q9 n @5,2 -2 @5,1 o 3 4 i @5x,3 -dl j @3,1 1d @4o,2 j @5c,3 @4a,1 -o 7 @59,1 1a \
@4a,1 1g 6 7 k @i,1 -48 @i,2 k @i,2 k @6,2 -h @5h,3 @56,1 @5h,2 1c 8 7 @u,2 @2,1 1f 7 @u,1 -4 @w,2 i 6 a j @p,2 -3n @5v,7 j @6,2 -h -qxd0d 1d @5,2 -u \
@5,2 @66,3 -m -qxden @66,4 j @67,2 @2,1 k 6 a k @m,2 -4y @r,7 @b,3 -i @6,1 1e @5,2 -v @5,2 @12,4 k @13,2 @2,1 k a k @11,1 -o @13,2 @5,2 x l -p4rog k \
-p4rvm p d 4 i @7c,3 -5h @7c,4 -8 @7n,6 @6u,1 @b,3 -7 k @c,2 @7b,2 i e a j @e,1 -1j @2,1 l @5,2 x @5,2 a j @h,1 -s @2,1 l j m -p4svb y -nc755 o @5,2 -3 \
-p4t9l o e a k @m,1 -2y @o,2 k g @u,3 r @5,2 -6 @5,2 a k @p,2 -1i @u,7 @b,3 a @6,2 @b,5 4 i f 7 @7b,1 -5p j @3,1 1j @7o,2 @8l,2 -v j @8m,2 @83,3 @h,2 -28 \
@7v,2 @h,4 k @f,1 -u @f,1 m k @3,1 y @7u,2 l @7u,2 i f a @13,2 -27 n @n,2 @2,1 s j @8s,2 @10,2 t @5,2 -8 @8x,3 j @t,2 -1n @8s,4 -1 @5,2 @b,3 c @14,2 \
@93,5 f a k @16,2 -2z @2,1 r @5,2 -6 @1b,2 k @1b,3 -p4tnx s g @3,1 -7 o @6,2 @2,1 b a k @y,2 -1x @13,7 @b,3 b @b,7 2 3 p 5 6 q b @7j,2 -ci @91,4 @7z,3 \
@b,3 -g @8a,4 @7z,4 q @f7,2 b @7x,1 1h @2,1 j q @7y,2 b @3,1 1i @94,3 q @g1,3 -51 @u,7 @b,3 @a6,2 @94,7 q @10,1 -n 9 @3,1 1i @15,3 9 @94,4 9 l -qxdsw y \
@92,2 @5,2 -5 -qxe02 p 5 6 r @29,3 -4z @14,4 -w @5,1 1f b c -spyqj @1f,2 1f @5,2 -x s @6,1 1g -spz4t r 8 r @2l,2 -1d t @1h,2 @2,1 r b s @4,1 8 @2,1 s \
@5,2 -9 @5,2 r b @1k,2 -1f @1p,4 -6 @1p,1 q @b,3 a @6,2 @b,5 6 r 9 @1j,2 -5y @1o,5 t @6,2 @2,1 @e,4 -18 s @1v,1 @1x,3 @8,2 -1p @8,2 1h @25,4 9 @23,2 -1d \
@23,2 @5,2 -7 @5,2 9 @28,4 r @5,2 -8 u @6,2 -spzj3 a r @40,3 -1o @3v,2 @40,5 @b,3 @2b,8 d p 5 e q b @bm,1 -5l @k2,2 b v @4,1 z @2,1 s @5,2 -8 @5,2 q \
@ks,2 -1j @bl,2 k @c1,2 b @6,2 c @bw,4 -4 @d1,3 q @l4,2 -30 w @13,2 @ct,2 9 @10,2 8 @15,8 9 @s,2 -1j @x,6 p @b,3 b @6,2 @b,5 5 e r b t @u,1 -27 @w,2 @5,2 \
@11,3 b s @ef,2 8 -qxeed a x @3,1 j @5,2 s y @4,1 -j @6,2 y z -qxeeb j -qxelh q @5,2 -g @5,2 r @2r,3 -2j @1j,4 -5 @5,2 @32,5 q m -qxezr -6 @5,2 e r 9 \
@1o,2 -35 10 @17,1 s @19,2 t u @9,1 -i @6,2 u @3,1 i @5,2 9 s @i,2 -2 @1j,2 a @1j,2 10 @6,2 -7 @1u,7 s u @7,2 -19 @c,7 @b,3 @n,8 r @40,3 @2h,5 @4b,5 \
@2c,1 c s @2d,2 @2,1 t m s @9,1 -z @2,1 t @b,2 -3 -qxfe1 u p 5 f q b w @f0,1 -6o @g6,2 @5,2 @gb,2 s b v @4,1 8 @f3,1 t @5,2 -8 @5,2 q b @es,2 -1o @ex,4 \
-3 @5,2 @b,3 e @b,7 f q 9 @16,2 -32 @1b,5 @10,2 9 v @4,1 8 10 @7,2 @2,1 a v u @4,1 -j @gn,2 @5,2 i @5,2 q @qy,3 -1y @gh,7 @b,3 d @b,3 -p4ugf @1k,2 p 5 f \
r b t x @v,1 -27 @x,2 @5,2 j @1d,2 t y @1d,3 a @5,2 j 11 -p4tnv b -p4u25 p b s x @8,2 -r @8,2 @5,2 -f @5,1 q @b,3 -6 @b,7 s y @7,2 -19 @c,7 @b,3 -7 @6,2 \
@b,5 r b @2b,2 -2o @2b,2 @5,2 -4 -p4uup p b h s @7,1 e @2,1 u s @a,1 -5 @2,1 v @b,3 -z @b,7 f r 9 t @4a,2 -41 @2r,2 10 @1e,2 j @1u,7 t u @26,4 @1v,5 p \
@b,3 @2t,8 @9b,3 @8,2 -s @2j,7 @b,3 @2u,8 s @10,3 -1a @c,7 @b,3 @3h,9 9 @3h,3 t @3i,2 @2s,1 u h t @9,1 -y @33,2 t @9,1 @3q,2 u 9 @3f,3 -h @3f,4 @c,3 \
@3q,5 v @3q,5 3 p i 6 q @wa,3 -fi @m4,7 j @iq,2 @vj,2 @jc,3 @lb,3 8 q @ks,2 @wm,2 k j v @4,1 x @ig,2 @5,2 @ix,3 q j @vl,2 -1e @ku,1 o @i8,2 -4 @5,2 j \
@ij,4 @iu,6 6 q @x1,3 -5u @1t,3 @1i,1 @1t,2 1f k @6,2 -j v @7,2 @kr,4 -1n @8,2 @kz,2 q 8 q @xg,2 -1c w @20,2 @1r,2 k @1x,2 7 @2,1 q @22,6 k @1m,2 -1d \
@1r,7 @b,3 9 @b,6 q i 6 r @3l,3 -56 @ms,3 @1s,5 t @mr,3 q j c s @a,1 -19 @2,1 q @mv,2 r @k,3 @b,2 -1p @b,7 8 r j @n1,2 -1c @n6,7 j s 12 @2j,3 a 12 @n2,1 \
i @n4,2 s 13 @4,1 -i @6,2 @5,2 h 14 -spzj2 a -spzq7 r r @4o,3 -2e @2m,4 @n7,3 @4z,5 q l -spzxc @pt,5 @4o,3 -62 @2o,5 c t @2x,2 @2c,2 @b,2 q @2c,2 k @2o,3 \
-1a @2o,5 15 @2r,3 a @e,3 -1z -uikuz q s o @a,1 @h,2 9 @5,2 h @h,2 8 r k @33,2 -1l 15 @2j,1 @py,3 t o @9,1 -h @6,2 o @2u,2 @5,2 k s @i,2 -2 @31,2 9 @31,2 \
15 @6,2 -9 @6,2 @5,2 -h @5,2 s o @7,2 -19 @c,7 @b,3 @n,8 r @6l,3 @3z,2 @r6,6 k @3u,2 9 s @7,1 r @2,1 s @8,2 -z @8,3 -sq04i s d p i e q j @qj,2 -6e @qj,2 \
@5,2 -7 @pc,2 j @qj,2 7 12 @7,2 @2,1 a @8,2 -i 13 @o2,4 q @14s,3 -1s @mj,6 o @b,3 @qu,8 e q k @1c,2 -32 @1h,5 o @1b,2 @13,2 k v 15 @5,1 -3 @7,2 @5,2 i \
@oz,5 v o @9,1 -18 @2,1 b o @c,2 h @oi,4 -f @5,2 q @15m,3 @oi,7 @b,4 @15x,2 p @on,2 -4 v @6,2 @on,2 i e r j t 12 @19,1 -33 @1p,2 12 @16,2 i @pt,7 t 13 \
@7,2 -18 @c,7 @b,3 -8 @6,1 r @b,5 @ac,3 @8,2 -t @d,7 @b,3 @o,5 -h @5,2 s @10,3 @rr,7 r @b,3 -9 @y,7 r j @2t,2 @39,2 @tx,3 -5 t @rl,4 j @rm,3 -i @rm,3 \
@rk,1 @rm,3 @rx,7 @b,4 e r k t 15 @1c,2 -41 @33,7 @b,3 @2f,2 @23,6 t @5d,3 @2f,2 @24,6 @b,3 @n,8 @al,3 @8,2 -u @o,7 @1b,5 @3q,7 @1b,8 @c,3 @1b,5 @b,6 r k \
m t @3r,2 @31,2 @3o,2 @31,2 t @b,3 -y @b,3 @3c,3 t k @3z,j -2 @n,2 p i f q j @ug,2 -6p 12 @ua,4 w @3,1 -i 13 @8,4 j v @f,2 -3 @th,2 12 @oc,2 i @q3,7 v \
@o,2 -18 @ti,5 13 @p1,a q @1d4,3 -2n @uy,7 j @6,2 c @so,2 @b,3 v @ph,4 f q k w 15 @1d,1 -3y @1u,2 @5,2 @wd,3 w @1db,2 -i @2c,2 o @25,a @ce,3 @rx,4 @sa,6 \
@b,3 @29,2 @b,6 v @10,3 -18 @2l,7 @b,3 -8 @2w,8 k @2g,2 @2w,2 @2l,4 w @2l,3 t k h v @rr,3 t v @rr,5 @b,2 @se,3 @b,5 i f @d5,4 @1d,2 -35 @1i,7 @b,3 @4p,5 \
-g @vo,3 @51,3 @2g,2 @2s,6 @5c,b @db,3 @8,2 -t @8,1 r @10,5 @1b,5 r 11 -qxfsb @b,3 s @10,3 @wz,5 @c,2 r @b,2 @i,1 @3r,2 @n,5 r r j @vg,3 -2o @vg,4 @ut,2 \
@vr,c j @vr,a @zh,4 -10 @vr,4 @n,3 f @dk,4 @1w,2 -43 @31,7 @b,3 @21,4 @3z,5 @64,3 @2o,2 @c,6 o @2j,2 @3z,4 @5,1 @y,3 @dk,3 @8,2 @3z,2 @d,6 @b,3 -7 -qxg6l \
@3c,3 -h @5,2 s @10,3 -1a @c,4 -g @5,2 @b,3 -8 @b,7 r k @3z,8 @7c,4 @3z,a k @3o,3 -i @3o,7 @zq,4 -qxgkv @b,5 v 1 16 3 4 17 6 7 18 @1wd,2 -ld @22j,6 1c 18 \
@1vb,3 @1nn,4 -s @wb,1 @1xd,4 @22j,2 @1xd,6 6 7 19 @j,2 -4a @o,7 @b,3 -j @1nh,4 -t @5,2 @z,3 -m 19 @10,2 @yt,2 @12,2 -o 19 @13,2 @2,1 l 17 6 a @1u,3 -4c \
@1xg,7 @25,4 @1xg,9 18 @12,1 -l @14,2 @5,2 w g @103,3 q a 18 @18,1 -1d @1oi,2 18 @sw,2 x @11z,5 @11o,3 a @2f,3 -5q @1k,6 1e 19 @x0,2 -k @13h,4 -v g \
@1mt,3 q 8 a 19 @1d,1 -1b @1h,2 19 @1l,2 @11q,2 q @5,2 -6 @1q,3 19 @1g,2 -1c @1l,7 @b,3 8 @11i,7 d 4 17 e 7 @sp,1 -5i 18 @1zb,2 @1y4,2 7 @27a,2 -r @1ys,2 \
@5,2 w @rs,2 m @1lz,2 e 7 19 @j,1 -2w @l,2 @5,2 w 1a @6,2 @2,1 q 7 19 @o,1 -1h @o,4 n 19 @6,2 9 @1yj,6 p 17 e a 18 n @r,1 -2b @um,2 @5,2 @1zk,3 18 @1zq,2 \
6 @1zv,5 1b @6,2 @2,1 b a 18 @w0,4 @1zn,6 @b,3 @u1,4 @w0,5 a 19 @19,2 -30 @1e,7 19 @1e,3 1c @u8,1 r @vl,2 g 1d @9,1 -h @6,2 1d @3,1 g @op,2 b @pn,2 a \
@2r,3 -2i @1c,4 @2r,3 @b,3 8 @sq,3 @1n,4 4 17 f 7 18 @o0,1 -5q @2,1 m 18 1a @4,1 x @1jx,2 @5,2 -7 @5,2 7 18 -nc8c1 -1m @n0,2 m @n0,2 18 @6,2 a @20a,8 7 \
19 1e @q,1 -2x @s,2 @5,2 @20a,3 19 @13,2 5 @18,4 -6 @209,2 7 19 @v,2 -1m @10,4 @21l,3 @b,3 @1b,7 p 17 f @5h,3 @w,1 -2b @w,2 @21m,3 1b @21b,4 18 g 1f @5,1 \
-5 @7,2 @5,2 @oi,2 a g @i,2 -h @b,2 1b @gy,2 h @l2,4 -e @5,2 a @2x,3 -2l @2x,7 18 @nd,2 @224,4 @5,1 -2 @q8,2 f @5z,3 @14,1 -31 1c @1r,4 n 1d @px,3 b @5,2 \
h @rq,4 q 19 g @l,2 -u @s0,5 1c @jc,4 @1x,6 g 1d @7,2 -16 @c,7 @b,3 @pr,8 a @46,3 -2m @29,5 @46,2 19 h g @7,1 a @po,2 g @a,1 @he,2 t @b,3 -w @b,3 @i0,4 3 \
4 @go,3 1h @dt,2 -ez @gj,2 @gd,5 @b,3 @dy,2 @fi,3 @e9,3 8 @1cl,2 -l @24x,2 1e @2,1 l 7 @2dz,2 -n @gm,2 1h @1hb,2 v @dr,4 -3 @22a,2 6 7 1i @y,2 -5n @hr,7 \
@b,3 -l @fc,4 @1e,5 @254,2 @gw,2 l 1i 1a @4,1 @219,2 p @5,2 -4 @5,2 7 1i @1i,2 @f9,2 @ey,3 @1it,2 p 1i @6,2 6 @f9,4 @fk,3 1g 6 a 1h @1e,2 -57 @1iu,4 \
@1j,2 1f @b,3 -l @h1,3 @1e6,3 @8,1 -1l g @1ee,3 p 8 a 1h n @1o,1 -1a @gz,2 @5,2 @h4,3 1h @ha,2 6 @hf,5 1j @1gr,2 @1gm,2 a 1h @1t,2 -1n @1y,7 @b,3 7 \
@1cf,4 @hi,3 6 a 1i @1p,2 -5v n @1x,3 p @8,2 -1k n @1x,4 1i c g @a,1 -1b @2,1 p @29,2 @1fx,2 q @b,3 -1m @b,7 8 a 1i @2k,7 -5 1k @6,2 @29,2 1i g 1l @a,2 \
@2,1 b 1l -spzj3 f @2,1 b g 1k @4,1 -g @1g3,2 @5,2 g @1f3,2 b -spzq7 q a @4x,3 -2d @2o,4 @2z,3 @58,5 @b,5 q d 4 1g e 7 @kd,2 -5j 1e @3,1 m @jp,2 1h @jv,2 \
5 @hj,2 @5,2 @ho,3 7 1h @gl,2 -1h @io,4 -2 @5,2 @b,3 @h1,2 @hc,6 e 7 1i @16,2 @2js,2 q @5,2 -4 @5,2 1i @1b,3 1l @jx,3 a 1a 1k @4,1 -f @6,2 1k @io,2 @it,2 \
7 1i @14,2 -1r @1k,6 p @b,3 7 @1k,7 1g e @79,3 @z,1 -2f 1m @1a,2 @z,2 n 1j @6,1 -g @ld,2 1j @jy,4 a -p4sh1 @7l,3 1m @a,1 -v @k8,3 @a,2 1m @1cy,4 @1bh,6 g \
1j @7,2 -16 @1gj,6 p @b,3 @n,5 @b,2 q a @3u,3 @l6,2 @kv,6 1h @1dr,2 9 g @1gp,3 s m g @f,1 -w @b,1 s @b,2 @19g,2 s e @7i,3 1l @26,1 -3u @2r,2 1l @1b,2 g \
@1g,7 n 1k @23,9 q @b,3 -a @b,7 @89,3 @8,2 -w @d,7 @b,3 @3e,7 r g @10,3 -17 @1b,c @1e7,5 r a 1i @33,2 -2i n @1gu,3 r m n @33,1 -v @33,2 @b,2 @68,2 s 1i m \
g @a,1 -l @3f,7 @b,3 @3q,4 @9,1 -1 @b,2 4 1g f 7 1h @ny,2 -6k @o3,5 @kz,2 1h 1a @4,1 5 1m @l6,4 1a 1j @ml,4 @5,2 @l6,5 p 7 1h @mi,7 @of,2 o @b,3 9 @k9,7 \
f @9t,3 @1i,1 -2y 1l @11,1 r @16,2 1e 1k @4,1 -g @6,2 @5,2 @2q0,2 c 1i 1a @i,2 -7 @7,2 1l @1m,2 g @m0,6 q 1a 1k @mc,a @b,3 @mz,8 7 1i @2e,6 @23,1 @2e,3 \
1i @6,2 9 1a @2a,2 @2,1 s h 1a @9,1 -u @2,1 s @b,2 -3 @m9,1 s 1g f @aw,3 @3y,2 -36 @3n,5 1m @1k,a n 1j @27,a @b,3 @n,8 @bh,3 @8,2 -u @d,7 @1b,5 @p7,6 g \
@10,3 -17 @c,7 @b,3 -9 @b,6 r a 1h @1fl,3 n @1fg,4 h n @9,1 -v @pg,2 n @pg,3 t 1h @ps,3 -j @ps,6 @q3,9 @3u,2 t f @bw,4 @1i,2 -3w @5s,7 @b,3 @1y,7 @c2,3 \
@3w,9 q @b,3 @n,2 @b,6 @c2,3 @8,2 -w @10,4 @1b,e g @10,3 @3w,8 @b,2 -qxfsb @n,2 @1br,3 @tq,4 1i @3o,3 -2m @6v,2 @3o,2 @31,3 @3z,5 @b,6 1i @3o,3 -k @3o,7 \
@3z,a u 16 3 p 17 6 q 18 @of,2 -e7 @17q,5 w @qp,4 @e,3 -1a v @2uj,5 v @254,3 p @b,2 @oh,4 q 18 @183,2 @18b,2 r @5,2 @27g,3 18 @29t,2 6 @1be,2 @qw,3 v 1b \
@24j,2 @6,2 1b @24j,4 q @1aa,3 @r7,8 @b,3 @18p,2 @r7,7 q @1aa,3 -5z w @27a,5 @qm,2 @8,5 19 @2f,3 @r7,2 q @2f,5 @2q,8 s 1d @27x,3 a 8 q 19 @2o,2 -1l @2t,4 \
-6 1d @ra,2 @2c,2 19 v 1c @5,1 -3 @7,2 @5,2 @qz,3 @2a1,3 v 1d @9,1 -17 @e,2 1d @c,2 h @26j,7 q @1bm,3 @26j,5 @2x,3 @b,3 @uf,2 r @2ai,3 v @26o,3 r 17 6 r \
18 @2ae,3 -64 @2ae,4 r @5v,3 @2a2,3 @e,2 -1y @e,4 s 1b @e,4 18 @2ah,3 -1l @2ah,3 @r,2 @2ah,2 a 1f 1n -spz4s h -spzbx r @5,2 -h @5,2 c s @l,1 -2r 1b @3,1 \
r @2,1 9 @13,3 j @i,2 a @i,2 1b @6,2 -a @t,7 8 r 18 t 1f @3l,1 -2c @3n,2 1f @3n,a t @71,2 -18 @4d,5 1b @6,2 -a @k,7 18 s @x,3 -u @d,6 @b,4 @o,8 s @10,3 \
@2c1,2 s @c,5 @1b,a s r 18 @52,2 -2f @57,5 t @5j,2 @2bv,2 18 l s @a,1 -j @2,1 s s -sq04i -1 @2bz,2 @b,3 -z @b,6 t 6 r 19 @5f,3 -70 @50,2 t 1c @2ft,4 @5,2 \
@2fh,3 c t @f,1 @2fy,3 t @8s,2 @5h,3 1d @5h,a 19 c s 1c @n,1 -2d @5g,2 @5,2 h @2,1 a s 1c @k,2 j @p,7 @b,2 -uil98 -b @6,1 s @5,2 -i @5,2 c s 1d @s,1 -2s \
@u,2 @5,2 g @z,3 @1o,3 k @z,3 @o,1 @z,3 @b,2 @z,2 -uilgd @z,4 @5,1 t 8 r 19 t 1c @4i,2 -2d @5a,7 @b,3 @4y,2 @59,6 t @as,3 -18 @n,7 @b,3 @68,8 19 s @10,3 \
@6w,7 @1b,9 -i @5,2 s @10,3 @6w,5 @c,3 @b,3 -b @1y,6 s r 19 l t @6x,2 @67,2 @6u,2 @6i,4 @b,2 -y @b,3 @6t,4 19 @6u,3 -k @75,f 0 @75,2 d p 17 e @hx,3 1f \
-p4s9x -6g @12r,2 1f @yz,1 h @z1,2 w 1b @4,1 @1lq,2 a 1b @x4,2 @2hh,8 18 v 1f @2bt,4 @d,6 @b,3 @yk,8 v @10,3 @2gu,7 r @b,3 @n,8 q @1og,3 @1n4,4 @2ih,2 \
@5,2 18 m v @7,1 a @y0,2 @2iq,2 @2b6,3 @b,3 @2c4,3 @b,2 @2c4,3 e @i9,3 @1oq,2 -3x @14h,3 @1g,2 1c @13k,a w 1d @10t,7 @14j,3 @b,3 @2hs,8 @j3,3 @3k,a @1b,8 \
@3k,4 @10,3 @3k,2 @10,6 @1b,a @ji,3 m w @2md,2 @39,2 w @11w,4 m w @11k,4 @b,3 @11k,2 19 @3l,3 -j @3w,3 @2f2,4 @3w,7 @b,3 s 17 e @hr,4 @1m,2 -37 @2h4,7 \
@69,5 @22,6 t @5y,3 @2i2,8 @69,5 @n,6 @i0,3 @40,4 @1b,b s z -sq0ir @b,3 s @1b,7 @c,3 @b,3 @6,1 @164,2 @n,4 -sq0px r r 18 @2jd,7 @2iq,5 @b,2 @2iq,3 @b,2 \
@3o,3 18 @2j2,3 @40,2 @2j2,6 @2jd,a u e @f3,4 @21,2 -43 @31,7 @b,3 @185,8 t @6d,3 @2nc,7 r 1d @2o,8 @5,2 @f3,3 @8,2 -v @3c,7 @b,3 -a @37,1 @3c,5 @f3,3 \
@7,2 -1a @c,6 @1b,4 -9 @b,4 -i @5,2 r 19 @3z,8 @3c,4 @3z,9 u 19 @3o,3 -k @3o,7 @b,3 -10 -sq147 u @b,5 p 17 f @f2,4 @zz,2 -6r @14n,7 @b,3 @2k8,5 @b,3 w \
@1wq,3 @10r,2 @c,6 @b,3 @15a,8 @fk,3 @8,2 @2dt,2 @2ig,6 @1b,5 @o,6 v @10,3 @3er,7 q @1b,5 @2ff,5 @fk,3 h w @15z,2 @114,2 w @15e,5 @b,2 @11f,3 @b,4 u 18 \
@2lh,3 @161,2 @2lh,6 @2ls,b f @fw,4 @1l,2 -3z @3c,7 @1yg,5 @2c,6 w @1y5,3 @3z,7 q @b,3 @18m,8 @fz,3 @8,2 -v @10,7 @b,2 @2l4,9 v 1d @7,2 @2j3,4 @c,4 @b,3 \
-9 @2hs,7 q 19 @3z,8 @15e,4 @b,2 -x @3c,2 @3z,5 19 @3z,5 @2pr,3 @n,2 @3z,9 @b,3 17 f @fz,4 @2k,2 -39 @2kh,7 @b,2 @2p,7 @22,2 t 1b @2p,4 @n,6 @b,3 @2kh,8 \
@fz,3 @8,2 -u @d,7 @1b,4 @b,7 s @10,3 @2ls,8 @1b,b r 18 @2ls,a v @b,3 @2l5,2 @b,3 @3d,3 18 h s @a,1 -j @2lh,5 -qxgz5 v @b,3 -10 @b,3 @9,1 -3 @b,2 f @fz,4 \
@1l,2 -46 @1l,1 @3c,4 @1q,2 @b,3 @61,8 t @6o,4 @c,7 @6o,5 s @2p3,4 @fz,4 @8,2 -v @o,7 @7z,4 @o,7 s @10,3 -1b @c,7 @1b,b r 19 @3o,3 -2p @3o,6 v h t @9,1 \
@3z,6 @3c,1 @7z,3 @3z,4 u @3o,5 @3z,4 1d @40,2 @2,1 b s 1d @d,1 -e @2,1 c @5,2 j @5,2 3 p 1g 6 q 1h c w -spyqj -gi @17y,2 @1bj,2 @1b7,4 @b,2 @1b7,3 @b,2 \
s 1j @189,4 1h @1bm,3 -1m @12s,2 v 1m @12s,4 @5,2 @231,2 a @h,3 -1y @h,3 @u,2 @h,3 @5,2 g @185,4 s 8 q 1h w 1m -qxden @17u,2 b 1m @1bv,2 @17z,2 w 1j \
@235,4 1j @z9,2 g @10c,4 -g @238,2 1h v 1m @8,2 -v @d,6 r @b,3 @102,2 @16y,6 v @10,3 @120,8 @b,3 @120,8 q @277,3 @24j,4 @zt,1 -5 w @17l,3 r 1h @9,2 -k \
@1d1,3 -sq04i r l v @9,1 -x @2,1 r v @10d,3 s 6 q 1i @4o,3 -6w @4o,5 1l @4o,3 b @e,3 @46,3 w 1k @46,4 @5,2 @46,5 r 1i c v @j,1 -2e 1l @m,2 @16a,2 v @10,2 \
i @j,2 b @j,2 1l @6,2 @176,2 @1dn,7 v 1k @p,1 -2q @r,2 @5,2 @176,3 v 1k @185,9 s @b,2 -uil98 -c @185,7 8 q 1i w 1l @43,2 -2b @5e,2 @56,5 @b,3 @56,5 @5u,3 \
w 1k @7,2 -17 @5t,7 @b,3 @5t,8 1i v @10,3 -w @5j,7 @1b,5 @18h,6 v @1b,8 @10,3 @b,3 -c @n,6 s q 1i @63,2 -2e @6c,4 s l w @63,4 @b,2 @63,2 r 1i @6f,3 -l \
@6f,7 @b,3 @17q,3 @b,4 r 1g 6 r 1h @1ds,3 -6b 1m @5s,4 t 1m @4r,2 i @4l,3 @5,1 @4l,3 @b,3 @1d1,9 t 1j @1jj,2 @1e0,2 @5,2 @1e0,2 9 t 1j @1d1,6 @6j,4 @b,2 \
@1e0,7 @1d6,2 1h c s @1u,2 -2f @1u,2 1m 1o -uikuy g -uil23 s @5,2 -i @5,2 @1u,3 @q,1 -8 @v,7 @b,3 -c @1e2,2 @b,5 c s @20,2 -2t @x,2 a @x,2 1j @6,2 -c \
@18,8 @23,3 -8 @1f4,6 @b,4 @1ff,7 s 8 r 1h t @d4,3 -2c @6b,7 @df,5 @1ds,6 t @df,a s @b,3 @n,8 1h @10,4 @89,2 @7b,6 @b,2 -uilni @o,4 @5,1 @o,2 t @10,4 -1a \
@c,7 @b,2 @n,7 -uilun s @ec,3 @1f4,2 -2e @7p,2 @1f4,2 @7p,4 @1ff,a 1h @1f4,3 @8c,2 @1f4,6 @b,3 -10 @b,4 1 @f2,3 @e3,3 t @e1,2 -76 @6f,2 @5,2 g @5f,4 t t \
1l @4o,2 -9 @86,7 @b,3 @6c,9 t @e7,2 -2s @6c,5 1k @6c,a t @ea,3 -9 @61,4 -h @5,2 @el,4 @1lr,7 1i c s 1l @w,2 -2h @11,7 @b,3 @1c,7 t @29,4 @1c,2 @29,3 -j \
@5,2 @2k,8 @b,3 c @2c,4 -2u @1b,7 @2n,5 t @5,2 -j @1b,3 @2c,3 @8z,7 @2y,4 @2n,8 8 r 1i t @fm,3 @1oe,2 @7o,6 @fx,8 @8z,4 @fm,3 @1tz,7 @fx,3 @7j,1 @fx,2 t \
@7z,4 s 1i @10,3 @8,1 @8z,4 @81,3 @1m,3 @o,2 @6,2 @b,5 @10,4 -1a @8j,2 @c,5 @1b,4 @n,7 @go,3 @1oe,6 @8z,7 @1nr,3 @b,5 1i @8z,4 -uim1s @8z,5 @1oe,5 @b,4 \
@8z,3 d p 1g e @r9,4 @1cl,2 -6h @1k1,7 @2pj,a r w @2p8,3 @1k1,7 r @b,3 @1e0,8 @rr,3 @8,2 @2ng,2 @d,6 @b,3 @o,8 v @1b,i -sq0ir @b,3 q 1h @1l1,3 @1dd,3 w \
@40e,4 @b,3 -x @1lc,3 @2mw,4 1h @1l1,3 @1dd,2 @1lc,3 @c,3 @b,3 @n,3 @b,4 t e @p9,4 @1q,2 -40 @21,7 @b,3 @2qs,5 @3z,4 @2q4,5 @n,6 @b,3 -b @b,7 @p9,3 @3z,4 \
s @1lb,4 s 1l @37,2 @o,2 @1i0,6 v 1k @7,2 @1in,2 @c,6 @b,3 -b @1hz,7 q 1i @3z,5 @3o,6 @3z,5 @4a,3 @1hn,3 1i @3o,3 @2ri,3 @3o,5 @1pb,9 1k @c,2 @2,1 b 1g e \
@l3,4 @2n,2 -3n @25,7 1m @1ks,4 @1kf,4 @25,2 t 1j @2s,4 @6g,4 @1k4,2 @b,3 @1kr,8 @l3,3 @8,2 -w @d,7 @1b,4 @b,7 s @10,3 @1lf,7 @b,4 @43,2 t @1lf,4 t r 1h \
@1l4,3 -2k @1l4,7 @1lf,4 -sq147 @b,3 @3r,3 1h m s @a,1 -l @c,2 @1l4,2 -1 1m -sq1ih u @2,1 b @e,3 -1b 1j @f,2 @2,1 @qa,3 @i,1 -d @f,2 1j @3,1 j @5,2 e \
@gf,4 @1x,2 -4g @3j,2 @2d,5 @b,3 @30,8 t @6s,3 @30,8 @b,3 @n,8 @gf,3 @8,2 -x @3d,7 @8e,4 @b,7 @10,4 -1b @c,7 @8e,5 @4b,7 1i m @35,2 -2k @40,5 1l @7g,4 m \
t 1k @d,1 -1a @2,1 b",
  "@5,2 i @5,2 t @7y,2 -c @2,1 c 1k @3p,1 i @3r,2 1i m s 1l @h,1 -x @j,2 @5,2 j @5,2 s 1l @h,1 -c @j,2 @5,2 @o,2 c m s @16,2 -1b @1b,7 s @16,2 @n,2 @1b,6 \
p 1g f @hh,4 @1iu,2 -73 @1lj,7 @b,3 @2qx,5 @1l7,3 w @2v5,3 @4b1,4 @1iu,4 @b,2 @1jh,3 @1ft,6 @hh,3 @8,2 @2sv,2 @1ev,6 @b,3 @1g6,5 @o,3 v @10,3 @1g6,8 @b,3 \
@1mu,9 1h @1mu,a u @b,3 @1m7,3 @b,4 t 1h @1mu,4 -qxgkv @1mu,8 @9,1 -y @1f6,2 @b,3 1j @c,2 @1ep,2 f @hk,4 @1o,2 -4e @2uo,7 @b,3 @24,8 w @2vb,3 -18 @c,7 \
@2vm,4 @b,7 @hk,3 @42,3 @d,6 s @b,3 -a @1ia,4 @o,3 v @10,3 @42,7 s @b,3 @n,5 @1ix,3 q 1i @3r,3 @1mw,3 @42,9 @3f,2 @b,3 1k @c,2 @2,1 c 1i @3u,3 -x 1l @g,2 \
@2,1 c v 1l @e,1 -e @2,1 b 1l @1ip,3 b h v 1k @g,1 -1a @i,2 @5,2 i @n,3 1k @1jc,4 @5,2 i @5,2 1g f @i5,4 @2a,2 -3p @3q,7 @7f,5 @3d,6 t @74,3 @1q9,2 @32,6 \
@7f,5 @b,6 @i5,3 @4o,4 @d,6 @1b,8 @b,2 t @10,4 @1nl,8 @1b,7 -sq1wr @n,3 r 1h @1na,3 -2q @1mm,2 t @1my,2 1m @1nb,2 @35,2 h t 1j @d,1 -1b @3n,2 @5,2 j \
@1n4,2 t 1j @3s,3 b @5,2 @1n4,3 1h h s 1m @h,1 -w @o,2 @5,2 @o,3 s @16,2 @4g,3 @5,2 @o,3 h s @16,2 -1c @1b,7 s @1b,4 c @1b,5 f @iw,4 @2t,2 -4k @8f,h @iw,3 \
@3r,7 @8f,d t @iw,3 @8,2 -x @8,2 @5,2 -i @5,2 @b,2 @4a,1 @o,2 t @4f,5 @10,3 @7,1 -1c @c,4 @n,3 @b,3 -a -sq2b1 @b,4 @5,1 u r 1i h t @8y,2 @53,2 c @5,2 \
@4o,4 @8y,2 @3d,3 @93,6 t @8y,2 @5b,3 @5,2 @n,4 @8y,2 -d @i,2 @5,2 @40,3 1i h s @16,2 -x @1b,6 c s @1b,4 @ae,3 k @5b,4 @16,2 -1d @1b,6 c s @ae,7 @1b,3"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block038
