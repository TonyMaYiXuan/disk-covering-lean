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

/-! Deterministic central-range partition subtree with 2751 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block044
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (3 / 16), (267857142857 / 500000000000)], ![(6023 / 6400), (1 / 4), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8412, "1h 1 7 w 2 76epz5rz cre66i9s 0 93z 9vk 1 d 1s 2 vj5iyvt 1lf9rta8 0 pz sg 1 p 3k 2 1du3gt55 2jvmu3nk 0 zvz 13i8 1 1d 74 2 p2l2sft 19xtf1ts 1 1f \
74 0 1099 13i8 2 6vn3w71b @10,1 2 73bz3gf7 @3,2 71slnlqt @3,2 74vcjb3l @3,1 1 r 3k 1 1h 74 1 1j 74 0 iel jr4 0 10mj 13i8 0 7ed 7wg 2 3oa3va8r 6dp3394w 2 \
q5chhih @16,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7bsj0n5b @10,2 7a95ksgx @3,2 78ps4xsj @3,2 7fmym9u9 @3,2 7e3l6f5v @3,2 qoq6u1t @o,1 0 20p5 270g 2 \
7h6c24in @9,2 xjtx0wb @r,2 3qz0e0xf @13,1 0 1zyl 270g 0 1zlb @3,2 20bv @3,2 em3 fsw 0 21fp @6,2 21sz @3,2 2269 270g 1 f 1s 1 t 3k 1 1l 74 1 1n 74 1 v 3k \
1 1p 74 1 1r 74 2 w7dnnjz @1c,1 1 3j e8 0 1 2 3 4 5 6 7 8 -srdaz x5 @2,1 o 8 9 -spz4t t @2,1 b 9 a -spz4s d -spzbx r @5,2 -g @5,2 @n,3 -2m b @o,2 @2,1 b \
8 b @g,2 j @g,1 q @5,2 -f @5,2 @b,3 -d @w,3 -srdp8 @w,3 6 7 c 9 @t,1 -2h @v,2 9 -uikuz e @2,1 a c @1l,3 @10,2 @1l,6 @b,3 @10,2 s a -uil98 -h @5,2 7 c \
@1u,2 -2o @z,2 b d -uikuy d -uil23 s @5,2 -h @5,2 c @1u,3 -9 @1u,6 s b @10,2 -e @15,5 -uilgd s e 5 6 8 9 f -spzj2 -2a -spzq7 q @5,2 -f @5,2 @b,3 -c @6,1 \
r @5,2 -g @5,2 8 b @7,2 -15 @c,7 @b,3 -d @b,4 @y,2 r 6 c @10,3 -10 @d,7 @b,3 @o,5 @z,3 c @1b,g s @b,5 5 6 g 8 -spzxc -2c @2,1 p 8 -qxe02 1 -sq04i q @b,3 \
-u @2,1 q 8 @9,1 @b,3 6 g c @a,1 -o @2,1 r c @a,1 0 @2,1 r @b,3 -v @n,2 @b,2 @n,2 r 4 5 h 7 8 i @55,1 -6s @57,2 @5,2 d @76,3 i @4w,2 @66,4 @51,2 -srdwd r \
@b,3 @51,4 @b,4 7 8 j @s,1 -2n -ssrvf b j @3,1 d @5,2 8 j @z,3 @j,2 @o,5 @b,3 -d @b,7 h 7 c i d -srday -2j -srdi3 s @5,2 -h @5,2 i @77,2 -e @7c,8 @20,3 \
@7c,2 @20,3 -h @11,1 s i @7c,3 @77,2 @7c,5 7 c j d -ssrve -2p @1b,3 @5,1 @1b,3 j d -ujzfe @1b,4 @5,1 @1b,4 @2c,3 -8 @2c,6 s j @1b,a e 5 h 8 i @8n,9 r \
@b,3 @7c,8 8 j @7c,6 -sre3i @n,3 @b,3 @n,4 @b,1 @n,3 h c @10,3 @8n,2 @7p,6 @1b,5 s f -uilni -h @5,2 c @10,3 -16 @c,3 @10,1 @c,3 j @i,2 -e @n,4 -g -uilun \
s 5 h @8c,3 -2d @8c,7 @8n,8 2 @b,2 h @8c,3 -p @8c,4 2 i @d,2 @2,1 c @e,3 -17 j @f,2 @2,1 c c j @d,1 -a @f,2 @5,2 e @5,2 3 4 k 6 7 l 9 @6l,2 -6w @6q,7 \
@b,3 @71,8 l 9 @5a,2 @71,4 @5f,4 @b,3 -d @71,8 l @fd,3 -2q @10,7 @b,3 @1b,5 -i @5,1 t l @fd,3 -9 @10,7 @b,3 @1b,8 6 7 m @2c,3 -2k @2n,i m @2c,3 -8 @11,7 \
@2n,c m @2c,3 -2r @2c,7 @2n,7 -wb6ze @b,3 m @2c,3 @1b,2 t @5,2 -i @5,2 @ib,4 @1b,6 t e k 6 l @gp,3 -2b @9d,7 @h0,5 @7q,4 @5,2 l @gp,3 -17 @8p,7 b @6,2 \
@90,6 @8d,2 6 m 9 @8,2 -z @d,7 @b,3 -d @6,2 @b,5 m @10,3 -17 @c,6 t @b,3 -e @6,2 @5,2 -i @5,2 k 6 g l @9o,4 l @hd,4 @b,3 @ho,3 @b,3 b @c,2 @8s,2 6 g m \
@d,1 -10 -uim1s r m 9 @r,3 c @5,2 f @9u,3 m b @i,1 -18 @i,1 b b @3,1 f @2,1 c m @10,2 @9x,3 @5,2 f -uim8y c 4 k h 7 l @gm,3 -7d @fb,4 @5n,3 @b,3 -f @6,2 \
@b,5 l @gm,3 @79,8 @gx,c l @gm,3 @79,2 @10,4 -ujzmj t @b,3 @1b,6 @b,2 l @gm,3 @1b,8 @gx,5 @7k,6 h 7 m i @w,2 -2m @2c,7 i @8g,2 @1c,4 @8l,2 -wb76j t m \
@2n,5 @11,6 @2n,5 @b,6 7 m @2c,3 -2t @27,2 @2n,7 @1b,2 @16,2 @1b,6 @2c,3 -7 @9l,7 @b,3 -f @1b,3 -wb7do @1b,2 u e k h l i @7i,2 @9w,2 @8a,6 @b,3 @7y,5 \
@b,3 l @hy,3 @8l,5 @hy,3 @i9,4 @8l,7 h m @10,3 -11 @10,7 @b,3 @9w,2 @o,6 m @10,3 -18 @n,6 t @b,3 -f @b,7 k h @9w,4 i @9m,2 @8m,2 l @iy,2 @8m,2 b @5,2 \
@99,4 l @j1,2 -17 @99,2 j @99,4 l @j6,7 @99,3 h g m i @h,1 -11 @o,2 @5,2 @9x,4 @1b,3 @j,2 i @3,1 @o,3 g m @16,2 @ak,3 @5,2 g @5,2 m j @g,1 -9 @2,1 b @5,2 \
g @n,2 n 2 3 o @xi,4 p -qxeeb -6p -qxelh q @5,2 -f @5,1 r @b,3 -c @6,2 @5,2 -g @5,2 8 b @7,2 -15 @n,7 @b,3 @n,4 -sq0ir @b,3 6 c 9 @8,2 -10 @d,7 @b,3 -c \
-sq0px @b,4 @5,2 c b @7,2 -16 @n,4 -g @c,1 s @b,3 -d @6,2 @b,5 5 6 q 8 -qxezr -2i @2,1 r 8 -qxfe1 0 9 @3,1 r @2,1 c q 8 b @d,1 -16 @2,1 c @5,2 f @5,2 8 b \
@g,1 -c @i,2 @5,2 f @5,2 6 q c 9 @h,1 -10 @j,2 @5,2 g @5,2 c @16,2 -d @j,2 @5,2 g @1b,3 @16,3 -17 @1b,5 -sq147 c @16,3 @1b,5 g r -qxfe0 c -qxfl5 e o \
@u0,4 @47,2 -4l @3u,7 i @3u,3 @3i,7 8 j @3u,7 @46,3 @b,3 @3u,2 @b,6 h c @10,3 -10 @47,6 @1b,5 @b,7 c @1b,4 @10,4 @1n,3 @1b,5 @55,7 h q 8 i @3b,1 -2h \
@3g,2 @5,2 @4r,4 i @3g,4 @5,2 @4r,3 q 8 j @5e,4 @5,2 f s -sq146 c -qxf6v e 8 j @j,1 -q @41,5 j @6,2 1 @6,2 @5,2 -2 @5,2 h q @1i,3 -1e @4y,2 i @3,1 @10,4 \
-sq1bb e @1l,3 @10,3 d @p,1 d i @6,2 2 @10,3 -sq1ig @10,3 q c j @s,2 -1l @s,2 @5,2 -2 @5,2 @b,3 1 @b,6 f c @20,3 -q @10,7 j @6,2 1 -sq1pl @b,3 -1 @5,2 3 \
o @r0,4 @4a,2 -4a @52,7 @ai,5 @4q,6 l @a7,3 -18 @c,7 @ai,b 6 m @bt,4 @d,7 @1b,8 -h @5,1 t m @1b,8 @c,3 @1b,5 t @b,5 k 6 q l 9 @4w,1 -2j @51,2 @5,2 g @5,2 \
l @am,2 @6o,3 9 -sq1ih g @3h,2 @63,3 q l b @j,1 -1m @l,2 @5,2 @q,4 b @4g,2 -c @4g,7 b @6,2 2 @4g,4 -2 @5,2 6 q m @1l,2 @6r,3 @1q,5 m 9 @k,2 -c @p,7 @b,3 \
@10,2 f @5,2 -3 @5,2 q m @1u,2 -1o @7l,4 f @8,2 2 @8,2 b @8,2 m @1u,3 -q @15,7 @25,5 @15,6 o @no,4 @46,2 -4r @4m,7 @b,3 @5x,8 l @bm,3 @59,2 @4y,4 t \
-sq0pw t -sq0x1 e @e,3 -s @9,5 @8,2 -v @8,5 h m @19,3 -1f @5v,7 @b,3 -e @m,4 f p -uimn7 -w @8,5 m @1c,3 -1n @1c,6 @i,1 @1c,6 j @9,2 @1t,5 @z,9 k h q l \
@c7,2 -2x @c7,5 i @6,2 2 @bl,7 l i @4p,a @b,3 @6u,8 q l @ca,3 -1m @cl,a @1b,9 @ca,3 @1b,7 f @cl,5 @60,3 @1b,3 h q m @2c,3 -1g @6w,2 @5,2 -3 @5,2 @b,3 \
@dx,2 @b,3 @1c,3 m @2n,5 @71,6 @2n,c m @2c,3 -1n @2n,h f m @2n,a @f8,4 @8n,8 2 3 u @r2,4 v -qxfsb -7g -qxg6l r @5,2 -f @5,2 @b,3 -b @6,1 q @5,2 -e @b,2 8 \
b @7,2 -17 @n,7 @b,3 @n,2 @b,6 6 c @10,3 -10 @d,4 @10,3 @b,3 -c @6,1 s @5,2 -g @5,2 c @1b,9 w -qxg6k r -qxgdp e @e,3 -p @9,5 v x @9,1 -t @2,1 e @b,2 d \
@b,2 5 6 y 8 9 -p4ugf -30 @2,1 c 9 -qxgkv g @2,1 c 8 9 -p4uup -e @2,1 d @5,2 g @2,1 c y 8 b @g,1 -16 @i,2 @5,2 g z -qxgku c -qxgrz e 8 b @j,1 -s 10 \
-p4uuo d -p4v1t d b @6,2 3 @6,2 10 -qxgz4 -1 @5,1 e 6 y @1i,3 -1e @2,1 d @1n,3 @10,5 c 9 @s,2 -s @n,2 @s,4 d 9 @6,2 3 -qxh69 @b,4 @5,1 d y c b @v,2 -1l \
@v,2 @5,2 -2 @5,2 @b,3 3 @6,1 d @5,2 -1 @1b,3 b @v,2 -s @10,6 e @b,3 2 @b,7 u @sz,4 @4q,2 -4o @54,9 d @e,3 @54,7 11 @54,6 e @k,2 8 j v 12 @b,1 -1k @5h,7 \
@b,3 @o,8 j @10,3 -p @n,8 @1b,a h c i v 13 @c,1 -1e @p,8 @b,2 @p,7 e i @7g,3 -q @c,7 @b,3 -u @b,7 c j @10,3 -1m @o,8 @1b,a j @10,3 -r @1b,a -t -sq1wr \
@b,6 5 h y 8 i @5x,2 -31 @6d,4 @62,2 d @b,3 @6d,8 8 i @7o,a i @7o,4 @8r,4 @6d,2 y 8 j @7o,7 @1b,3 @b,3 @1b,9 j @7o,a @b,3 @7o,7 d h y c @2c,3 -1e @90,7 \
@b,3 2 @1n,6 e c @2c,3 @1c,8 @b,3 @90,8 y c @2c,3 -1m @1b,7 @2n,5 @b,6 c @2c,3 -r @10,4 -2 @2n,5 @bm,5 @b,3 3 u @wn,4 @9y,2 -4c @fs,3 14 @ft,2 @2,1 f \
@86,5 9 v 15 @97,6 @6k,4 @b,2 @7v,8 l b @10,3 @7v,5 @96,4 @b,2 @7v,8 b @10,3 @96,9 @1b,3 @7v,6 f 6 m 9 v 16 @e,1 -1f @p,6 f @b,3 -v @p,1 @2n,3 @10,3 9 v \
17 @a,1 -q @11,7 @b,3 @n,2 e w -sq2b0 f @n,2 m b v 16 @b,1 -1o @10,7 @b,3 @20,4 @o,1 @z,3 b @10,3 -r @n,3 @c,2 -sq2i5 e @1b,5 @b,5 f k 6 y l 9 @64,2 -32 \
@8w,7 @b,3 @6k,8 l @hv,3 @7v,8 @i6,8 @6k,3 y l @hv,3 -1n @8v,7 @b,3 @96,8 l @i6,e @1b,8 6 y m @2c,3 @ai,8 @2n,a f m @2n,l f y m @2c,3 -1o @kt,c @1b,7 \
@2n,l f u @10k,4 @91,3 -4v @8p,8 @b,2 @8p,5 @7d,3 i v 15 @6p,5 @9c,6 @7c,9 l j v 14 @b,1 -1n @hk,7 @b,3 @a0,8 j @1b,5 @90,6 @b,3 @80,8 h m i @91,3 -1g \
@p,5 @8p,3 @b,2 @p,8 i @9c,5 @n,7 @an,8 @n,2 m j @an,5 @1b,b @o,6 j @10,3 -s @1n,4 @1b,e k h y l @i7,3 -33 @91,7 @ii,5 f @an,6 @ii,e @80,9 l @i7,3 @80,2 \
@10,6 @b,3 @1b,9 @ii,8 @l5,8 f @an,5 h y m @2c,3 -1g @11,6 f i z -sq2pa @1c,4 @5,1 -2 -sq2wf e m @2n,5 @11,5 f @l5,5 @b,6 y m j @v,2 -1p @3y,3 @10,3 f \
@b,3 2 @6,2 @b,5 m @ns,d -sq33k @3y,4 @5,1 -1 -sq3ap e 1 2 18 4 5 19 7 8 1a -ssrvf -h4 @2m2,2 1a @2jw,2 d -sss2j @2k1,4 @5,2 8 1a @2l1,3 @2jl,2 @2m2,5 \
@b,3 -e @b,4 @2lc,3 7 8 1b @13,1 -2o @15,2 1b @15,b 1b @2kv,4 s a -sss9o @u,3 1b @6,2 @15,4 @b,4 19 7 c @26,3 -2l @11,7 1a @2m7,3 -ujzmj @2m7,4 @5,2 c \
@26,3 @1c,4 @26,4 1a @2cj,a 7 c @2c,3 -2q @1b,7 1b @26l,3 @1b,6 t c @2c,3 @2n,a -ujzto @1b,4 @5,1 @2ni,5 19 8 1a @2lf,2 @2ni,2 @2mv,4 -srean r @b,3 \
@2lk,4 @2mv,2 @b,1 @40,3 @7,2 -16 @7,2 @c,4 r @b,3 -e @b,6 s 19 c @10,3 -11 @2mv,5 @d,2 1a @259,a c @1b,8 @n,2 t 1b @23y,9 s 5 19 @2w5,5 q 8 1a @2d4,4 \
@5,2 @2me,3 g 8 -srehs -16 1b @i,2 @5,1 c 8 1b @23s,4 @5,2 @k,3 19 g c 1a @j,1 -11 @2,1 b @5,2 @23s,2 b @13,3 @o,3 @5,2 @253,4 c @16,2 -17 @16,2 1b @l,1 \
e @24f,2 @16,3 @1b,5 @2ec,4 5 1c 7 8 1d @6b,2 -7a @6g,4 -g @5,1 r @b,3 -e @93,8 1d @6g,8 -sssgt s @b,3 -e @6,2 @b,5 7 8 1e d -su6fu -2p @10,3 @5,1 @10,3 \
@b,3 -f @b,6 t 8 1e @1b,3 @10,7 @b,3 -f @6,1 t @b,5 1c 7 c @2c,3 -2m @1c,7 1d @93,4 t d -uldzu @2dc,3 c @2n,4 @11,7 1d @8y,2 -f -uk00t t @93,3 @5,1 s 7 c \
@2c,3 -2r @27,2 @1b,3 -su6mz @2n,3 @16,1 @ae,4 @5,1 -h -ule6z t c @2n,5 @1b,6 1e @1b,9 t e 5 1c 8 1d @8b,2 -2b @9g,7 @b,3 @9r,5 @9e,3 8 1e @7,2 -15 @c,3 \
-sssny @c,3 1e @6,2 @n,4 @5,1 @y,3 1c c @10,3 -12 @1b,9 @ae,3 @2nw,6 c @10,3 -17 @a9,2 @1b,4 t 1e f -uk07y @ae,4 @5,1 @n,3 5 1c g 8 1d @8n,1 -2d @8p,2 \
@5,2 e @a0,3 1d @8p,2 -sreoy c @5,2 e @5,2 g 8 1e @al,2 @i,2 @5,2 d @n,3 1e @g,1 -9 @i,2 @5,2 @n,3 1c g @16,3 -12 @1b,3 @a0,5 @1b,6 @2ef,5 @16,3 -18 \
@1b,3 @2f2,4 c 1e 1f -sreox -a -srew2 e @5,2 -2 @5,1 f @b,2 -uim8x 0 -uimg2 e @5,2 -2 @5,2 18 4 k 19 7 l @ig,3 -7j @2le,7 @b,3 @8d,4 @b,4 l @ig,3 @2mp,4 \
@6r,1 @2me,3 @b,3 @2le,4 @hg,3 t 7 l @ig,3 -2s @jr,7 @ir,5 @1b,7 @ig,3 @2mp,4 @82,4 @b,3 @1b,5 -i @b,2 19 7 m @2c,3 -2n @2n,9 @2o1,a 1a @1c,4 @2n,8 \
-wb7do @2pc,4 @2o1,3 t 7 m @2c,3 -2u @1b,6 u 1b @16,2 -g @16,1 u d -wclju -j @5,2 m @2n,4 @ap,4 @2c,3 1b @16,2 -f -wb7kt u @5,2 -j @5,2 e k 19 l @js,3 \
-2b @j5,7 @k3,8 @2o1,3 l @js,3 @2pc,2 @n,6 @b,3 @kq,7 t 19 m @10,3 -12 @10,6 u @b,3 @ad,2 u @2pc,6 @10,3 @2pc,8 @le,5 @n,5 u k 19 g l 1a @8v,1 -2e @8x,2 \
@5,2 @kc,3 l @k7,2 @2nh,3 1a @9p,5 l @k7,2 @2pf,3 @5,2 @2pf,4 1b @g,1 @2or,3 @5,2 @n,3 19 g m @16,2 -12 @1b,6 c m @16,2 @o,3 @1b,6 m @16,2 @2pf,2 @ln,3 \
@1y,3 m @16,2 @1y,2 @1b,6 4 k 1c 7 l @ip,3 @an,4 @ip,4 1d @hp,4 @b,6 l @ip,3 -8 @he,7 @j0,8 @70,2 u 7 l @ip,3 @80,4 @ip,4 @b,3 -g @6,2 @1b,3 @5,1 u l \
@ip,3 @1b,2 u @80,5 @j0,8 @1b,3 1c 7 m @2c,3 -2q @97,2 @2n,7 @97,1 @9c,5 -i -wclqz t m @2c,3 @9c,2 @1c,6 1d @9c,a 7 m @2c,3 -2v @2c,7 1e @1b,3 @16,1 \
@an,4 @5,2 m @2c,3 @1b,7 u 1e @16,2 -g @an,9 1c l @k1,3 @an,4 @je,4 @b,3 @jp,8 l @k1,3 @an,4 @5,1 -i -uk0f3 u @kc,8 @b,3 1c m @10,3 -13 @9p,3 @d,2 @5,2 \
1d f -wb7ry @30t,2 u @5,2 @b,3 m @10,3 @an,4 @1b,6 @i,1 -f -wb7z3 @n,4 @5,2 k 1c g l @k7,2 @an,3 @5,2 @a0,4 @k7,2 -a @jb,2 c @jb,1 f @8,2 0 @aq,4 @ka,2 \
@9f,3 @kf,5 l @k4,3 -a @o,2 @5,2 -3 @5,2 @kf,5 @b,6 1c g m @1l,2 -1i @1q,7 m @1i,2 @af,3 @m2,6 m @1i,2 -19 @1n,7 m 1e @n,4 @5,2 @n,2 d n 2 18 o @11u,4 \
@2fr,2 -6s @2ht,7 @b,3 @2up,8 8 1b @2u1,4 @n,4 @2fu,2 s @2gb,2 @e,3 -r @9,5 @8,2 -u @8,5 @123,3 @b,2 -1g @x,a @e,3 @x,d f c @1f,3 -1m @a,5 p 13 @2jk,2 \
@2,1 e @b,2 f @1z,4 x @2k4,2 @c,7 @b,3 @n,8 5 19 q 8 1a s -qxezq -2w @2vl,2 @2ea,3 @5,2 1a @2tt,9 e 8 1a @2tt,6 @5,1 -1 @2v4,2 @b,3 @2v4,9 8 1b @2v4,7 -1 \
@5,2 @b,3 0 @b,7 8 1b @2v4,a 1b @2v4,a 19 q c @2c,3 @2ij,2 @2c,6 @b,3 @2jv,8 c 1a @2h8,7 @11,3 @b,3 @1c,5 @2ij,4 c @2n,8 @10,3 @b,3 @2xr,9 @2c,3 @2ij,8 \
@b,3 @2ju,8 o @10i,4 @6m,2 -4o @74,7 -t @8,2 r @8,2 @h,3 @7l,7 11 @7m,2 @2,1 d @6g,5 8 1e p 12 @b,1 -1k @d,7 @b,3 @o,8 1e @10,3 @7r,2 @c,5 f p 11 -srf37 \
-v @2,1 @7r,6 @11l,3 @8s,3 -1h @8g,8 @b,2 @1c,8 1d @93,l f c 1e @10,3 -1m @20,8 13 @20,3 @b,3 g @2n,4 @1b,3 -uimn7 @c,6 p x @2t9,2 @b,7 5 1c q 8 1d @60,2 \
-2w @6g,7 @b,3 @6g,8 8 1d @6g,a @b,3 @93,8 q 8 1e @7r,a @b,3 @1b,9 1e @1b,a @b,3 @1b,8 1c q c @2c,3 -1h @bf,7 @2n,b c @2n,a f @b,3 0 @2u9,7 q c @2c,3 \
@2vk,5 @1b,3 @2n,b c @2n,a f @2n,8 @b,3 18 o @zx,4 @9y,2 -4g @2z8,6 14 @ge,9 1a p 15 @7y,a @b,2 @7y,8 l 1b @10,3 -1n @o,8 @1b,a 1b @1b,4 @7n,1 @10,6 p 15 \
@30q,2 @b,7 @116,3 p 16 @al,2 @e,4 @8n,4 16 @p,6 @b,3 1a @31y,4 -uimuc @31y,4 17 @k,5 @b,1 g -uin1h e m 1b @x,3 -1o @d,5 @o,3 @18,4 d @o,4 f 1b @10,3 -t \
@10,6 @1b,4 -x @b,7 k 19 q l @hy,3 -2y @69,7 @kw,a f l @i9,8 @7k,3 @b,3 @gy,7 f q l @hy,3 @30s,8 @i9,5 @323,6 l @i9,5 @8v,6 @i9,a f 19 q m @2c,3 @ai,2 \
@33f,6 @2n,5 @b,6 m @2n,5 @1c,6 @2n,c m @2c,3 -1p @2c,6 f 1b s -uin8m @1b,4 @5,1 -3 -uinfr f m @2n,8 @334,3 @nj,5 @1m,5 f o @zr,4 @8y,3 -4v @8m,8 14 \
@7x,9 1d @8y,3 @6p,6 @ak,4 @h7,5 @6p,4 l 1e @10,3 -1n @d,5 @ak,4 @o,9 1e @1b,5 @c,6 @ak,7 @b,4 @113,3 @91,3 -1i @p,8 @ak,6 @b,4 1d @91,3 -u @9c,f h @b,2 \
m 1e @10,3 -1p @o,8 @b,2 @a0,7 g 1e @1b,j @n,3 k 1c q l @i7,3 -2z @91,7 @ii,5 @9c,7 @ii,5 @6e,6 @l5,8 @an,5 @i7,3 -1o @10,7 1e @80,7 -2 @80,1 e l @i7,3 \
-p @ii,c @8b,6 1c q m 1d @w,2 -1i @11,6 f @b,3 0 @6,2 @b,5 m @2n,a @ns,3 -uinmw @3cr,4 @5,1 @3mj,5 @2c,3 -1p @10,7 @b,3 @1b,2 g @an,6 @l5,5 @10,3 @2n,5 \
@6,1 1 -uinu1 @1b,4 @5,1 g 2 18 u @14n,4 @35q,3 -7j @361,i 1a @35q,3 @2vj,9 @37c,b 1b @37c,5 d @o,6 @1b,9 e 1b @10,3 @34p,9 @1b,3 @2n5,7 @15q,3 @35q,3 \
-1g @361,b @p,7 1a v x @2m7,5 @2wu,5 @b,2 @2o6,7 e c 1b v 13 @b,1 -1m @d,7 @b,3 @1b,8 1b @1b,7 @2ou,5 @1b,6 @2o5,4 5 19 y 8 1a @2wu,4 @2m7,6 @b,3 @2vj,5 \
@2kw,3 8 1a @2kw,4 @371,3 0 @5,2 @b,3 @34p,9 8 1b @37c,a @b,3 @2wu,8 8 1b @2jk,a @b,3 @1b,8 19 y c @2c,3 @2m7,2 @2n,g f c @2c,3 @1c,8 @2n,c c @2c,3 \
@37c,7 f @b,3 1 @2ou,7 c @2c,3 @2ou,8 @2n,b u @168,4 @91,3 -4r @9c,i 1d @9c,4 @80,8 11 @80,9 8 1e @10,3 -1l @80,8 12 @80,2 1g @3,1 d @2,1 7 @e,2 8 @e,2 \
1e @13,3 @83,5 @aq,5 @o,2 @1f,2 7 @q,3 @2uo,4 @16n,3 @97,3 -1h @8v,8 @b,2 @8v,8 1d @97,3 @2vp,2 @2wc,7 @9i,7 @b,3 c 1e @10,3 @2zn,2 @2y0,6 @b,3 @2wd,8 1e \
@1b,e @2yy,5 @b,3 5 1c y 8 1d @at,a @b,3 @9i,9 1d @86,a @b,3 @at,a 1e @86,7 @10,3 @b,3 @86,7 f 8 1e @1b,a @b,3 @1b,8 1c y c @2c,3 -1h @2n,9 @2x0,3 @2w0,3 \
-1 @2x0,2 c @2c,3 @9i,8 @2n,c c 1e @v,2 @3aa,4 @10,4 @b,3 @2x0,2 @1b,7 @2c,3 @1b,8 @b,2 -sq33k @2yb,4 @5,1 @2yb,3 18 u @16n,4 @362,3 -4j @6q,5 @36d,9 \
@63,4 1a @36d,9 @6q,3 @36d,a l 1b @10,3 @3fo,4 @81,5 @b,2 @81,7 @iu,3 @1b,9 f @b,3 -w @81,7 @16q,3 @362,3 @ao,2 @e,6 @36d,b 1a @36d,a @3ib,4 @1c,2 @n,3 g \
@b,2 m 1b @10,3 -1q @o,8 @b,2 @20,7 f 1b @10,3 @lt,2 @1b,b @b,6 k 19 y l @ij,3 @37o,5 @92,3 1a @81,a l @iu,5 @34q,6 @iu,c l 1b @v,2 @37o,4 @34q,4 @b,3 1 \
@351,7 l @lh,5 @1b,6 @b,2 @81,3 @351,4 @lh,4 m @2c,3 -1h @11,7 @2n,4 @b,4 -3 @5,2 m 1a @w,2 @1c,4 @92,2 -sq3ap @2n,3 @1c,2 @6,2 @b,5 y m @2c,3 -1p @1b,6 \
e @b,3 @37o,9 @2c,3 -s @10,7 @2n,4 @b,6 g u @16t,4 @91,3 -4z @a0,8 @9c,7 @7d,2 @lh,3 @91,2 @hd,5 @c,3 @an,5 @8n,6 l 1e @an,5 @a0,7 @an,9 @io,3 @10,2 \
@80,9 @an,9 @16t,4 @91,3 -1i @9p,7 @b,3 -x @p,6 g 1d @9c,5 @n,7 @b,2 @n,5 @an,4 1e @an,l g 1e @10,3 @ex,2 @10,6 @1b,4 -uio17 @b,6 k 1c y l @id,3 -34 \
@6e,7 @b,3 @9c,9 1d @80,8 @5,2 @b,3 @6p,2 @3ed,5 f y l @id,3 @80,7 f @b,3 @1b,9 @id,3 @80,5 @3fd,3 @io,4 @8b,7 1c y m @2c,3 -1i @2n,i m @2n,4 @1c,6 @2n,6 \
@an,8 @2c,3 -1q @2n,c g @by,4 g m @2n,8 @10,3 @2n,a g"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block044
