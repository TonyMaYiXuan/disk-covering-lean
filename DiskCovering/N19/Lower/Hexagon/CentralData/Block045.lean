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

/-! Deterministic central-range partition subtree with 2122 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block045
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(6023 / 6400), (3 / 16), (267857142857 / 500000000000)], ![(3131 / 3200), (1 / 4), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6504, "1a 1 7 w 2 76epz5rz cre66i9s 0 1w9 1z4 1 d 1s 2 vj5iyvt 1lf9rta8 0 irv jr4 1 p 3k 2 1du3gt55 2jvmu3nk 0 11d3 13i8 1 1d 74 2 6vn3w71b @r,1 2 \
p2l2sft 19xtf1ts 1 1f 74 0 11qd 13i8 2 73bz3gf7 @c,2 71slnlqt @3,2 74vcjb3l @3,1 1 r 3k 1 1h 74 1 1j 74 0 j55 jr4 0 123n 13i8 0 12gx @r,2 3oa3va8r \
6dp3394w 2 q5chhih @13,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7a95ksgx @10,2 7bsj0n5b @3,2 78ps4xsj @3,2 7fmym9u9 @3,2 7e3l6f5v @2i,2 22jj 270g 2 \
qoq6u1t @r,1 0 ezd fsw 0 23a3 @9,2 7h6c24in @i,2 xjtx0wb @x,2 3qz0e0xf @19,1 1 f 1s 1 t 3k 1 1l 74 1 1n 74 1 v 3k 1 1p 74 1 1r 74 0 1 2 3 4 5 6 7 8 9 a \
-uikuy 12m -uil23 t a -wb6ze -i @5,2 9 @6,2 -e @b,4 -j -wb76j t 8 9 b -uil98 -7 -uilgd s @5,2 -h @5,2 @b,3 -e @6,1 u @5,2 -j @5,2 7 8 c @v,2 -2u @1b,5 \
@10,2 @b,3 -f @6,2 @b,5 8 c @1b,9 t @b,3 -f @1b,3 -wb7do @1b,3 6 7 d @2c,3 -2n @11,7 @2n,4 @b,4 @2n,2 u d @2n,5 t @11,2 -i @5,2 9 @6,2 @2n,2 @b,4 -wb7kt \
u 7 d @2c,3 -2w @10,7 @2n,5 u @1b,6 c @v,2 @1b,6 @10,1 t @b,3 -e @16,2 @2n,3 @5,2 e 5 6 8 9 f -uilni -2c -uilun t @5,2 -i @5,2 @b,3 -d @b,7 8 c @7,2 -19 \
@c,4 -h @5,2 @b,3 -e @n,6 u 6 d @10,3 -11 @8,2 @5,2 -j @5,2 @b,3 @o,2 @b,6 d @1b,8 @10,3 @1b,7 -wb7ry @b,3 5 6 g 8 -uim1s -2e 9 @3,1 r @2,1 b 8 9 -sq04i \
-a -uim8y c 9 @3,1 g @2,1 b g 8 c @g,1 -19 @2,1 c @5,2 g @n,3 c @g,1 @n,3 @5,2 @n,2 c 6 g d @16,2 -11 @j,2 @5,2 h @5,2 d @16,2 @1b,7 c g d @16,2 -1a @i,2 \
@1b,4 c d @16,2 -9 @1t,2 @5,2 h @5,2 4 5 h 7 8 i @66,2 -7o @7x,7 @b,3 @7x,5 @99,4 i @7x,a i @7x,9 t 7 8 j @v,2 -2v @7m,7 @b,3 -g @b,7 8 j @7x,9 u @b,3 -f \
@7x,7 h 7 d @2c,3 -2p @11,7 @b,3 @99,9 @2c,3 -7 @27,2 @1c,5 @b,3 @1c,8 7 d @2c,3 -2x @2n,a @1b,9 @2n,4 @10,7 @2n,5 v @5,2 -k @5,2 e 5 h 8 i @ak,9 u @b,3 \
@9x,8 8 j @99,a @b,3 -f @9w,3 @99,4 h d @10,3 -12 @d,7 i @6,2 @o,5 -j -wb7z3 v d j @7,2 -1a @c,7 @b,3 -f @6,1 @b,6 5 h g 8 i @8i,1 -2f @8k,2 @5,2 @a0,4 i \
@8p,4 @5,2 @9c,4 8 j @an,3 b @5,2 @9c,3 8 j @9z,4 @5,2 @n,3 h g d @16,2 -12 @1b,7 d @1b,4 c @1b,6 d @16,2 -1b @n,2 @1b,5 d @1b,a 3 4 k 6 7 l @ia,3 -7c \
@6f,7 @b,3 @6q,2 v @5,2 -k @b,2 l @ia,3 @6q,8 @il,4 @81,8 l @ia,3 -2y @1b,7 @il,b l @il,4 @10,6 v @b,3 @9c,8 6 7 m @2c,3 -2q @2c,6 v 9 a -y3t3u @2n,4 \
@5,1 -l @5,2 m @2c,3 -6 @2n,a @9d,7 w 7 m @2c,3 -31 @10,4 @1b,3 c @6,2 @db,2 @b,4 -y3taz v m @2c,3 @1b,7 @2n,4 -g @16,2 @ao,6 k 6 l 9 @8a,2 -2d @8q,5 \
@5,1 v @b,3 @9d,2 v @8q,4 u l c @9d,9 u @b,3 -e @9d,7 6 m @10,3 -11 @8,2 @5,2 -k @5,2 @1b,4 @b,4 @o,3 m @10,3 -1c @c,7 @b,3 @n,5 @y,2 w k 6 g l @jv,2 -2g \
@8l,2 @5,2 @8q,3 l @k0,7 @jd,3 g l @jv,2 @9d,3 @k0,3 -wb868 c l @k0,9 c 6 g m @g,1 -12 @2,1 t m @10,2 2 @d,2 -wb8de h @e,3 -11 @e,3 @r,2 2 @c,1 @e,3 4 k \
h 7 l @hv,3 -7n @8j,4 @67,3 @i6,7 @6i,4 l @i6,5 @gk,6 @i6,5 @b,6 7 l @hv,3 -30 @7i,7 j @7i,a l @hv,3 @7i,8 @b,3 @7i,2 @8t,6 h 7 m i @w,2 -2s @11,7 @b,3 \
-g @6,2 @8u,6 @2c,3 @1c,2 @2n,d -y3ti4 @2n,4 m @2c,3 -32 @v,1 w @b5,3 @5,2 @2n,4 @1b,8 @2n,5 @10,5 w j @6,2 @a5,4 @5,1 -l -y3tp9 w e k h l @j7,3 -2d \
@87,6 @ji,5 @8i,7 l @j7,3 -1b @9h,7 @ji,5 @n,6 h m @10,3 -12 @97,7 @1b,8 @b,3 m @10,3 @a5,5 @c,3 @b,3 -g @6,2 @a5,6 h g l @jd,2 -2g @9d,2 @2,1 @8,3 @8j,1 \
3 @jf,5 @8o,2 g l j @g,1 -1b @2,1 b @2,1 h l @j7,2 @k,2 b j @94,2 @k,2 @9l,4 -13 @9l,3 @a,1 3 @2,1 t @9w,5 s @b,5 n 2 3 o @zx,4 p -sq0ir -6m -sq0px t \
@5,2 -h @5,2 @b,3 -d @b,3 -uimn7 @b,3 8 c @c,2 -19 @c,4 -i @5,1 u c @6,2 -e @6,2 @b,3 -uimud @zx,4 @8,2 -11 @10,5 @d,1 t @b,3 -d @j,2 @o,5 d @10,3 -1b \
@c,7 @b,3 @n,5 -j @5,1 v 5 6 q 8 9 -sq147 -2k @2,1 c @5,2 g r -sq146 c -sq1bb f 8 9 s -sq1ig -q -sq1pl e @5,2 -2 @5,2 @b,3 3 @b,7 q 8 c @v,2 -1o @v,1 e \
@5,2 -2 @5,2 @b,3 2 @16,2 @5,2 -3 @1b,3 c @1b,4 f @5,2 -3 @5,2 @b,3 2 @b,7 6 q d @29,2 -1g @29,5 @8,2 2 -uin8n c d 9 -sq1ih -b @p,2 c @p,2 @8,2 2 @2,1 c \
q d @1u,3 -1b @1u,3 -uin8m @1u,3 c @u,1 @w,4 @1o,3 -b @1z,8 @z,2 @17,5 o @wc,4 @4l,2 -4y t -sq0pw t -sq0x1 f @8,2 -w t -uimuc @8,3 @h,3 -s @5i,7 8 j @7,2 \
-1a @l,5 @t,6 -uin1h f @h,3 @t,8 h d @16,3 -12 @d,7 @b,3 -e @6j,2 @6o,5 d @10,3 @7b,8 @b,3 @n,8 5 h q 8 i @44,2 -2k @69,6 f @b,3 1 @69,8 i @69,a @b,3 \
@69,8 q 8 j @v,2 -1p @10,7 j @5l,2 @7k,4 @5q,2 -uinfr f 8 j @1b,a @b,3 @1b,8 h q d i @w,2 -1h @11,7 i @6r,5 @26,3 @6r,7 g i -uinmx 1 @2,1 d q d @20,3 -1c \
@u,1 g @r,1 -3 j @3,1 @5,2 d d j s -uinmw @w,4 @5,1 -3 -uinu1 f j @u,1 2 @2,1 c 3 o @t9,4 @4v,2 -42 @cb,7 @b,3 @5b,8 l @cy,3 -1c @d9,i 6 m @ek,4 @10,7 \
@1b,b m @1b,5 @c,3 -k @5,1 w @fv,4 @b,3 -wb8rn @b,3 k 6 q l 9 @3d,1 -2l @4b,2 @5,2 h @5,2 l @c3,3 @39,2 9 @3,1 @4c,2 c q l @bp,2 -1c @i,2 @5,2 @n,4 c \
@g,1 -a @i,2 @5,2 h @4x,2 6 q m @16,2 -12 @1b,4 @5t,2 c m @16,2 @1b,9 m @16,2 -1d @i,2 @m,2 m @13,2 @60,3 @j,2 o @o9,4 @2w,2 -4e @b3,i l @as,3 @3u,5 @c,2 \
w @b,3 -f @6,2 @45,5 h m @10,3 -13 @d,7 i @4d,2 @o,4 @4i,4 m j @7,2 -1d @c,7 @b,3 -f -wb8yt @b,4 @5,1 x k h q l @3n,2 -2m @37,2 @5,2 @3u,3 l @3n,2 @3u,3 \
@5,2 @55,5 @97,2 @55,3 @5,2 @55,4 @91,2 @55,3 @5,2 @n,3 h q m @14,2 -13 @4i,5 @e,2 @9m,3 @k,2 q m @c,1 -11 @2,1 u m @d,3 u 2 3 u @ok,4 v w -sq1wr -6z \
@2,1 e x -sq2b0 f -sq2i5 e @b,3 -v @b,6 f 9 v y @a,1 -r @2,1 f @c,2 e @c,2 @b,3 -w @b,7 8 c @10,3 -1p @o,8 @b,2 @o,5 @1m,3 c @1b,8 @1n,3 @1b,5 @1y,6 6 d \
9 v z @c,1 -1g @p,8 @b,2 -x @b,7 9 v @1b,2 -sq2b1 u @5,2 -i @5,2 d c @o,3 -1b @1d,4 g @z,d c @u,2 -s @u,1 v @z,5 5 6 10 8 9 11 -qxgku -2p -qxgrz e 11 \
-sq2pa -2 @5,1 f 9 @6,2 3 -sq2wf @b,4 @5,1 f 8 9 12 -qxgz4 -s -qxh69 e @5,2 -2 @5,1 f @b,3 3 @6,2 @5,2 -3 @5,2 10 8 c @v,2 -1p @1b,5 @10,2 @b,3 2 @6,2 \
@1b,6 c @1b,a c 12 -sq33k @1b,4 @5,1 -2 -sq3ap f 6 10 d 9 -sq2pb -1g @y,2 c @y,2 @8,2 3 @2,1 c d 9 @n,2 -d @s,2 -sq33l -2 9 @3,1 i @2,1 d 10 d c @j,1 -1c \
@l,2 @5,2 i @2,1 d d c @g,1 -d @2,1 c @5,2 @n,3 u @qe,4 @77,3 -4n @6k,7 @7i,b i @7i,e @5u,8 8 j @10,3 -1q @o,8 @1b,4 @6t,6 j @10,3 -s @75,8 @1b,9 g h d i \
@7j,3 -1i @e,2 @75,1 g @8,3 -i @1k,7 i @7r,7 -j @5,2 d j @o,3 -1c @w,a @8,1 f j v -uio17 -d @t,3 @5,1 @t,3 5 h 10 8 i @5v,2 -2p @89,7 @b,3 @8k,2 @79,3 -3 \
@79,3 i @66,2 @79,2 @6y,6 @b,3 3 @6,1 e @b,5 10 8 j @v,2 -1q @89,7 @b,3 @8k,9 j @1b,3 @v,2 @10,5 @b,3 2 @6,2 @7s,2 h 10 d @7h,2 -12 @7o,2 @5,2 @7o,4 \
@7h,2 @7o,2 @5,3 @8b,5 j @g,1 -1d @i,2 @5,2 @n,4 j @n,4 @5,2 @n,3 3 u @r5,4 @50,2 -46 @dv,7 @b,3 -c @b,6 v l @dj,3 -1d @dj,7 c @5a,7 @n,3 6 m 9 @8,2 -12 \
@5n,6 w @b,3 -d -uiofh @b,4 @5,1 w m @10,3 -1e @c,7 @b,3 -e @6,2 @b,5 k 6 10 l @ca,2 -2s @39,2 @5,2 @3e,3 l @c7,2 @3e,3 @cc,6 l @c7,2 @41,2 @cc,3 @43,2 c \
l @cc,4 @ch,3 @43,2 d 6 10 m @16,2 -13 @16,2 @n,2 m @d,1 0 @2,1 w 10 m @x,2 @5q,3 -uiotr @e,6 u @qt,4 @2f,2 -4i @3i,7 @b,3 @2v,7 v l @9s,3 @4t,4 @37,4 \
@b,3 @3i,8 h m @10,3 -13 @46,7 @1b,5 x @5,2 -k @4t,3 @10,3 @4t,2 @10,3 @c,2 x @b,3 -f @n,6 x k h 10 l @4m,2 @4t,3 @8u,5 l @8u,b l @8u,4 c @5,2 j @3u,1 c \
l @4m,2 -c @i,2 @m,2 h 10 m @d,1 -q @2,1 w @49,3 -uip81 @4n,3 @9,1 -12 @b,3 @9,1 @b,3 1 2 13 4 5 14 7 8 15 @1nq,2 -hs @1xk,7 @b,3 @28j,9 15 @1xv,7 @29j,3 \
@b,3 @1xv,7 v 7 8 16 @277,6 -wclju @10,3 16 @6,2 @1qc,4 @b,4 8 16 @20h,a @b,3 @1z6,8 14 7 d @2c,3 @1z6,2 @2n,9 @28j,9 @2n,5 @1p1,3 @11,3 @2n,c d @2c,3 \
-2z @2c,6 v @b,3 @3y,4 @b,4 d @2n,a v @b,3 @1ro,5 @b,3 e 5 14 8 15 @29u,a 15 @28j,7 @b,3 8 16 @7,2 @29u,2 @1zt,5 u @b,3 @1p1,7 u 14 d @10,3 @1p1,2 @1zj,6 \
@1b,4 @1q0,7 d @10,3 -1a @10,7 @1b,a v 5 14 g 8 15 @29u,4 @5,2 f @5,2 8 15 @28j,4 @5,2 f @29u,4 16 @29u,4 @5,2 @29u,4 16 @n,4 @5,2 @n,3 14 g d @16,2 \
@29u,2 b 15 @1qd,2 @1qh,2 d @1b,7 @29u,5 16 @1qf,3 c @5,2 @n,4 @1b,6 -wb8de @1r2,3 4 5 17 7 8 18 @69,2 -7u @6e,5 -wclqz u @b,3 @6p,6 @b,2 8 18 @276,a \
@b,3 @an,a 19 @v,2 -2y @v,2 @10,4 v @b,3 -h @6,2 @1b,6 19 @1b,6 -wcly4 @10,3 @b,3 -h @80,3 @b,4 17 7 d @2c,3 -2t @11,7 @2n,4 @b,4 -k @5,2 d @2n,a v @b,3 \
@210,8 7 d @2c,3 -30 @10,7 @2n,5 w @1b,6 19 @27,2 @1zo,4 @5,1 @20o,3 @b,3 @1b,4 @b,3 w e 5 17 8 18 @89,2 -2c @9c,4 -i @5,2 @b,3 @1xq,2 @8p,6 8 19 @9c,9 v \
@b,3 @n,8 17 d @10,3 -14 @d,7 @1b,b d @1b,m 5 17 g 8 18 @an,4 18 @8p,4 8 18 @8p,4 @5,2 @an,5 19 @g,1 -1a @i,2 @5,2 @n,4 19 @n,4 19 @9a,1 f @2,1 d 17 g d \
@16,2 -14 @20z,4 d 18 @1zn,3 c @5,2 @20z,4 d @13,2 @ak,3 @k,3 @10,2 @k,2 @5,3 @15,3 13 4 k 14 7 l 15 @25s,2 -7m @28v,7 @b,3 @268,7 w l @ii,8 @6k,3 @ii,5 \
@2a6,8 16 @v,2 -31 @27j,4 @278,3 @b,3 -h @b,7 l @i7,3 @28u,8 16 @27j,7 @b,3 14 7 m @2c,3 -2u @28v,7 @2n,5 @b,6 m 15 @w,2 @2n,2 @11,5 w @b,3 -h @28q,2 \
@b,3 @5,2 7 m @2c,3 -33 @3n,7 @2n,8 @1b,4 @2c,3 -6 @10,7 @b,3 @1b,8 e k 14 l @jj,3 @2a6,5 @27x,3 @b,3 @288,7 @40,3 @2a6,7 @8w,3 @b,3 @n,7 w 14 m @10,3 \
-13 @d,4 -l @1b,7 x @b,5 m @10,3 @2a6,2 @10,6 16 f -y3twe @1b,4 @5,1 @n,2 x k 14 g l @8i,1 @2a5,2 s l 15 @94,4 @2j0,3 @e,2 -10 @e,3 @ja,2 @e,5 14 @29j,3 \
-s @29u,c @b,6 4 k 17 7 l 18 @53,2 -7u @2fe,7 @b,3 @9h,9 18 @6u,9 @hc,3 @86,2 @5j,6 v 7 l 19 @2h0,a @b,3 @6u,7 x l 19 @1b,3 @6j,7 @b,3 @6u,8 17 7 m @2c,3 \
-2w @1c,7 @b,3 @1c,2 x @5,2 -m @5,2 m @2c,3 @86,5 @2i1,2 x @b,3 @1c,5 @b,3 7 m @2c,3 -35 @10,4 @2n,e m @2c,3 @9h,8 @2n,5 x @2jn,7 17 l @id,3 @9h,2 @7j,6 \
@io,5 @8h,5 @40,3 @86,a 19 @81,2 -h @86,4 @b,3 17 m 18 @8,2 @jz,2 x @8j,5 @b,3 @o,2 @b,4 -y3u3j @2o,3 @7,2 -1d @10,5 @c,1 @1b,4 -g @i,2 @n,5 k 17 @9h,7 \
@8o,5 @9e,6 @9,1 4 @2,1 s 17 @9b,f -y3uao @b,3 @n,2 t n 2 13 o @yo,4 @1y0,2 -6o @2b5,2 u -uin1h e @2bd,5 @8,2 f @h,3 -t @2c6,8 16 @2c6,5 @l,3 @8,2 -x \
@8,5 @h,3 @t,8 @z0,3 @2c6,a @b,3 @2c6,9 @10,3 @2c6,2 @c,6 @b,3 @20f,2 @b,5 w 5 14 q 8 15 @28k,2 -2l @29j,4 -2 @29j,2 @b,3 1 @6,2 @29u,4 @zn,3 @29k,2 -r \
@29p,4 @2jf,2 f 15 @28z,2 1 @294,4 -2 @294,2 q 8 16 @v,2 -1q @10,7 @b,3 @1b,7 f 8 16 @v,2 @2c6,4 @10,2 @5,2 @b,3 1 @16,1 g @2af,5 14 q d 15 -uin8n -1i \
@214,2 @5,2 @21s,3 d @20,3 -b @p,2 -uinmx -3 15 @270,3 c q d 16 @j,1 -1b @l,2 @5,2 @q,4 16 @235,3 @5,3 @n,2 d o @v3,4 @4c,2 -4n @61,4 g @8,2 -y @8,2 v \
@69,2 @h,3 -u @59,7 8 19 @5l,3 @l,5 @72,3 @f,2 @e,3 -g @q,4 @6m,2 @vc,4 @8,2 -14 @61,7 18 @26r,4 @2b9,3 @6z,4 @1e,4 @c,6 w 19 @6,2 @1b,2 @26r,5 w 5 17 q \
8 18 @58,2 -2k @5o,7 18 @3q,1 1 @3s,2 8 18 @4i,5 @57,5 @b,3 @5i,3 @4t,2 q 8 19 @x,2 -1b @12,7 19 @12,5 19 @r,2 -a @x,2 @12,4 g 19 @2bk,3 c 17 q d @1r,2 \
-14 @2hd,2 @5,2 @5o,4 18 @286,4 @5,2 @5o,3 q d @1c,2 @28t,3 @5,2 @n,4 @16,2 @n,2 @5,3 @6y,3 13 o @qx,4 @45,2 -49 @2bj,4 @4h,3 15 @2bj,a l 16 @7,2 @2cu,4 \
@4s,4 @b,3 @5f,6 @4s,2 @qx,3 @8,2 -14 @2bw,7 @b,3 -g @6,2 @5g,5 m @10,3 -1d @n,6 @1b,5 @n,4 -l @5,2 k 14 q l @aa,2 @2cu,2 @ak,3 @2c7,4 @a7,2 @41,3 @ac,4 \
d q l @a7,2 @2go,5 l @a4,2 @2c6,5 14 @2c7,3 -s -wb9d3 @2c7,3 3 @2c7,2 q m @9,1 -12 @b,5 -wb9rd u o @lx,4 @23,2 -4h @8b,7 @99,4 @3h,7 l @8y,3 @36,8 @b,3 \
@n,8 @lx,3 @8,2 -15 @3j,7 @b,3 @4h,7 @lx,3 @7,2 -1e @n,7 @ak,4 @6,1 y @4h,6 17 q l @8d,2 @4h,3 @34,1 h l @8a,2 @3u,2 @2ki,2 h q l @87,2 -11 @f,1 @h,4 \
@3w,4 17 @3x,3 -t @2,1 v @2gf,3 @3x,1 v @48,7 @9,1 @48,2 v 2 13 u @m5,4 @26b,3 -73 @26m,c @b,6 15 @26m,j @b,3 8 16 @27x,5 @o,7 @b,2 @o,8 16 @10,3 -t @c,7 \
@1b,4 -uio17 @y,5 g @n5,3 @26t,3 -1j @271,5 @21d,4 15 @1w7,3 @21o,5 @1wn,2 d 16 @1xi,4 @1xu,6 @b,3 @1xi,8 5 14 10 8 15 @25u,2 -2r -sq2wf g @27a,5 @b,3 \
@27l,7 @n8,3 @26a,a 15 -sq33l 2 @1wp,3 8 16 @p,2 -1c @274,7 16 -sq2pb 2 @1xi,2 8 16 @u,2 -c @z,7 16 @z,4 14 10 d 15 @21u,4 @5,2 h @5,2 d @1i,2 @1xp,3 \
@5,2 @276,5 @1c,2 @276,3 @5,2 h -uiotr d d @16,2 @n,3 @5,2 @2fh,5 @mn,3 @5y,3 -4r @2d8,7 @69,4 @5m,7 18 v y @a,1 -u @2,1 @69,5 g @b,3 -y @b,3 -uiofg @b,3 \
8 19 v w @b,1 -1s @o,8 @b,2 @o,8 19 @5p,2 -u @22z,4 @6h,3 @ne,3 @8,2 -14 @d,7 @b,3 @6i,8 d @10,3 -1d @n,7 @b,3 @75,9 17 10 8 18 @75,9 g 18 @4j,1 1 @60,3 \
18 @4j,4 @5,2 h @2,1 e 10 8 19 @o,2 -1d @o,2 @l,1 -2 19 @5w,4 8 19 @248,3 e @5,2 @q,2 d 17 10 d @19,2 -14 @j,2 18 @5v,1 i @5x,3 @19,2 @o,3 @5,2 @6k,5 19 \
@g,1 -1e @i,2 @m,2 d @13,2 1 @f,2 -uip81 i 13 u @mq,4 @31,2 -3z @28g,7 @b9,4 @3h,7 l @ay,3 @27g,5 @c,3 @b9,b @mq,3 @5f,4 @d,6 @1b,5 @284,6 m @10,3 -1f \
@28r,7 @b,3 @28r,2 y @5,2 -l @5,2 k 14 10 l @aa,2 -2t @38,4 l @a7,2 @38,3 @2ct,2 10 l 16 @27q,3 @h,2 j l @283,4 @w,2 @284,2 -r @284,6 x @b,3 -13 @b,4 1 \
@n,2 u @mh,4 @1u,2 -4m @2x,7 @8c,8 @2l,3 l @81,3 @48,7 x @b,3 -g @3k,4 @b,3 @mh,3 @8,2 -16 @3x,6 y @b,3 @o,2 @3l,6 m @10,3 -1g @c,7 19 v -wba5n @n,4 @5,1 \
@y,3 k 17 10 l @2z,1 @47,2 v l @31,4 @b,3 @2br,3 @b,5 @n,2 @3o,2 -s @n,2 @3o,2 2 @2ce,5 @3z,5 @b,3"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block045
