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

/-! Deterministic central-range partition subtree with 2884 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block012
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1109 / 1280), (1 / 4), (267857142857 / 500000000000)], ![(723 / 800), (5 / 16), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8859, String.intercalate " " [
  "1x 1 9 w 2 76epz5rz cre66i9s 0 8qp 9vk 1 h 1s 2 vj5iyvt 1lf9rta8 0 har jr4 1 x 3k 2 1du3gt55 2jvmu3nk 0 yev 13i8 0 ys5 13i8 1 1t 74 1 1v 74 2 73bz3gf7 \
@x,1 2 71slnlqt @3,2 74vcjb3l @3,1 1 z 3k 1 1x 74 1 1z 74 0 ho1 jr4 0 713 7wg 2 p2l2sft 19xtf1ts 0 zip 13i8 2 6vn3w71b @r,2 w7dnnjz @1l,1 2 3oa3va8r \
6dp3394w 2 q5chhih @f,1 2 1sziur43 36ujjmkg 2 wvlsc85 @c,2 7bsj0n5b @i,2 7a95ksgx @3,2 78ps4xsj @2f,2 1yur 270g 0 e8t fsw 0 1yhh 270g 2 7fmym9u9 @f,2 \
7e3l6f5v @3,2 qoq6u1t @1c,2 1wn3 @i,2 1x0d @3,2 dvj @l,2 1xqx @l,2 7h6c24in @i,2 xjtx0wb @19,2 3qz0e0xf @1l,1 1 3v e8 1 3t e8 1 3x e8 1 3z e8 0 1y47 270g \
1 3n e8 1 3p e8 1 3r e8 1 3l e8 2 1ubz44gf @29,1 1 j 1s 1 11 3k 1 21 74 1 23 74 1 13 3k 1 25 74 1 27 74 1 41 e8 1 43 e8 1 45 e8 1 47 e8 1 49 e8 1 4b e8 1 \
4d e8 1 4f e8 0 1 2 3 4 5 6 7 -pbrbv wt 8 -pad5p 1g @2,1 o @8,2 -1h @8,2 1h @2,1 n 6 7 9 -r2yvv -1h @2,1 o 9 a -r1kpp u @2,1 b @5,2 c @2,2 @h,3 -1u @h,3 \
b @h,3 c @5,2 c -r2za5 b c 5 6 8 a -p8yzj -1i -padjz c a d -p8yzi c -p8z6n r d -padjy -f @5,2 8 b @f,1 -13 @h,2 b @c,2 @h,6 -padr3 r 6 9 a d -r06ji -12 \
-r06qn q d -r1l3y -e @5,2 a @6,4 r @5,2 -f @5,2 9 b @7,2 -14 @c,5 -r1lb3 r @b,3 -e @6,2 @b,5 5 6 e 8 -p8zds -2c @2,1 p 8 -p8zky 1 @2,1 p @b,3 -q @2,1 o \
@b,2 2 @b,2 6 e 9 -r06xs -q @2,1 p 9 -r074y 1 @2,1 q @b,3 -s @b,4 2 @2,1 p 4 5 f @4x,2 -6k 8 -pbrq5 1h @2,1 o 7 -pd5wb -1i @8,2 1i @2,1 n f @4o,3 -1i \
@4o,3 g @4h,1 u @2,1 c @5,2 @4o,2 c 7 9 -r4dgb -1u @2,1 n 9 h @a,1 v @c,2 @5,2 @h,3 c 5 f 8 g @4m,1 -1i @4l,3 @4g,2 g @4m,5 @5,5 8 h @7,2 -13 @c,7 @b,3 \
@n,8 f 9 g @4b,2 -13 @4g,7 @b,3 @4r,8 9 h @5e,3 @7,1 s @5,2 -g @5,2 @b,3 @i,3 @5e,6 f e 8 -pady8 -2b @2,1 @53,6 @b,3 -r @2,1 p 8 -pae5e 2 @2,1 p f e 9 \
-r1li8 -r @2,1 @53,4 g @54,2 @2,1 d @e,3 -14 @e,3 -r1lpe 2 h @3,1 p @2,1 d 3 4 i 6 7 j @52,1 -6z @54,2 j a k -r1kpo u -r1kwt s @5,2 -g @5,1 r @b,3 -e \
@6,2 @b,4 s @t,3 -2n @t,3 b @d,2 v @i,7 @b,3 -f @b,3 -r2za4 @5,3 6 7 l a @t,1 -2l @2,1 b a -su6fv d @2,1 b l @1i,3 k @10,7 a k -sss9o -f -sssgt s @5,2 -g \
@5,2 7 l b @x,1 -2p @2,1 c b @x,1 c @2,2 l @1o,3 @z,2 s @1o,2 @1z,5 -su6u4 @z,4 @5,1 -h @5,2 c i 6 j @bm,3 -29 @ba,4 -g @5,1 s @b,3 @bs,2 @67,4 @5,2 j \
@bm,3 -15 @6j,7 @b,3 @6e,2 @b,6 6 l @10,3 -13 @10,5 @d,2 a d -sssny -f -srean s @5,2 -g -sssv3 s l @1b,d @n,2 @i,2 @n,5 i 6 e j @c8,1 -2c @ca,2 j @77,2 a \
@77,5 @e,2 -15 @77,2 j b @cp,3 c @5,2 e @5,2 6 e l a @j,1 -13 @2,1 c a -srehs e @2,1 c l @10,2 -a @j,2 a -sreoy e @2,1 c e l b @16,3 c b @l,1 d -sst28 c \
l @16,2 @n,2 d b @l,1 d @2,2 4 i f @7r,3 -76 g @7s,2 @6z,2 j g @5q,2 @5v,6 -r2zh9 s @b,3 @61,3 @b,5 7 j @e1,1 -2o h @3,1 o @2,1 c j h @w,3 @g,2 @l,4 r \
@b,3 -f @b,6 s f 7 l @1r,2 -2o @7r,2 g m -su6fu c -su6mz t @5,2 -h @5,1 s l @1r,3 -7 @1r,4 -h @22,4 @7x,2 -su719 @7x,3 -g @5,2 7 l @20,2 -2p @2,1 b h m \
-svl0a @15,3 -svl0b -h l @1x,3 l @1x,7 h @12,7 -h @5,1 t c i f j @f7,3 -2a @71,7 @b,3 @8c,8 j @f7,3 @7o,4 -r2zoe @fi,8 @b,6 f l @gt,5 @1b,8 @8c,9 l @1b,d \
-su78e @n,4 @5,1 @n,2 t i f e j @7d,1 -2d @8l,3 @g4,2 3 @7x,2 @5,2 d @92,4 @f,1 @92,4 @g7,2 3 @2,1 c @5,2 d @5,2 f e l g @h,1 -13 @8f,2 g @8d,1 @8f,2 d l \
@10,2 -a @j,2 g @92,2 n -sst9d c -srew2 e e l h @o,1 -1k @2,1 d h @q,3 c l @19,2 -9 @1e,3 -sst9e e @2,1 c o 2 3 p @r0,4 q -p7ler -6m -p7llx q @5,2 -d \
@5,2 @b,3 @6,3 q -p8zz7 -e @5,2 8 b @7,2 -13 @c,6 r @b,3 @6,3 @5,2 -f -p906d @rc,4 q -qysyr -12 -qyt5x q q -r07j7 -e @5,1 r @b,3 @6,3 @b,5 9 b @7,2 -15 \
@c,5 -r07qd r @b,3 @n,5 -f @b,2 5 6 r 8 a -p7m07 -2g @2,1 d @5,2 d @2,2 8 a -p7meh -d @2,1 d @5,2 d @2,2 r 8 b @g,1 -14 @i,2 @5,2 @n,4 b @g,1 -c @2,1 c b \
s -p7meg e -p7mll d @5,2 -1 @5,1 e 6 r 9 a -qytk7 -1g @2,1 c a t -qytk6 e -qytrb d @5,2 -1 @5,1 e 9 a s -qytyg -q -qxfl5 e @5,2 -1 -qyu5l d @b,3 1 @b,1 d \
@b,4 e r 9 b @v,2 -1i @10,4 0 @5,2 @b,3 @6,2 e @1b,4 d 9 b @v,2 -p @16,2 @10,5 @b,3 0 @6,2 @1m,5 p @si,4 @5k,2 -4e @5k,1 @60,4 @5p,2 @b,3 @6,3 @60,5 8 h \
@6n,3 @n,7 @b,3 @n,8 f 9 g @5k,2 -13 @5k,2 @60,5 @b,3 -e u -r07qc r -r07xh e @8,2 -t @8,2 s @8,1 d 9 h @a,2 -1i @t,7 @b,3 @t,d e 5 f r 8 g @65,1 -2u \
-p90kn c @5,2 d t -p90km d -p7m7b d 8 g @6d,1 -p @67,2 d @6c,2 g @6,2 0 @6i,4 @5,3 r 8 h @x,1 -1h @2,1 d h @x,3 -p90rr @12,3 -1 @5,1 e 8 h @p,2 -p @7c,7 \
@b,3 @15,4 -p90yw @b,3 f r 9 g @62,2 -1h @67,3 -r084m @67,3 @b,3 @6i,4 @b,3 e 9 g @7t,3 @67,6 e @b,3 @6i,2 @7t,8 h @v,2 -1i -r08br d @10,3 @5,1 e @b,3 0 \
@b,7 9 h @7t,6 -r08iw @15,3 @b,3 @7t,4 @b,1 @1b,3 3 p @sl,4 @cv,2 -4e @c8,5 u -qyt5w r -qytd1 e a @9,2 -r @9,5 @5t,4 @8,1 s @8,1 d j @d4,3 -1i @i,9 @6j,2 \
@8,2 @h,3 -s @6k,3 @h,a 6 l a q v @c,1 -1g @2,1 d @13,2 e @m,3 @b,2 -t @b,4 f @25,4 w -srf37 -s @2,1 d u -sq0pw f -sq0x1 e @b,3 -u @b,7 l b @10,3 -1k \
@10,3 @1p,1 @10,3 @1b,7 @b,2 @8s,2 b @10,3 -t @2,1 e u -srfac @1b,a @b,2 -srfhh e i 6 r j @es,3 -2v @dh,7 @b,3 1 @f3,7 j @f3,f @ds,7 r j @es,3 -1j @1b,6 \
e @f3,5 @1b,7 @f3,l e 6 r l @2c,3 @9x,4 @2n,6 -sq146 1 -sq1bb e @5,2 -2 @5,2 l @2c,3 @1c,2 @11,3 -2 @5,2 a s -sq1ig 1 -sq1pl e @5,2 -2 @5,1 f r l @2c,3 \
-1l @2n,9 @16,1 0 @1b,4 -1 @1b,3 @2c,3 @b8,8 b @16,2 0 @1b,4 -1 @5,2 p @ti,4 @8b,2 -4l @f3,5 @8j,6 @8,2 g q x @91,2 @6v,7 @b,3 @76,8 j @gg,3 -1k @15,a \
@8,3 h @u,b @b,b f l g @8p,3 -1i @p,8 @90,a g @90,5 @8p,3 g @8p,2 @90,a f l h @10,3 -1l @10,4 g @1b,5 -u @1b,7 h @1b,d -sstnn -u @2,1 @b,6 i f r j @ha,3 \
-2w @ha,7 @hl,b j @hl,g @b,6 r j @ha,3 -1k @h5,2 @hl,8 @6,3 @5,5 j @hl,5 @ha,6 @b,3 @6,2 f @b,2 @9a,2 f f r l g @w,2 @bn,2 f @5,2 -2 @11,2 g t -srfom \
@90,4 @5,1 -1 -srfvr e l @2c,3 @ab,7 f g @90,a r l @2c,3 -1l @2n,9 @1b,2 @16,2 @1b,6 h @27,2 @3y,2 @2c,6 h s -srg2w @1b,4 @5,1 -2 -srga1 f 2 3 y @yq,4 z \
-p688b -7c 10 -p68mk q -p68tp d z 11 @9,1 -q @2,1 d @b,2 d @b,2 a z 12 @a,1 -p @c,7 @b,3 -r @b,4 e @b,2 8 b @10,3 -1h -p7msr @o,7 11 @9,1 -q @b,7 b z 12 \
@c,8 e @b,3 -r @b,7 6 9 a z 13 @1c,1 -1g -qxfsb d 10 -qxg6k d -qxgdp e @b,3 -r @b,7 a z 14 @a,1 -q @n,8 @b,2 -s @2,1 e @b,5 9 b z 13 @1n,1 -1j -qyucr \
@d,6 @b,3 -s @b,7 b z 14 @a,1 -r @2,1 @1b,3 e @1b,4 @9,1 @n,2 @b,6 5 6 15 8 a 16 -p690u -2z -p697z d @5,2 0 @5,2 @b,3 1 @b,7 8 a 17 -p4uuo -r -p4v1t d 17 \
-p69f4 0 @5,2 @b,3 1 @b,7 15 8 b @v,2 -1h @10,7 @b,3 @1b,9 b @v,2 -r -p69m9 @10,4 @5,1 e @b,3 @6,3 @5,4 d 6 15 9 a 16 -qxgku -1g -qxgrz d @5,2 0 @5,2 \
@b,3 1 @6,1 e @5,2 -1 @5,2 9 @2c,3 -s @27,1 e 17 -qxgz4 @2n,5 @6,1 1 -qxh69 d @b,3 @5,1 e 15 9 b @v,2 -1j @1b,7 @b,3 @1b,9 b @v,2 -r @10,6 d @b,3 @1b,2 \
@1m,3 -1 @5,2 y @12n,4 @91,3 -4i @2,1 e 10 -p7n70 @9c,6 @8p,4 @b,1 e -p7ne5 d g @9c,7 @n,3 @9c,8 @b,2 @n,1 e 8 h @10,3 -1i @10,7 @1b,b h @1b,9 @10,2 \
@1b,8 @n,3 f 9 g @91,3 -1h @8e,3 -qyur0 @8p,4 @9c,3 18 @c,2 @2,1 7 @e,2 7 -qyuy5 e g @9f,4 19 @f,7 @9i,4 @r,2 @9j,2 6 @5,2 7 @w,7 9 h @az,4 1a @1c,9 z 13 \
1b @1r,2 @2,1 7 1b @10,2 @h,7 h z 14 @u,2 @b9,2 6 @5,2 @1f,8 z 14 @u,2 @1w,3 @5,2 @h,8 5 f 15 8 g @bk,9 e @b,3 @a4,3 @b,5 8 g @a9,9 d @b,3 1 @b,7 15 8 h \
16 -p7nla @bk,4 @5,1 0 -p7nsf d @b,3 @16,3 @b,5 8 h @1b,7 @15,3 @b,3 @bk,8 f 15 9 g @9t,2 -1h @9y,7 @b,3 @af,2 @b,3 @ak,3 9 g @a9,4 @9y,6 @b,3 @bk,a h 16 \
-qyv5a @bk,4 @5,1 0 -qyvcf @2n,3 @6,1 @bk,4 @5,1 -1 @b,1 e 9 h @bk,9 e @b,3 @6,3 @5,5 3 y @16e,4 z 1c @il,1 -4h @in,7 @b,3 @iy,8 a z x @a,1 @jx,2 @c,3 \
@9l,2 d z x 1d @o,3 6 @5,2 8 @71,2 @h,2 8 @h,2 j b z 1c @b,1 -1j 1e @8s,5 @g,1 @9p,4 1c 1f @7t,4 @5,2 @7t,4 @h,4 b z x @u,2 @8s,3 @5,2 @i,5 @1f,3 z x \
@z,b @8s,1 @h,3 6 l a z v 1g @2b,1 -1h @2,1 7 @5,2 7 @2l,2 @11,4 e z v @2s,2 -t @w,2 @5,2 @11,2 @h,6 a z w @u,2 @3r,2 6 1g -sq1wr 8 @2,1 @z,7 w 1d @a,1 \
-t @c,2 @5,2 7 @2,2 @h,5 l b z v @2v,2 -1l @30,4 @4f,7 e z v @2v,2 @1z,2 @30,3 @h,4 @30,3 e b z w 1e @1b,1 -s @1d,2 @5,2 @1i,4 -sq2b0 @1z,5 1f @a,1 -u \
@c,2 @5,2 @h,6 -sq2i5 e i 6 15 j @ld,3 -30 @lo,i j @ld,3 @kd,8 @b,3 2 @b,7 15 j @lo,m j @lo,5 @bf,6 @lo,b 6 15 l @2c,3 @cr,8 @2n,b l @2n,5 @11,6 @ob,5 \
@b,6 15 l @2c,3 -1l @10,7 @2n,b l @2n,g f @ob,6 @198,4 z 1c @kw,2 -4o @6r,2 @5,2 @io,6 @bc,4 @l1,f g z x @u,2 @bc,3 @z,7 @7d,4 x @u,2 @8c,3 @z,7 8 @z,2 j \
h z 1c @kz,2 -1k @l4,d 1c @l4,c @10,3 h z x @u,2 @i,3 @z,7 @i,3 z x @u,2 @1z,3 @z,a f l g z v @2v,2 -1i @30,4 @av,6 @11,3 v @30,7 @h,8 g z w 19 @bc,4 \
@5,2 @av,8 z w 18 @bc,4 @5,2 @h,8 l h z v @2v,2 @db,3 @5,2 @1i,7 f z v @2v,2 -u @2v,2 @30,3 1h -qyucq 6 -qyujv f @k,2 -6 @42,4 w 1a @ew,3 7 @5,2 @1l,7 f \
z w 1b 1h -sq1wq -v -sq23v f @5,2 -8 @5,1 e 1b @l,1 -7 @n,7 i f 15 j @nd,3 -31 @no,h e j @nd,3 -s @m2,7 @b,3 @md,8 15 j @nd,3 @ax,4 @no,3 e @b,3 @1b,4 \
@no,4 j @no,5 @10,6 @no,b f 15 l @2c,3 @ew,2 @2c,6 g 16 -sq2pa @6,2 f @5,2 -1 -sq2wf e l @qb,g @b,5 @1b,3 @2c,3 -1m @2c,6 f h @1b,3 @16,2 @1b,4 f l @2c,3 \
@3y,2 @d9,6 h 17 -sq33k @1b,4 @5,1 -1 -sq3ap f 1 2 1i 4 5 1j @2yd,2 -gn @2yd,5 @2yl,4 -pd6al 1j @2,1 n 1j @2y4,3 -1j @2y4,3 1k -r2za5 w @2xz,2 @5,2 \
@2yl,6 -1v @h,3 1l @h,2 -r4dul c 1l @3,2 @2,2 c 5 1j 8 1k d -pbs4e -1i @2xq,3 @5,1 @2xq,3 @b,3 @6,3 @5,2 -e @5,2 8 1l @7,2 -13 -pbsbj @n,4 @5,2 @b,3 @6,3 \
@5,4 s 1j 9 1k @2h3,2 @2y1,2 r @5,2 @2xq,3 @b,3 @2ij,6 -r2zvj s 9 1l @n,3 @7,2 @c,5 @b,3 @6,3 @s,3 @5,2 5 1j @2yd,3 -2c @2yd,7 @2yo,b 1j @2ya,3 -s @2ya,4 \
3 1k @2ya,4 e 9 -r302o -15 @2,1 @e,4 1l @e,4 4 5 1m @5f,2 -72 @5f,5 7 -pekgr @5n,5 o 1m @56,3 -1l @2pn,2 9 1n @4z,1 @56,3 @5,2 @56,3 7 9 -r5s0r -1w @2,1 \
n 9 1o @a,1 x @c,2 @5,2 @5n,5 1m 8 1n @4k,2 -1h @4k,2 @4u,5 @b,3 -g @b,7 8 1o @5n,4 s d -pd6ou @c,3 @b,3 @n,4 @b,3 s 1m 9 1n @4k,2 -15 @4k,1 @5n,4 @4p,2 \
@b,3 @50,5 @5,2 t 9 1o @n,4 s d -r4e8u @n,3 @b,3 @n,4 @b,1 @n,3 5 1m e 8 -pbsio -2c @2,1 @5n,8 @9,1 -r @b,3 -pbspu 3 @2,1 p 1m @59,3 -t @59,3 -r309u 3 1n \
@59,2 @5,1 @5n,4 -14 @e,5 @2,1 p 1i 4 i 1j @2us,3 -6u @aa,2 j 1k @2sc,2 x @2sh,7 @b,3 @6,3 @2vl,8 @2ti,2 o j 1l @t,6 -r4duk @i,3 1l @6,5 @5,5 1j 7 l 1k \
@v,3 c 1k -svl0b c @2,1 b l @1i,3 m @1t,9 @2v7,3 t @2ua,5 7 l 1l @x,1 -2r @z,2 1l @z,3 c l @1o,3 @z,2 t @5,2 @2wb,2 t 1l k -svlek @u,3 @5,5 c i 1j j \
@bs,3 @2v9,4 @6g,4 @b,3 @2th,3 @6g,5 j @bs,3 @6g,4 @c3,7 @t,3 @b,5 1j l @de,5 t @5,2 -h @10,2 1k @2uh,3 -su7fj t @5,2 -h @5,2 l @10,3 -16 @i,2 @1n,5 1l \
@i,5 @s,5 i 1j @2v9,5 q j @cp,2 2 @cb,2 @5,2 @2us,2 d e j @75,1 -16 @2,1 q j @cs,2 @2v9,3 @5,2 @h,3 1j e l 1k @2vs,3 d 1k @2uj,5 @10,2 @2uj,3 1k @2uj,4 e \
l 1l @l,1 @16,2 d 1l -su7mo d @2,1 @5b,3 @n,4 1l @n,4 4 i 1m 7 j @d8,1 -7b @da,2 j 1n @5q,2 y -r4e1p @7j,4 @5,2 @b,3 @6,3 @5,4 t @t,3 -2q @t,3 1o @t,4 \
@6o,4 @5,2 @b,3 @6,3 @5,5 1m 7 l 1n @7o,2 @v,1 c 1n @7m,2 -swzkr c l @1i,3 m @p,7 1n @7j,3 -svllp u @5,2 -i @5,2 7 l @w,1 -2s 1o @u,1 o @w,3 @1l,3 @w,2 u \
@1w,7 @w,3 @8k,4 @w,2 c i 1m j @ep,3 -2b @6m,6 @f0,6 @b,6 j 1o @ek,2 @8k,2 t @ep,5 @b,3 @82,3 @5,5 1m l @gb,5 @8k,6 1n @8k,9 u l @10,3 @8k,4 @10,3 u 1o d \
-svlsu @8k,4 @5,3 u i 1m @83,3 -2d @83,3 @fm,2 @fb,2 d @5,2 c @fr,3 @h,2 @le,3 j 1o @fs,3 d @5,2 d @2,2 1m e l 1n @93,3 d 1n @7x,5 @10,2 -9 @15,3 -su7tu \
d @2,2 e l @k,1 -17 1o @i,1 q @m,2 l @13,2 @k,3 1o @k,4 o 2 1i p @qx,4 @2vx,2 -6o @2w2,3 -paejn @2w2,3 1k @6,2 @2wd,4 @5,4 8 1l @7,2 -14 @c,5 -paeqt r \
@b,3 -f @6,1 s @5,5 @qx,3 q -r1m3n -15 @2wh,5 @8,2 @2pc,3 @2gl,3 @h,3 @9,3 @h,5 @2fx,6 9 1l @a,2 -1i u -r1mas @r,3 @i,4 @8,1 s -r1mhx e @h,3 @9,4 @h,a 5 \
1j r 8 1k -p90kn @2xc,3 1k @2wd,4 e @2wd,6 1k @2vx,2 -q @2vx,2 @2w2,3 -p9161 e @b,3 @6,3 @5,5 @3u,3 @13,1 -1i @12,5 1l @13,5 @18,6 1l @18,3 @x,7 @b,3 \
@18,5 0 @5,1 d 1j r 9 1k @2wa,4 @2c2,6 @b,3 @2ep,8 9 1k @2bx,2 -p -r08q1 @2wa,4 @5,2 @b,3 @6,2 @2f0,4 @5,2 r 9 1l @2eo,3 @10,7 @b,3 @1b,9 1l @1b,4 @10,6 \
@b,3 @6,3 @5,5 p @to,4 @7b,2 -4h @7m,2 @7g,5 @b,3 @6,2 @82,6 8 1o @8e,3 @83,7 @b,3 @n,5 @b,3 @to,3 @8e,4 @6q,4 @6y,8 @h,3 @9,6 @8,8 9 1o @a,2 -1j @i,6 \
-r30o3 @i,6 @h,3 -u @9,2 t @h,4 @8,6 5 1m r 8 1n @6w,2 -2v @71,3 -paf52 @71,3 @b,3 @7c,4 @b,4 8 1n @6w,2 -p @6w,2 @71,4 e @b,3 @8k,a 1o @v,2 -1j -pafc7 e \
-paf53 0 @8,3 c @8,2 @18,3 @5,2 8 1o @18,4 e s -pafjc @x,3 @b,3 @18,4 @b,3 f 1m r 9 1n t -r1mp2 @2n9,4 @5,1 -1 -r1mw7 @2k,3 @6,2 @b,7 9 1n @79,a @b,3 \
@6,2 @2kx,3 @8k,5 1o @1b,3 @v,2 @10,4 f @b,3 -2 @6,2 @1b,6 1o s -r1n3c -q @10,3 @5,1 -1 -r1nah @2n,3 @6,2 @1m,3 @b,3 f 1i p @ui,4 @5u,2 @2w9,3 t @e8,4 -u \
@f7,5 1k q x @73,2 @2,1 @2t4,7 @b,2 -u @b,4 @2t4,2 f j @fd,3 -1k @fd,d 1l @15,7 @c,1 @u,3 @b,3 -v @b,4 g @n,1 f @vi,3 q v @17,2 @1u,8 @b,2 @1u,5 @b,3 1k \
@2un,3 -t @2un,4 @2vy,3 @b,3 -v @b,3 -sstus @2uy,2 f l 1l @10,3 -1l @1p,5 @1b,5 @20,2 e @20,4 @2n,3 @2vy,6 @10,4 @1b,9 -ssu1x f i 1j r j @fy,3 -2w @en,4 \
@2tm,2 f @g9,b j @g9,5 @7p,6 @b,3 @7p,5 -2 @5,2 r j @fy,3 @2tm,2 @2ux,5 f @g9,b j @g9,e @hk,8 1j r l @2c,3 @hl,8 1k @2ut,4 f @5,2 -2 @5,2 l @2c,3 @91,4 \
@2c,4 1k @2ut,2 -1 @2ut,2 @5,4 e r l @2n,5 @iw,8 @1b,a @2n,d @2w9,2 @16,2 @1g,5 p @w9,4 @8y,2 -4p @g5,6 @gd,7 1n @a0,7 @8v,4 @96,b j @ha,3 -1l @ha,c f 1o \
@u,b @k,2 -v @k,5 @x6,3 @8x,9 @m,3 @8x,4 @b,6 1n @8x,9 @8m,2 @b,3 -w @2,1 e @b,5 l 1o @10,3 -1m @10,4 h @2h,3 v @1y,2 @2,1 @b,6 1o @9x,5 @10,6 q w -su883 \
-w @2,1 @b,6 i 1m r j @hm,3 -2x @8x,3 @hx,e f j @hm,3 @7l,2 @6a,5 f @hx,5 @b,6 r j @hm,3 -1l @hx,6 e @b,3 @16,3 @b,5 j @hm,3 @7l,4 @hx,9 @i8,5 @kk,3 l \
@2c,3 @8x,4 @16,4 1n t -ssu92 @351,3 @5,3 -ssug7 f l @2n,5 @a8,6 1n @a8,7 @356,3 r l @2c,3 -1m @2c,4 @ke,3 1o @16,5 @5,2 -2 @1b,3 @2n,a f 1o s -ssunc \
@1b,4 @5,1 -2 -ssuuh f 2 1i y @11k,4 @2ub,3 -7f @2to,6 e @b,3 @2rj,2 @2w8,4 @b,2 1k @2ub,4 1p @o,2 @2,1 6 @f,2 8 @2vc,3 @e,3 1q @e,3 7 @e,2 7 @t,2 8 1l z \
11 -p91d7 -1i @2,1 @2w3,8 @9,1 -r @b,6 e 1l z 12 1r @b,1 -s @2,1 6 @5,2 7 @2,2 @16,5 z 12 1s @h,3 7 @5,2 6 @h,3 -p91rg @21,3 @13e,3 z 13 @2g,2 @2xs,2 7 \
1p @2ue,6 @24t,2 d z 13 @2j,2 @11,3 1q @f,2 -r08x7 @26s,6 1k z 14 @u,2 @28s,3 @5,2 @28s,9 14 @u,2 -t @u,1 @z,3 6 @5,2 @h,5 9 1l z 13 @2v,2 -1k @1i,2 1r \
@h,2 @1i,7 z 13 @30,4 6 1s @h,3 7 10 -r09bg @2g,3 1l z 14 @u,2 -s @d,2 @z,b 14 @u,2 @1z,3 @z,9 e 5 1j 15 8 1k @2v3,2 -30 @2v3,2 @2v8,4 e @b,3 @6,3 @5,2 \
-1 @5,2 8 1k 17 -p7nzk @2vj,4 @5,1 0 -p7o6p e @b,3 @2vj,4 @5,2 12 @h,2 @8,2 15 8 1l @y,2 -1w @1e,7 @b,3 @6,2 @b,6 8 1l @1e,3 11 @1a,1 d @1c,2 @8,2 -d \
@8,5 @h,3 -e 12 @7,2 @h,3 12 @9,2 @2,1 e @b,2 @24,2 d 1j 15 9 1k @25l,2 -1w @27x,2 @282,5 @b,3 @28j,3 @5,5 9 1k 17 -qyvjk -r 13 @2p,2 @25i,3 13 @1a,2 \
@b,1 e @b,2 @28b,3 @k,2 14 @a,1 @c,3 14 @a,1 @28s,4 @b,8 -qyvqp e 15 9 1l @1g,2 -1y @1w,5 13 @3d,2 @8,2 @e,3 -e @1z,8 1l @1r,3 -r @1r,3 @31,2 @14,1 d \
@22,7 @b,3 @3w,3 @1r,6 @a,1 @c,3 @b,b y @17h,4 @cj,3 -4z @cj,3 @bk,1 @eb,5 @90,3 @b,3 f -p91yl e 1n z 12 1t @b,1 -t @9u,2 @5,2 @cu,2 6 @cd,3 @i,2 z 12 1u \
@9u,4 @5,2 @db,4 @h,3 d 8 1o @eh,7 @1n,2 @u,3 @1n,a 1o z 12 1v @1n,4 @5,2 @e0,6 @1n,4 1w @1n,4 @5,2 @1n,7 e @19h,3 z 13 @2j,2 @ci,3 1t @bh,2 @b2,5 -r09il \
@ci,3 @2j,2 @1i,3 1u @c0,5 @h,3 f 1n z 14 @u,2 @c1,2 6 @5,2 @c1,6 @z,3 14 @u,2 @ci,3 @z,7 9 @h,2 9 1o z 13 @2v,2 @1z,2 6 1v @10,a 13 @2v,2 @1z,3 1w @10,9 \
1o z 14 @u,2 @1z,3 @z,b 14 @u,2 @1z,3 @5,2 @3f,5 @z,3 5 1m 15 8 1n @eh,a @b,3 @eh,9 1n @d3,5 @cm,4 @99,2 @8,4 d @h,2 @cv,9 @d6,b @ew,3 1o 16 -p925q -1x \
@1i,3 @5,1 0 -p92cv e @b,3 -1 12 @c,2 @e,4 -e @e,2 8 1o @ez,9 11 @1c,4 @b,2 @1c,3 @k,2 @1z,l 1m 15 9 1n @d9,3 @d4,5 16 -r09pq -e @8,4 d @h,3 -e 14 @2l8,2 \
@9,2 @h,3 @8,2 @p,3 9 1n @d7,3 -15 @d7,7 @di,b @n,2 @di,f d @b,2 1 @fk,4 1o @1m,2 -1z @2b,9 @41,2 -r09wv @4h,3 @23,7 @8,2 -f 14 @f,1 f @h,2 9 1o @2b,5 d \
@20,2 @1d,3 @b,3 -f @2b,4 @b,3 @n,2 @20,2 @c,3 @20,5 @b,b 1i y @1eq,4 z 1c @pw,2 -51 @q1,d 1c @q1,4 6 1q @2vr,2 7 @2vr,2 @8,1 -8 @r3,7 x @r3,3 @2w9,5 1p \
@6,2 -8 @6,2 @5,4 e @2wk,5 z x @16,3 -t @d,2 @16,1 -7 @1e,5 e 1h -r08x6 @v,3 @q,5 j 1l z 1c @qh,2 -1l @qm,5 @m,2 6 -r094b @m,3 -7 @2yg,3 1c @qk,2 -u \
@qp,c 1l z x 1r @v,2 @1u,2 f @1m,3 @10,1 e @b,3 -7 @1x,5 @1b,4 @2n,5 1s @d,2 -u @d,2 @i,5 @b,3 @6,3 @14,5 @1n,2 @t,2 @1hq,4 z v @41,3 -1k @1e,3 @5,1 \
@1j,3 @b,3 @1p,4 @4h,4 @1p,6 v @44,3 -u @2i,5 @n,2 @b,2 @2i,3 @b,6 @t,4 f 1k z w 1p @313,2 -t @313,2 @318,4 @5z,3 @6,4 @5,5 @31e,2 -6 @343,4 1q 1h -srgh6 \
-u @t,3 @5,1 @i,3 1q -srgh7 -7 @8,2 6 @q,6 f l 1l z v @4m,3 -1m @4m,7 @b,3 @7k,4 @4x,a v @4x,5 @7k,3 @8,3 7 @8,2 @q,6 @4u,4 1l z w 1r @2c,4 f @2c,3 \
-srgob e 1r @2c,2 @2,1 @350,8 1s @i,2 -v @i,1 @n,5 f 1s @l,1 -8 @n,3 -srgvg 9 @n,2 i 1j 15 j @v1,3 -32 @vc,6 f @vc,8 @33p,4 @vc,4 1c @un,2 @up,3 @f4,2 1c \
@cp,2 @2,2 @h,3 -e @e,4 0 x @e,4 15 j @um,3 -1z @1k,7 @b,3 @1k,7 f j 1l 17 1c @z,1 -s @e6,2 @1f,2 @gs,2 f @b,3 @eh,3 @b,4 @ux,3 @1q,2 @1l,2 f @f1,3 @j,2 \
@7,2 1j 15 l @30,3 -1k @3b,9 @34d,a @2u,3 @34d,4 @5,1 -1 @11,2 @b,2 -sq33k 0 @348,2 @34d,4 e 15 l @2r,3 -1m @32,9 @1b,3 @36z,3 -2 @1b,3 @2f,3 -r @2c,4 \
@1b,3 @b,2 @1b,8 f y @1lw,4 z",
  "1c @sw,2 -4s @t1,b @eu,3 @sw,2 @eu,3 @t1,a 1n z x @u0,4 7 1t @fu,5 @91,8 @s7,3 x @15,9 @1m,6 j 1o z 1c @t2,2 @h2,2 @t7,a @25,3 @t2,2 @10,3 @u6,9 f 1o z \
x @u,2 @i,2 @z,8 @i,3 z x @u,2 -v @z,6 @u6,6 @1nt,3 z v @31,3 -1l @2w,2 @l0,2 @8,3 @ca,2 @l8,4 @q,4 z v @36,4 6 1u @k,b @ye,3 w 1t @br,1 -u @2,1 6 @5,2 8 \
@5,2 @by,3 -srh2l f z w 1u @a,1 -v @ca,2 @5,2 7 @cf,5 @h,2 l 1o z v @34,2 -1n @2n,2 @39,b v @39,4 6 @39,9 @48,3 w 1v @1z,4 @5,2 @1z,5 a @1z,4 1w @a,1 -w \
@1u,2 @5,2 @1z,8 i 1m 15 j @u4,3 -32 1c @rt,6 -e @8,5 @ul,4 @e,4 @d0,4 1n @cp,3 @17x,3 @cp,5 @d0,5 f @b,5 @n,2 @d0,4 @el,2 @bz,3 -f @8,5 15 j @ts,3 -21 \
@1r,2 @w3,2 @ts,4 @tr,2 @e,3 -1 @6,2 @5,5 j 1o @ew,8 @td,4 @ew,7 @u0,5 @1w,8 -r0a40 @ew,2 @ye,3 l @3c,3 -1l @1t,2 @3c,4 @3n,3 @dl,5 -srh9q @ew,4 @30,3 -s \
@2x,4 @dl,3 @b,2 @dl,9 15 l @2r,3 -1o @2r,7 @b,2 @16,1 0 -srhgv @1b,4 @5,2 l @2f,3 @1b,4 @2c,1 @1b,3 @b,2 @1b,5 -srho0 @1b,3"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block012
