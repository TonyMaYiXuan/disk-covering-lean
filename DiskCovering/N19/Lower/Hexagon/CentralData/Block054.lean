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

/-! Deterministic central-range partition subtree with 1621 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block054
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(6023 / 6400), (1 / 4), (267857142857 / 500000000000)], ![(3131 / 3200), (5 / 16), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4986, "15 1 9 w 2 76epz5rz cre66i9s 0 1w9 1z4 1 h 1s 2 vj5iyvt 1lf9rta8 0 irv jr4 1 x 3k 2 1du3gt55 2jvmu3nk 0 11d3 13i8 1 1t 74 2 6vn3w71b @r,1 2 \
p2l2sft 19xtf1ts 1 1v 74 0 11qd 13i8 2 73bz3gf7 @c,2 71slnlqt @3,2 74vcjb3l @3,1 1 z 3k 1 1x 74 1 1z 74 0 j55 jr4 0 123n 13i8 0 12gx @r,2 3oa3va8r \
6dp3394w 2 q5chhih @13,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7a95ksgx @10,2 7bsj0n5b @3,2 7fmym9u9 @3,2 7e3l6f5v @2f,2 22jj 270g 2 qoq6u1t @o,2 \
7h6c24in @1f,2 j 1s 1 11 3k 1 21 74 1 23 74 1 13 3k 1 25 74 1 27 74 0 1 2 3 4 5 6 7 8 9 a -wclju 17j -wclqz u @5,2 -j @5,1 v @b,3 -h @6,2 @5,2 -k @5,2 8 \
9 b -wcly4 -6 -wb7kt u @5,2 -j -wcm59 v @b,3 -g @b,1 v @5,2 -k @b,2 7 8 c @v,2 -2z @10,3 -we04a @1b,3 c @6,2 @1b,4 @5,1 @1b,4 c @1b,3 @v,2 @1b,5 @b,3 -h \
@b,7 6 7 d @2c,3 -2v @w,1 w @2c,5 @2n,7 @1c,3 w d @2n,5 @2c,5 w @b,3 @1c,2 w @2n,6 d @2c,3 -31 @1b,3 @2c,4 @2n,5 @b,3 -l @1b,3 @2n,5 @10,6 @2n,5 @b,5 w e \
5 6 8 9 f -wb7ry -2c -wb7z3 v @5,2 -j @5,2 @b,3 -g @b,4 -k @5,1 w 8 c @7,2 -1a @n,7 @b,3 -h @i,2 f -wcmce @n,3 6 d @10,3 -15 @d,3 @10,4 @b,3 @o,4 @b,4 d \
@10,3 -1b @10,7 @1b,b 5 6 g 8 9 -wb868 -2f @2,1 d @5,2 f @2,1 c 8 9 -wb8de -9 @2,1 c @5,2 g @5,2 g 8 c @g,1 -1a @i,2 @5,2 @n,4 c @g,1 -8 @i,2 @5,2 @n,3 6 \
g @16,3 -15 @j,2 @2,1 @8,3 @e,1 4 @g,2 @k,2 g d @c,1 -z @2,1 r d @a,2 @e,2 d @e,2 4 5 h 7 8 i @5u,2 -7q @8x,5 -we0bf v @b,3 -h @6,2 @6l,3 @5,1 w 8 i \
@5u,2 -7 @8m,7 @b,3 @6a,8 7 8 j @7l,3 @v,2 @10,4 v @b,3 @1b,9 j @a8,6 -we0ik @1b,3 @b,3 @1b,4 @b,1 @1b,3 h 7 d @2c,3 -2x @1c,7 @2n,5 @8x,4 @5,2 d @2c,3 \
@8x,7 w @2n,c d @2c,3 -33 @1b,6 w @b,3 -i @b,7 d j @27,2 @1b,4 @2c,4 @b,3 @2n,5 -l @5,1 x e 5 h 8 i @7u,2 @a8,4 @5,1 @9l,3 @b,3 @8a,8 8 j @7,2 -1a -wcmjj \
@n,4 @5,1 w @b,3 -h @b,7 h d @10,3 -16 @10,5 @d,2 @1b,5 x @5,2 -l @b,1 x d @10,3 -1c @7,2 @n,5 @b,3 -i @b,7 5 h g 8 i @a8,4 @9k,2 8 i @8x,4 @5,2 f @8o,2 \
g 8 j @g,1 -1b @9h,3 f 8 j @d,1 5 @k,2 @5,2 @k,3 h @9l,3 -16 @2,1 s @9g,2 @11,2 s @9w,5 @b,5 t 3 4 k 6 7 l 9 a -y3t3u -7j -y3taz w a -y57oa -l @5,2 @b,3 \
-h @b,6 x l 9 b -y3ti4 -6 -y3tp9 w @5,2 -l @5,2 @b,3 -h @6,1 x @b,5 7 l c @v,2 -33 @10,5 -y57vf w @b,3 @1b,6 @b,1 x l c @1b,7 -k @5,2 @b,3 @1b,2 @1m,5 x \
6 7 m 9 @w,2 -2y @27,2 @5,2 -m @5,2 @b,3 -i @b,4 @2n,3 m @2n,5 @2c,5 x @b,3 -i @b,7 7 m @2c,3 -36 @1b,5 @2c,2 @b,3 -i @6,2 @2n,5 m @2n,5 @10,6 @2n,5 @b,3 \
-m @5,1 y e k 6 l @ig,3 -2d @8j,3 -y3twe -l @8d,2 9 @6,2 @9u,4 @5,1 -k -y3u3j x l c @7,2 -1d @8v,3 @n,2 @c,2 @b,3 -h @6,2 @b,5 6 m @10,3 -15 @8,1 @10,6 \
@b,3 -i @6,1 y @5,2 -m @5,2 m @1b,4 @10,7 @b,3 @n,8 k 6 g l @8c,1 -2g @8e,2 l @8e,4 @b,3 -11 -y3uao t @b,5 6 g m @a,1 -u @c,2 m @9t,3 t @b,3 -12 @b,4 4 \
-y3uhu t 4 k h 7 l i @4x,2 -81 @7v,2 @52,5 @b,3 @5d,2 @80,7 i @5d,a @b,3 @6o,4 -y582k @6o,4 l j @v,2 -35 @10,7 @b,3 @6o,5 @6z,2 y l j @v,2 @1b,4 @10,4 \
@b,3 @1b,8 h 7 m @2c,3 -30 @11,7 @b,3 -j @6,2 @8b,5 m @2c,3 -5 @11,7 @2n,5 y @b,2 @80,3 7 m @2c,3 -38 @90,7 @b,3 @1b,7 y m @2c,3 @1b,8 @2n,5 @1b,4 -y589p \
y e k h l i @6x,2 -2d @80,6 w @b,3 @8o,8 l j @7,2 -1c @c,7 @b,3 @80,5 @b,3 h m @10,3 -16 @o,7 @1b,a y m @10,3 -1e @90,7 @1b,8 @b,2 z k h @90,3 -2h @8d,1 \
@9b,3 @8o,4 l @9,1 @9b,2 @b,4 @8o,2 h @9b,5 s m @a,1 @c,2 u g @9a,2 @5,1 y n 2 3 o @x9,4 p -uimn7 -5y -uimud v @5,2 -i @5,2 @b,3 -g @b,3 -wb8rn @b,3 8 c \
@c,2 -1b @c,4 -j @5,1 w c @6,2 @n,2 w @b,3 -wb8yt v 6 d 9 @8,2 -15 @d,6 w @b,3 -g @6,2 @5,2 -k @5,1 x d @10,3 -1d @c,4 @n,3 @1b,4 @n,7 5 6 q 8 9 r -uin8m \
-2l -uinfr g -uin8n -3 9 @3,1 @5,2 d 8 9 s -uinmw -b -uinu1 g @5,2 -3 @5,2 9 -uinmx 0 @2,1 d q 8 c @m,1 -1b @2,1 c @5,2 @t,4 c @g,1 -a @i,2 @5,2 g @5,2 6 \
q d @1c,2 -15 @j,2 @1h,5 d @16,2 @o,3 @5,2 @o,3 q d @16,2 -1d @i,2 -wb9d3 h @13,3 3 @f,2 @j,2 o @sf,4 @30,2 -4d @4g,7 @b,3 @3g,5 @3r,3 8 j @7,2 -1c @c,7 \
@b,3 @43,8 h d @10,3 -16 @d,7 @b,3 -h @6,2 @5e,6 @10,3 @5e,2 @c,5 @1b,6 @b,3 -l @5e,3 h q 8 i @35,1 -2l @37,2 @5,2 @4i,4 i @3u,4 @5,2 @3u,4 8 j @g,1 -1c \
@i,2 j @3v,1 g @2,1 d 8 j @n,4 @5,2 @n,2 e h q d i @h,1 -17 @j,2 @4i,3 @13,2 @4i,3 -wb9rd g q @c,2 -10 @2,1 u @9,2 3 @2,1 u 3 o @nf,4 @2g,2 -42 @3j,7 \
@8x,b l @8x,8 @c,3 @8x,5 @3j,5 y 6 m @10,3 @4u,2 @d,6 @b,3 @4u,2 y @b,5 m @10,3 -1f @56,7 @b,3 @n,8 k 6 q l @30,1 -2m @2,1 t l @3f,2 @32,2 @b,3 -11 @3d,2 \
l @3d,3 v 6 q m @a,1 -u @2,1 v m @c,4 @b,3 -13 @b,7 o @i3,4 @1l,2 -4l @21,7 @7i,b l @77,3 -1e @2d,7 @b,3 -i @b,7 h m @10,3 -17 @d,7 @1b,5 y p -y3uw3 \
@3z,4 @10,3 @3z,2 @c,6 j @6,2 @n,5 -m -y3v39 z k h @3o,3 -2n @3o,4 4 @3z,5 -12 @b,7 h @3z,6 @3n,2 q @5,1 -7 @5,1 y 2 3 t @hz,4 u v -uio17 -6b @2,1 f w \
-uiofg h -sq2i5 f @b,3 -y @b,2 -uiofh h 9 u @6,1 -f @6,1 v @5,2 -i @5,1 w 8 c @7,2 -1d @7,2 @5,2 -j @5,2 @b,3 @n,2 @b,6 6 d @10,3 -15 @d,7 @1b,5 @b,6 d \
@1b,a x @b,3 -g @6,2 @5,2 -k @5,2 5 6 x 8 9 -sq2pb -2r @2,1 d 9 -uiotr h @2,1 d 8 9 -sq33l -c @2,1 e @5,2 h @2,1 d x 8 c @g,1 -1d @2,1 e @5,2 @n,4 c @n,4 \
c -uip81 h @2,1 e 6 x @16,3 -16 @j,2 @2,1 i d 9 @e,1 1 @2,1 d @2,1 i x @c,2 -10 @2,1 v @9,2 @d,2 w t @hn,4 @2f,2 -4i @4i,7 @b,3 @2v,5 @3i,3 8 j @3i,a \
@b,3 @n,2 @b,6 h d @10,3 -17 @10,7 @1b,5 y @46,5 d @10,3 -1e @4i,6 y @b,3 -h @n,3 -wba5n @4t,4 h x 8 i @30,1 -2s @46,2 @5,2 @46,4 i @46,2 @41,2 @45,2 x 8 \
j @d,1 -z @42,3 h 8 j @d,1 2 @h,4 h @43,3 -t @43,4 @e,2 v @b,3 -11 @b,6 w 3 t @h8,4 @26,2 -46 @6z,7 @7x,5 @b,6 l @7m,3 -1f @3g,7 @7x,5 @34,3 -l @5,2 6 m \
@10,3 -16 @10,3 @3h,3 y 9 @6,2 @o,6 -wbajx y m c @7,2 -1g @10,6 z @b,3 -h @i,1 z @n,4 z k 6 x l @30,1 -2u @32,2 l @32,4 @b,3 -12 @b,7 6 x m @40,3 w @b,2 \
x @5,1 -7 @5,1 z t @gz,4 @2f,2 -3u @2f,7 i @2f,8 @5,2 l j @7,2 @3q,4 @c,4 @b,3 -g @2x,2 @2f,5 h m @10,3 -18 @d,7 @b,3 @33,8 m @10,3 -1h @c,4 -m @5,2 @b,3 \
@n,2 10 @b,4 10 k h @3f,3 -2v @33,2 @3q,a @3e,3 h x -wbay7 @e,2 z @5,2 -7 -wbbch z 1 2 y 4 5 z 7 8 10 @1ms,2 -hw @1pk,7 @b,3 @1n8,8 8 10 @1n8,4 @1pv,4 \
-we0pp w @b,3 -i @1nj,5 @b,2 7 8 11 a -wfeoq -32 @10,3 @5,1 @10,3 @b,3 @1b,4 @5,1 @1pu,2 x 8 11 @1b,3 @v,2 @10,5 @b,3 -i @b,7 z 7 d @2c,3 -2y @1qv,6 x \
@b,3 @1tz,2 x @1c,5 d @2n,5 @11,6 @2n,4 @6,1 x @1pv,3 @5,2 7 d @2c,3 -34 @2n,c @1b,7 @2n,5 @10,6 @b,3 @44,2 @b,3 @1m,2 x e 5 z 8 10 @1os,2 -2d @1os,2 \
@1ox,5 @b,3 @1qj,2 @b,6 8 11 @1r6,4 w f -we0wu @c,3 @b,3 @1pv,4 @b,4 z d @10,3 -16 @10,6 x @b,3 @1qj,5 @1r6,4 @10,3 @1r6,4 @10,3 x @1b,8 @n,3 5 z g 8 \
-wcmqo -2f @2,1 r 8 10 @182,3 @1pv,2 f @e,3 -z @e,3 -wcmxu 5 @2,1 s z g d @a,1 -u @2,1 @1qg,3 @p,2 s @b,3 -10 @b,3 @n,3 t 4 5 12 7 8 13 @50,2 -7x -wfevv \
@5g,4 @5,2 @b,3 -j @6,1 @5g,4 @5,2 8 13 @83,9 x @b,3 @5g,5 @6r,4 8 14 @v,2 -33 @1b,7 @b,3 @1b,9 14 @6r,6 -wff30 @82,3 14 @6,2 @1b,4 @b,3 x 12 7 d @2c,3 \
-31 @1c,6 x @b,3 @6,2 y @5,2 -m @5,2 d @2n,5 @2c,5 y @2n,c d @2c,3 -35 @16,2 -wfeor -l @8,3 d @13,2 @8,1 -m d @26,3 t @26,4 @u,3 @2h,5 y @5,2 -m @5,2 e 5 \
12 8 13 @6u,2 @98,2 @8a,6 @b,3 @8l,7 @3u,3 @7,2 -1c -we13z @c,4 @5,2 @b,3 -j @b,7 12 d @10,3 -18 @10,5 @d,2 @b,3 @20x,2 y @8l,3 @b,1 y d @10,3 -1d @7,2 \
@c,4 @1b,6 @n,6 5 12 @8u,3 -2g @87,2 @8u,5 @95,8 6 @b,2 12 @8u,3 -v @8u,6 @95,9 @n,3 y 4 k z 7 l 10 @1m7,2 -7t @1mn,3 -y6m8q @1mn,3 @b,3 @1mn,2 @b,6 l 10 \
@1mn,3 -y589p @1mn,4 @5,2 @b,3 -i @b,7 7 l 11 @v,2 -36 @10,4 -m -y6mfv y @b,3 @1b,5 @b,3 l 11 @1b,9 y @b,3 -j @6,2 @1ny,5 z 7 m 10 @w,2 -33 @1oz,3 @11,2 \
@5,2 @b,3 @1pa,3 -y6m8r -m m @29,3 t @y,7 @b,3 @19,8 7 m 11 @s,1 -39 @2,1 c @5,2 e @5,2 m @1x,3 u @o,7 @28,5 z @5,2 -n @5,2 e k z l 10 @1ns,2 -2e @1p8,7 \
@b,3 @1o8,2 @1ov,6 l 11 @1y6,4 y f -y58gu @1ov,3 11 @6,2 @1ov,4 @b,4 z m @10,3 -17 @1pj,7 @1b,5 @b,5 z m @10,3 -1f @7,2 @1b,8 -j @b,6 z k z @1pv,3 @1q6,4 \
@1pj,3 @1q6,6 t @b,5 z @1pv,2 -v @1pv,2 @5,2 -9 @5,1 z 4 k 12 7 l 13 @5m,2 -7h @6t,2 @5m,2 13 @4s,4 l 13 @5r,7 @80,3 @b,3 @5r,7 z 7 l 14 @5r,4 @5,2 @z,4 \
14 b -y6mn0 @5r,4 @5,1 @5r,3 @b,3 @z,3 -y6mn1 -m 12 7 m @1r,2 -26 @s,2 @1w,5 m @1l,3 @x,2 z @r,2 @6d,3 13 -y582l -k @u,1 d 7 m @l,1 -2c @2,1 q m 14 @a,1 \
17 @2,1 c @5,2 f @5,2 e k 12 l 13 @4l,2 @1v7,4 @4q,2 -y58nz y @b,3 @51,6 @b,2 l 14 @7,2 -1d @7,2 @5,2 -l @5,2 @b,3 -j @b,4 @n,2 z 12 m @10,3 -19 @10,6 z \
@b,3 @1ym,2 10 -y58gv -n m @x,3 -g @f,1 @9,3 14 @3,1 g @2,1 c k 12 @5v,2 -1h @60,3 -y58v4 -8 @5,2 @b,3 -3 @66,2 @b,2 @6b,3 n 2 y o @s6,4 @1g6,2 -60 \
@1qa,7 @b,3 @1i4,8 8 11 @1qx,a @b,3 @n,8 @s6,3 @1i4,4 @1mr,6 @1b,5 @1if,6 d @10,3 @1jf,8 @b,3 @1jf,8 5 z q 8 10 @1m4,3 d @5,2 @1qa,4 10 -uinmx -9 @1pp,2 \
10 @1pq,2 @2,1 d q 8 11 @g,1 -1c @1q9,3 g 8 11 @1lw,3 e @j,2 z @1qa,3 -v @1qa,4 @1j9,4 @b,2 @1n8,3 @1ql,5 o @nf,4 @23,2 -4g @36,3 -wcnc3 @3u,2 x @b,3 \
@2j,2 x @b,2 @4h,4 14 @7,2 @4h,2 @c,6 @b,3 @36,4 @5,1 @36,3 @nf,3 @10,2 -19 @d,4 @o,3 @1b,5 @o,5 z d @10,3 @4h,4 @10,4 @1b,b 5 12 q 8 @1qk,4 8 @3c,5 @b,2 \
@1tx,2 @b,6 12 @3z,5 t @3z,4 v @3z,5 @b,3 5 @n,2 y o @ii,4 @2e,2 -49 @68,7 @b,3 @22,4 @1oy,3 z l @6v,3 @1pa,8 11 @6,2 @n,2 z @1pa,5 @ii,3 @8,2 -18 @o,5 \
@d,2 @b,3 -j @6,1 @5,3 -n @5,2 m @10,3 -1g @i,2 @10,5 @1b,4 @b,7 k z @1ql,g @1q9,2 4 z q -y3vhj -1 @6,1 @5,3 -8 @5,2 o @f3,4 @16,2 -3u @2m,5 @5,2 @b,3 \
@1m,2 @2k,6 l 14 @7,2 -1f @c,7 @b,3 @2w,2 @29,5 10 @f3,3 @8,2 -1a @d,7 13 -y3uw5 -j @2,1 d m @u,3 -g @h,2 @9,1 -m 14 @3,1 h @e,2 k 12 @1sv,2 -1o @2l,6 10 \
12 @6,2 -2 -y3vvt 10 @5,2 -9 @5,2 2 y t @ez,4 @1g4,2 -6e @1nb,7 @b,3 @1r4,8 8 11 @1o9,4 @1nl,5 x @b,3 @1my,2 @1h2,6 @ez,3 @d,2 -18 @d,7 @1fc,3 @1nm,7 \
@ez,3 @1hf,7 @c,3 @b,3 -i @1gr,7 5 z x 8 10 -uiotr -2t @1o9,2 @1np,3 @1na,5 8 @1ro,3 u @b,2 3 @b,2 z @1nm,3 -u @1nm,7 @1nx,8 @n,3 t @ek,4 @2r,2 -4m @2r,4 \
@3f,3 13 @2r,a 8 14 @7,2 @1r0,4 @n,4 @b,3 @1iv,2 @n,4 @5,2 @ek,3 @8,2 -1a @34,7 @b,3 @3f,8 d @10,3 -1g @c,7 @b,3 @42,9 12 @3o,3 @41,2 v @3z,a @b,3 @3c,3 \
12 @3o,3 -v -wbay7 @3o,5 w @1kf,2 -12 @1kf,2 y t @ee,4 @1g,2 -3h @2w,7 @6l,4 @1w,6 @ww,3 @2j,a @6l,b @ee,3 @8,2 -19 @d,7 10 -wba5p -h @2,1 e m @u,6 @9,1 \
-l 11 @3,1 h @e,2 k @1mw,3 -1u @2m,1 y @5,2 -6 @2m,2 @b,3 1 @6,2 @1nc,4 10 t @dq,4 @14,2 -3y @5f,c @1oy,6 l @54,3 @1pl,5 @5f,4 @1s,1 -i @1u,2 @dk,3 @5,1 \
-a @7,2 @25,2 m @f,2 -3 @8,2 -y3wa5 i k 12 @1v,2 -1h @20,4 @2b,2 10 @b,3 0 @6,2 @2b,4 11"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block054
