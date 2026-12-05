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

/-! Deterministic central-range partition subtree with 2702 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block046
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), (1 / 8), (267857142857 / 500000000000)], ![(337 / 320), (3 / 16), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8241, "19 0 50l 4xs 1 5 w 2 76epz5rz cre66i9s 0 9uj 9vk 1 9 1s 2 vj5iyvt 1lf9rta8 0 jif jr4 1 h 3k 2 1du3gt55 2jvmu3nk 0 7rn 7wg 1 x 74 2 6vn3w71b \
@r,1 2 p2l2sft 19xtf1ts 1 z 74 0 137h 13i8 2 73bz3gf7 @c,2 71slnlqt @3,2 74vcjb3l @3,1 1 j 3k 1 11 74 1 13 74 0 3z5 3y8 0 13kr 13i8 0 13y1 @r,2 3oa3va8r \
6dp3394w 2 q5chhih @13,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7fmym9u9 @10,2 7e3l6f5v @3,2 7h6c24in @13,2 b 1s 1 l 3k 1 15 74 1 17 74 1 n 3k 1 19 74 1 \
1b 74 0 a7t 9vk 0 k8z jr4 0 14bb @1i,2 1ml 1kw 0 km9 @9,2 151v @9,2 15f5 @3,2 1 2 3 4 5 6 7 8 9 a b -wb6ze 13r -wb76j t @5,2 -j @5,2 @b,3 -d @6,1 u @5,2 \
-k @5,2 9 a c -uil98 -8 -uilgd u @5,2 -j @5,1 t a c -wb7do -d @b,3 @5,1 @b,2 u 8 9 d @v,2 -2y @1b,6 u @b,3 -e @1b,4 @b,3 9 d @v,2 @1b,4 @5,1 -k @5,2 @b,3 \
-d -wb7kt @1b,4 @5,2 7 8 e @2c,3 -2m @2c,7 @2n,b e @2c,3 -7 @11,4 -k @5,2 @2n,4 @6,1 v @b,5 8 e @2c,3 -30 @10,6 v @2n,5 v @5,2 -l @5,2 e @2c,3 @1b,8 \
@2n,5 @1b,6 f 6 7 9 a g -uilni -2d -uilun t @5,2 -i @5,2 @b,3 -c @6,1 u @5,2 -k @5,2 9 d @7,2 -1b @c,4 -j @5,2 @b,3 -d @b,7 7 e @10,3 -y @d,7 a g -wb7ry \
@o,2 v @5,2 @1b,3 e d @7,2 -1c @c,7 @b,3 -d -wb7z3 @b,4 @5,2 6 7 h 9 -uim1s -2g @2,1 s 9 -uim8y 1 @2,1 t @b,3 -10 @b,7 7 h e @a,1 -n @2,1 t e @c,3 u @b,3 \
-12 @b,7 5 6 i 8 9 j @4x,2 -7n @7p,6 t @b,3 @9b,9 j @5d,a @b,3 @80,8 8 9 k @v,2 -2z @10,7 @b,3 @1b,9 k @1b,7 @10,3 @b,3 -e @6o,7 i 8 e @2c,3 -2n @11,7 \
@2n,a v e @2n,a v @b,3 @1c,7 v 8 e @2c,3 -32 @90,4 @2n,5 -y3t3u @9b,4 @5,1 @1b,4 @2n,8 @10,3 @2n,a v f 6 i 9 j @9b,4 @90,6 j @78,2 @9b,4 @7o,3 v 9 k @i,2 \
@80,2 @c,3 @8n,3 k @8n,8 @80,2 i e @10,3 -z @8,1 @10,4 @d,2 @b,3 @8o,8 e @10,3 -1d @c,7 @b,3 -e @6,1 w @5,2 -l @5,2 6 i @90,3 -2h @8d,2 @9b,d 2 @b,2 i \
@90,3 -o -wb868 @90,3 @c,3 h e @9,1 -12 @b,5 -wb8de t 4 5 l 7 8 m @fp,3 -70 @6e,7 @b,3 @5e,5 @ep,3 m @g0,5 @7q,6 @g0,8 -l @5,1 w 8 m @fp,3 -33 @fp,7 d \
@16,2 @80,2 @1b,7 @g0,5 @10,5 v @g0,8 @1b,3 7 8 n a @w,2 -2p @11,5 -y3taz v @b,3 -e @6,1 w @5,2 -m @5,2 n @2n,5 w @1c,5 @2n,7 -y3ti4 @2n,4 n @2c,3 -35 \
@10,7 @b,3 @1b,9 @2n,5 @1b,6 d @16,2 @9c,2 w @1b,5 f l 7 m @h1,3 -2e @81,7 @hc,4 @7p,7 m @h1,3 @81,8 @hc,8 @81,3 7 n @10,3 @9c,2 @8e,5 @1b,6 @8p,6 n \
@10,3 -1f @c,7 @1b,5 @b,3 -m @5,1 x l 7 h m @8p,1 -2i @8e,1 u m @i0,5 m @9,1 -13 @8p,2 @b,2 @8p,2 u 7 h n @a,1 @9c,2 u n @a,1 @c,3 @b,3 -14 @b,7 5 l i 8 \
m j @4x,2 -7y @7p,7 @b,3 @5d,2 @6z,5 w m @g0,5 @7p,6 @g0,8 @9b,5 @fp,3 -34 @6d,4 @7z,3 @g0,4 @1b,8 @g0,5 @fp,6 k @6o,a i 8 n @2c,3 -2s @1c,6 w @b,3 -f \
@80,6 x n j @w,2 @80,4 @11,4 @b,3 -e -y3tp9 @b,3 -m @5,2 8 n @2c,3 -36 @1b,7 @b,3 @1b,9 @2c,3 -7 @10,4 -l @5,2 @2n,4 @1b,6 x f l i m @h1,3 -2f @7d,7 @b,3 \
@gp,8 m @h1,3 -1e @c,7 @hc,b i n @10,3 -10 @1b,c x @8o,5 n @10,3 @9b,8 k g -y3twe @n,4 @5,1 @9b,4 i @90,3 @9b,2 t m @8o,5 @9b,4 u @b,5 i @90,3 -p @90,6 v \
@b,3 -15 @b,4 3 @n,2 o 3 4 p @w0,4 q -uimn7 -6s -sq0px u @5,2 -j @5,2 @b,3 -c -uimud @b,4 @5,2 9 d @7,2 -1c @c,7 @b,3 @n,2 v @b,5 7 e @10,3 -y @o,7 @1b,5 \
@o,3 -k @5,2 e @10,3 -1d @n,6 v @1b,5 @b,6 6 7 r 9 a -sq147 -2m @2,1 b @5,2 j @5,2 9 a -sq1ih -b @2,1 b @5,2 j @2,1 c r 9 d @g,1 -1d @i,2 d -uin8n j @2,1 \
b 9 d @n,4 @5,2 @n,3 7 r e a @h,1 -z @2,1 c @n,2 e @13,2 0 @18,3 -uinmx j @2,1 c r e @13,2 -1e @13,2 @k,3 @10,2 1 @f,1 b @j,2 p @rr,4 @2o,2 -4f @44,7 \
@b,3 @34,8 9 k @3r,a @b,3 -d @y,6 @rr,4 @8,2 -10 @1b,c @52,5 w e @10,3 -1e @5e,7 @b,3 @n,8 6 i r 9 @4v,2 -2m @37,2 @4d,2 @4f,4 @48,2 @4f,3 @5,2 @3u,4 9 k \
@g,1 -1d @i,2 @5,2 @n,4 k @n,3 c k @4h,3 b i r e @h,2 @52,2 @4i,4 @e,2 @4i,2 c @k,2 r e @c,1 -13 @2,1 v e @9,1 0 @2,1 v 4 p @n9,4 @2g,2 -3o @2w,7 @8l,5 w \
@5,2 -l @5,2 m @8a,3 -1f @c,4 @n,3 @9w,8 @3j,3 7 n @10,3 -z @d,7 a q -wb8rn @5i,2 w @5,2 @1b,2 x n d @7,2 -1g @c,7 @b,3 -d -wb8yt @b,4 @5,1 x l 7 r m \
@30,1 -2o @32,2 m @32,3 w @b,3 -14 @b,4 @3q,2 v 7 r n @a,1 -o @2,1 w n @n,5 @b,2 -15 @b,4 @n,2 w p @hx,4 @2j,2 -4n @3o,7 @b,3 @2o,5 @2z,3 m @77,3 @3z,4 \
@2o,3 w k @3b,a i n j @8,2 @8t,2 @31,6 @b,3 -e @6,2 @b,5 n @10,3 -1h @c,7 @b,3 @n,8 l i @3z,8 @3o,3 @3z,5 w @4a,5 i @3o,3 -p -wb9d3 @3o,6 @3z,4 @b,7 3 4 \
s @hw,4 t -sq1wr -77 -sq2b1 u @5,2 -i @5,2 @b,3 -b @b,7 9 d @7,2 -1d @c,4 -j @5,2 @b,3 @n,2 v @b,4 v 7 e @10,3 -z @1b,c @o,6 e @10,3 -1f @c,7 @1b,7 \
-uio17 -k @5,1 w 6 7 u 9 a -sq2pb -2s @2,1 c @5,2 j @5,2 9 a -qxgz5 -d -sq33l c a @3,1 j @5,2 u 9 d @g,1 -1d @i,2 @5,2 @n,4 d @g,1 @n,3 @2,1 k 7 u e @d,1 \
-n @2,1 w e @a,1 -1 @2,1 w @b,3 -13 @b,7 s @he,4 @2b,2 -4j @39,7 @b,3 @4k,9 k @4k,9 v @b,3 -c @3k,7 i e @10,3 @4k,2 @3m,3 @d,3 j @6,2 @o,2 w @3x,5 e k \
@7,2 @4k,4 @c,4 @b,3 -c -uiofh @n,4 @5,2 6 i u 9 @3q,2 @4k,3 @5,2 @3x,4 @4d,2 @3x,5 u 9 k @d,1 -12 @f,2 @j,2 9 k @3p,3 @4i,2 j i @4e,a x @b,3 -14 @b,4 0 \
@4e,2 4 s @gz,4 @21,2 -3q @2h,7 @b,3 @34,6 @2h,2 m d @7,2 -1g @c,7 @b,3 @34,8 7 n @10,3 -10 @d,7 @b,3 -b @b,4 -l @5,1 x n @10,3 -1h @n,7 @1b,5 x @n,5 l 7 \
u m @30,1 -2u @2,1 x m @3d,5 @b,2 -15 @b,7 7 u n -uiotr -n @2,1 x n @c,3 y @b,3 -16 @b,5 -uip81 y s @gz,4 @1l,2 -4r @21,7 @73,4 @2o,7 m @6s,3 @2o,2 @2d,6 \
@b,3 -d @b,7 i n @10,3 @3z,7 x @b,3 @o,8 n @1b,g y @5,2 -m @5,2 l i @3o,3 -2v @31,2 @3o,4 y u m @9,1 -15 @b,5 @3c,1 x i @3o,3 -o @2,1 y n @a,1 @3o,3 \
@3z,7 @9,1 0 @b,2 2 3 v 5 6 w 8 9 x @1g5,2 -ig @1oa,7 @b,3 @1wa,5 @b,3 9 x @1pm,a @b,3 @1oa,9 9 y @1xl,a @b,3 -f @1oa,7 9 y @1oa,a @b,3 @1b,8 w 8 e @2c,3 \
-2q @11,7 x @16z,3 @1hw,6 w e @2n,5 @11,6 @2n,8 @1ax,4 e y @v,2 @1k8,4 @10,4 @b,3 @18a,2 @1b,7 @2n,5 @1hl,6 @2n,5 @19w,5 v f 6 w 9 @16j,3 @1qx,4 @1qa,2 \
@1hq,2 @b,3 @1hl,8 9 y @7,2 -1c @1i8,4 @n,3 @b,3 @n,8 w e @10,3 @18a,2 @d,6 @b,3 @18y,8 e @10,3 @1iw,8 @b,3 @n,8 6 w @208,4 -wb868 @1qm,6 @b,3 -11 @18l,2 \
@b,5 w @1qm,3 @18a,2 t e @18x,5 @1qx,6 @b,4 5 6 z 8 9 10 @6o,2 -7t @80,7 10 @6o,7 @80,4 10 @6o,a @b,3 -f @9b,9 11 @v,2 -31 @10,7 @b,3 -g @1f9,7 9 11 \
@1b,a @b,3 @1b,8 z 8 e @2c,3 -2r @7p,4 -k @5,2 @2n,4 @1j8,7 e @2c,3 -6 @2n,9 @7v,1 @1c,2 @1hw,6 8 e @2c,3 @1k8,7 w @2n,b e 11 @v,2 @1b,4 @10,4 @b,3 -f \
@1hw,7 f 6 z 9 10 @9b,3 @7d,7 @b,3 @7d,2 @9b,7 11 @9b,4 @c,6 @b,3 @n,7 w z e @10,3 -11 @d,7 @b,3 -f @9b,8 @10,3 @9b,2 @c,6 @1b,5 @9b,7 z h 9 @8b,1 @9b,5 \
@1gn,2 t @b,3 @8o,3 9 @1gy,3 t z @90,3 -q @90,4 @n,4 @9b,7 @b,2 u v 5 l w 8 m @fp,3 -7a @6e,7 @g0,4 @5e,7 m @g0,5 @6e,6 x @6p,8 @1oa,3 m @fp,3 @1xl,5 \
@g0,6 @6p,2 @1g,3 @1xl,3 m y @6p,4 @10,6 @b,3 @6p,8 w 8 n @w,3 -2t @1pb,7 @2n,8 @b,3 n @2c,3 -6 @1pb,7 @2n,4 @6,2 @b,5 8 n @2c,3 -38 @10,7 @in,5 @1g,3 -n \
@1b,3 @2n,4 @10,7 @2n,5 @b,3 -n @5,1 y f l w m @h1,3 @1qx,8 @hc,b m @h1,3 @1qx,8 @hc,b w n @in,5 w @1pz,2 @1b,5 @1qa,7 -y3u3j x n y @7,2 @1qx,4 @n,3 x \
@b,3 -f @i,2 @n,5 l w @1qm,3 -2h @1qx,i w @1qx,8 @91,3 @1qx,a v 5 l z 8 m @fp,3 -86 @80,7 @g0,8 @5o,3 m @fp,3 @1wa,2 @5d,6 @b,3 -g @6o,8 m @fp,3 -37 \
@90,6 x @g0,8 @1b,4 @g0,4 @10,7 @b,3 @1b,8 z 8 n @2c,3 -2v @1c,7 @b,3 @an,4 -zwf8a @80,2 y n @2c,3 @1c,8 @2n,5 @85,3 @80,3 8 n @2c,3 -3a @2n,9 @16,1 \
@1b,2 y @1b,4 x n @2c,3 -5 @90,7 @2n,5 @1b,6 f l z m @h1,3 @9b,8 10 @80,4 @7o,6 m 11 @80,4 @1ym,6 @b,3 @80,8 z n @10,3 -11 @d,7 @b,3 @o,2 @8t,3 -n @5,2 n \
@10,3 -1g @c,7 @b,3 -g @b,4 @y,2 y l z @208,8 @8o,4 @29j,6 @b,4 z @90,3 -q -y3uao @90,6 h @8,1 -15 -y3uhu y o 3 v p @vu,4 @1lk,2 -60 @1ud,7 @b,3 @1ud,8 9 \
y @1v0,a @b,3 @n,8 w e @10,3 @1v0,5 @1n7,3 @b,3 -e @1r5,6 w e @10,3 @1v0,7 w y @1m7,3 @1o5,7 6 w r 9 x -uin8n @1v0,2 c @5,2 i @5,2 9 x -uinmx -b @1u8,2 \
@5,2 @1v0,5 y @1yu,3 @1ze,3 9 y @1mn,3 @1uc,3 w @1ud,3 -p @1ud,4 @1nc,4 @1uo,7 @b,3 p @r0,4 @2e,2 -4i @2j,7 @b,3 @36,7 @r0,3 @4h,4 @46,6 @b,3 @36,8 @r0,3 \
@8,2 -11 @1rc,7 @b,3 @1rc,6 @1q1,2 e 11 @7,2 @1rz,5 -k @1uh,2 @b,3 @1qo,8 6 z r 9 10 @30,1 -2n @3u,3 i 9 10 @1y6,7 9 @c,1 -12 @2,1 u 9 @3i,4 z @45,5 u \
@3u,2 2 @45,6 -wb9d3 @b,6 v p @lu,4 @1s,2 -3t @2v,7 @b,3 @1wv,8 m @71,3 -1f @c,7 @7c,4 @2v,7 w n @8,3 -12 @d,7 @6,3 @o,2 @t,3 -m @b,2 n @7,3 -1g @n,4 \
@c,2 y @b,3 -f @n,6 y l @1yi,4 @1uu,7 @1yt,5 @3d,1 @b,6 w r n @a,1 -q @1uj,4 2 -wb9rd @b,4 -16 @b,3 @9,1 @b,3 p @gi,4 @1l,2 -4q @2o,6 @6u,4 @3c,8 m @6j,3 \
@2o,5 @c,3 @6u,b @gi,3 @3z,a @1b,5 @3c,6 n @10,3 -1i @c,7 @1b,5 @b,3 -n @5,1 z l z r m @2z,1 -2p @31,2 @3o,3 @3c,3 @b,2 @1y6,3 @b,2 @3c,2 v z @3z,6 @3n,2 \
r @5,1 -a @5,1 y 3 v s @ge,4 @1sp,2 -6d @1t2,7 @1ju,3 @1td,4 @1t0,3 w 9 @1jv,3 @1sp,5 @c,3 @b,3 -d @1pw,7 w e @10,3 -11 @1mx,7 @1b,4 @b,7 e @1b,4 @7,1 \
@1b,4 @c,2 @1b,4 @n,6 x 6 w u 9 x -sq2pb -2t @1tg,3 k 9 @1xf,5 9 @1tt,3 v @b,2 @1t1,3 @1xr,4 @1lp,2 @1to,8 @9,1 -14 @1lp,2 @b,5 s @fz,4 @1o,2 -4m @3f,5 \
@29,2 @b,3 @2r,2 @2f,6 9 11 @2r,4 @33,6 @b,3 @2r,8 @fz,3 @8,2 -12 @o,7 @b,3 @1po,5 @42,4 @10,3 -1g @c,7 @1b,5 @1pz,6 6 z @3o,3 @41,2 w @3o,5 @b,3 -13 \
@3n,2 @b,4 x z @3o,3 -q @3o,4 @1pd,2 @3z,4 @1qb,3 e @1po,3 x v s @ft,4 @1m,2 -3w @6r,h x m @6g,3 @1sd,8 @6r,5 @b,5 y w n @8,3 @40,2 @d,6 @6,3 -e @1t1,4 \
@b,3 n @7,3 -1j @c,6 @1b,6 @1to,5 z l w @1td,3 @1to,2 w m @1sq,4 @b,3 @1t1,3 @b,5 w u @9,1 -p @3u,3 @5,1 -8 @1xb,4 @fh,3 @19,2 -3y @5p,6 x @b,3 @2c,7 \
@fh,3 @3n,9 y @b,3 @2z,8 @fh,3 @8,2 -13 @1wd,7 10 t -wba5n @30,4 @5,1 @30,3 n 11 @7,2 @3n,4 @c,4 @b,3 @1b,2 z @5,2 -n -wbajx z l z @3n,5 @3c,5 @36,3 -15 \
@36,2 z @6,2 7 @3y,3 @3h,4 1 2 12 4 5 13 7 8 14 @3bh,3 -gl @3a6,7 @3bs,a x 14 a @32h,8 @1bp,2 @b,3 @316,8 8 14 @3bh,3 @1bk,2 @1dw,6 @3bs,a x 14 @3bh,3 \
@32h,8 @3bs,4 @12k,6 x 7 8 15 @2c,3 @1e7,2 @1c,6 @2n,5 @1cw,6 15 @2c,3 @14w,5 @11,3 @2n,5 @17j,7 15 @2c,3 @14w,5 @10,3 @b,3 @18u,2 @14w,6 15 @2c,3 @1b,7 \
y @b,3 @1e7,2 @14w,5 x f 13 7 14 @3ct,3 @14w,5 @149,3 @b,3 @336,8 14 @3ct,3 -1g @3d4,9 @i,1 @3d4,4 @n,4 7 15 a @8,2 @3ef,2 @14w,6 @b,3 -e @157,7 15 @10,3 \
-1h @14w,7 @b,3 @15j,8 13 7 h 14 -wb868 -2j @2,1 v 14 @1e7,5 @b,2 @1dk,2 @b,5 v 7 h 15 @1e7,2 -y3uao v 15 @c,3 w @14w,2 -17 @5,1 y 5 13 i 8 14 @3bb,3 -7h \
@57,7 @3bm,5 @b,6 14 @3bb,3 @1be,7 @3bm,6 @6i,7 14 @3bb,3 -39 @8u,7 @3bm,5 @1b,7 @3bb,3 @1cp,8 @b,3 @1m0,8 i 8 15 @2c,3 @1e1,2 @7j,6 j @6,2 @7u,5 -o @5,2 \
15 @2n,a x @b,3 @7u,7 y 8 15 k @v,2 -3c @1b,7 @b,3 -f -zwfff @1b,4 @5,2 15 @2n,5 @10,6 @2n,5 @b,3 -o @5,1 z f 13 i 14 j @6r,2 -2g @87,7 @b,3 @7u,8 14 \
@3cn,3 @95,2 @c,6 @3cy,4 @n,6 y i 15 @10,3 @1e1,2 @87,6 @b,3 @8i,8 15 @10,3 @95,8 @b,3 @95,9 i @95,a v @95,4 @1dp,2 @b,2 @1dp,3 i @8u,2 -q @1dq,2 @5,2 -b \
@5,2 4 5 16 7 8 17 a @4m,2 -6q @52,7 @b,3 @52,5 -n @5,2 17 @fi,a y @b,3 @6d,9 17 d @v,2 -3d @7d,5 @10,2 d -zwf8b -f @2,1 a 17 @f1,3 t @5w,6 @fc,6 z c \
-zwfmk @b,3 7 8 18 a @t,1 -2x @2,1 b @5,2 j @10,2 18 a @k,2 @10,2 @p,6 a -zwfml -f @2,1 b 8 18 @1o,2 -2h @o,2 @s,2 18 d @d,1 14 @f,2 @2,1 k f 16 7 17 \
@f1,3 -18 @59,7 @fc,5 @b,3 -o @5,1 z 17 @f1,3 -1i @fc,c z @n,5 7 18 @10,3 @7i,2 @d,6 a -y3twf -f @2,1 b 18 d @4,1 -k @6,2 @5,2 k -zwg0v b 16 7 @68,2 -1l \
@6d,4 -c @5,1 z @b,3 6 @6,2 @5,2 -d @5,1 10 5 16 i 8 17 @cp,3 -7u @57,2 @3e,1 -o @47,2 @49,3 17 @cg,3 @59,7 z j @49,3 a 8 17 k @m,1 -2g @52,2 @5,2 i @5,2 \
17 k @52,9 z k @r,1 -g @4n,2 i 8 18 @m,1 -20 @2,1 t 18 @16,2 15 @16,2 @50,2 @e,3 -27 @e,3 @d,3 u f 16 i 17 @b7,3 -17 @40,7 @bi,5 z @3u,1 -o 17 @b4,3 -k \
@k,7 k @4k,4 i 18 j @5,1 -2 @7,2 @4i,1 k 18 @3,1 -9 @2,1 v 16 @b0,3 -19 @4n,7 @b,3 @4n,2 10 @4n,5 o 12 4 p @o6,4 @1a6,2 -69 @1el,6 x @3e1,4 @1bk,7 14 \
@3dq,3 @3a2,5 @n,3 @3e1,5 @b,5 y @o6,3 @8,2 -10 @d,7 @b,3 @1ck,8 15 @10,3 -1j @c,7 @b,3 @n,8 13 7 r 14 -uin8n @1ck,3 14 @1of,3 x r 14 @1fw,4 @b,2 @1cv,3 \
7 @1cc,2 -o @1cc,2 @5,2 -b @5,2 p @io,4 @19,2 -3y @1ik,7 @b,3 @30,8 14 @3de,3 @1ew,7 @3dp,4 @n,2 @1ew,5 @io,4 @8,2 -11 @2p,7 @3f0,5 z @o,5 15 @10,3 @3n,2 \
@c,6 @3f0,5 @b,5 z 13 i @3c,3 -2q @3c,6 @3n,4 -17 @2,1 x @8,1 1 i @3f,2 8 @3k,6 z 4 p @er,4 @17,2 -30 @2n,7 @78,5 @1n,3 -o @5,2 17 @5m,3 -1k @1z,7 d q \
-y3uw3 @2a,3 -y3uw5 -o @eo,3 @5,1 -2 @2,1 c @2,1 l 18 d @4,1 -a @8,4 16 @5o,3 -1g @1z,2 @24,5 @b,3 @2f,2 10 r -y3vhj -c @5,2 p @bu,4 @1m,2 -46 @1r,3 \
@1l,1 @1r,3 j @15,1 -e @2,1 @dl,3 @4,1 -l @1f,2 @5,2 l @5,2 i 18 @1y,3 x @5,2 @1v,2 x 16 @3x,3 -1f @1t,4 @1i,3 i @1o,2 @1t,6 -y3vvt 11 12 4 s @bh,4 \
@174,2 -6o @1bk,7 @39u,4 @17k,7 14 @388,3 @179,2 @n,6 @38j,5 @n,6 @bh,3 @8,2 @1k9,2 @d,6 @1b,7 @188,4 15 @10,3 -1l @7,2 @5,2 -n @5,2 d @197,4 @18k,4 @5,2 \
13 7 u 14 -uiotr -2x @358,2 @18j,2 @186,2 -9 @18m,2 7 @6,2 a @6,1 @18m,3 -a @5,2 s @b8,4 @1b,2 -42 @23,7 @37y,5 @3e,7 @37n,3 @1ea,5 @c,3 k @23,a @b8,3 \
@8,2 @1fl,2 @d,3 @1b,4 -wba5p -d @2,1 c 15 @u,3 @4e,2 z @9,1 -n k @3,1 m @e,2 13 i @2g,2 -1y @1b2,4 @2w,2 y @b,3 @2w,4 -wbay7 @2w,3 4 s @ak,4 @15,2 -32 \
@15,4 a @15,4 17 d @4,1 -m @6,2 @a,2 7 18 @4,1 b @2,1 z @5,2 -b @5,2 16 7 @18,2 -1m @1d,6 10 @b,3 a -wbbch 11 @5,2 -c @5,2 s @9t,3 @t,1 -4b @v,2 @5,2 -a \
@5,2 i @16,2 @1r,2 @1b,3 @b,3 16 i @1b,3 @v,1 10 @5,2 -b @10,2 i -wbay9 a @2,1 p 2 12 v 5 13 w 8 14 @139,3 -i9 @13e,7 @2g9,3 @13p,4 @2ge,4 14 @2pp,5 \
@w0,6 @2pp,8 @w0,4 14 @2pe,3 @1bi,4 @10,4 @w6,3 @2hp,6 @r4,2 14 @2pp,5 @x0,6 @6,3 @2ge,8 w 8 15 @w,3 -2x @yc,6 x x @xc,4 15 @21,3 @s3,8 x @rg,2 @16,4 \
@5,1 @14u,5 @10,3 -3d @t5,3 -n @3,2 @sc,2 a 15 @x,3 @sc,8 y @sc,4 f 13 w 14 @13c,3 @wa,8 @b,3 @12h,8 14 @7,3 @134,8 @2qg,5 @b,6 w 15 @10,3 @14f,8 @1b,5 \
@so,6 15 @i,3 @1y,2 @c,6 @b,3 @2ig,2 @tk,3 13 @1cj,3 -1k @13p,7 @b,3 4 @xc,4 @t0,3 5 13 z 8 14 10 @47,2 -7o @6d,7 @b,3 -g @13z,7 @n,2 @6o,a @2od,c 14 \
@2o2,3 -3c @10,7 11 @5j,1 -h @xx,2 @h,2 @6n,7 @2o7,5 @6n,9 z 8 15 10 @t,1 -2z @v,2 @5,2 @yx,3 @b,2 @yx,a 10 @6j,1 -h @13z,3 15 @1o,2 -2f @13z,3 i @8,2 \
@ym,3 b @5,2 i @75,4 z 14 @2nz,3 @2nn,8 @b,3 @57,3 @75,6 @2nz,3 @75,7 z @2oa,8 @b,3 z 15 @10,3 -13 @10,6 z 10 @6d,1 -g @zb,2 15 11 @4,1 -j @6,2 11 @zd,1 \
j @2,1 c 13 @6a,3 @6q,8 @b,3 @6q,7 10 v 5 16 w 8 17 @bs,2 -70 @45,2 @3h,2 17 x @12g,4 @5,2 @12n,2 b 8 17 @17z,3 t 17 @ay,2 @3y,3 @g,2 w @12y,3 -1q @12y,4 \
16 @12y,2 @b,3 -28 -11p1cr @b,5 v f 16 w 17 x @2o,1 -17 @2,1 c x @2q,3 b 17 y @31,2 @6,2 @a,2 w @12j,2 9 @12j,2 @5,2 -8 @12o,3 @9o,3 @12o,2 @9o,6 w h \
-zwgf4 5 @6,1 11 @5,2 -e @5,2 5 16 z @2o,3 -82 @2o,3 @157,4 @b,3 -27 @29,2 @b,2 @2k,3 z 8 18 @a,1 -1s @2,1 u @2l,5 @b,3 -2a @b,4 @p,2 @2w,3 z 17 @25,1 \
-16 @27,2 @5,2 @2c,3 z @2i,2 8 @2,1 @2s,3 @15b,4 @2i,3 -18 @150,3 @2c,1 @150,2 11 z @6,2 4 -zwgma 11 -zwgf6 -e o 12 v p @fu,4 @vm,2 -5a @10a,7 @2kg,8 \
@vx,3 14 @7,3 @11l,5 @c,3 @2kg,5 @yb,6 @fu,3 @8,2 -13 @d,7 x @x3,2 @o,2 10 @yo,2 15 y @9,2 @2pp,2 @xh,6 y @f,1 -f @x6,2 13 w @wq,2 -1r @10s,4 @2gt,3 @b,3 \
7 @yz,6 10 p @br,4 @1m,2 -42 @1r,7 @b,3 @2f,4 @1i,4 14 @2j8,3 @13c,4 @c,4 11 @6,2 -g @2e,4 @bo,3 @5,1 -3 @zl,2 @5,2 @zf,3 15 11 @zq,4 @a,2 13 @21,3 @zc,5 \
@2h,2 z z @z7,2 6 @b,3 @5,1 @2h,3 v p @9r,4 @v,1 -36 @z,3 k 17 @3,1 -9 @10g,2 w @10m,2 9 @2,1 y @10r,4 y 16 w @z,2 @12k,2 @10g,3 -b -y3vvt 10 @b,3 7 \
@10m,2 -y3vhl -c p @86,3 @q,1 -39 @13,2 @18,5 @141,2 @17,2 o 16 @21,3 -h @r,2 @11i,5 z @x,1 6 @2,1 p 12 v s @7w,4 @xh,2 -5p @wy,7 x @xm,a 14 @10j,3 -1k \
@c,7 y @u6,1 -e @2,1 d @7q,3 @5,1 -4 @7,2 @2,1 l 15 @f,2 -9 @8,4 13 @2c7,3 -1l @109,4 @xo,3 w @uv,2 9 @w6,2 @wb,3 @v5,2 s @75,4 @1j,2 -46 @2a4,2 @xn,2 10 \
@12,2 @16,2 14 11 @4,1 -l @xn,3 l z 15 @4,1 9 @2,1 y @5,2 @1p,2 z 13 @xi,3 @1n,4 @5,1 -9 @1c,2 @6,3 8 @wn,4 @1n,3 v s @6b,3 @u,1 -38 @xo,7 w -y3wa5 a \
@2,1 @6s,3 @q,2 -m @xd,2 @xa,1 -b @2,1 1a s @5t,3 @m,1 -2n @o,2 @l,1 -9 @2,1 18 16 z @g,1 5 @2,1 q @2,1 1b"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block046
