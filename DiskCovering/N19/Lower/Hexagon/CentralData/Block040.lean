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

/-! Deterministic central-range partition subtree with 3351 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block040
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), (1 / 16), (267857142857 / 500000000000)], ![(337 / 320), (1 / 8), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨10188, String.intercalate " " [
  "19 0 50l 4xs 1 3 w 2 76epz5rz cre66i9s 0 9uj 9vk 1 5 1s 2 vj5iyvt 1lf9rta8 0 jif jr4 1 9 3k 2 1du3gt55 2jvmu3nk 0 7rn 7wg 1 h 74 2 p2l2sft 19xtf1ts 1 \
j 74 2 6vn3w71b @x,2 137h 13i8 2 73bz3gf7 @6,1 2 71slnlqt @3,2 74vcjb3l @3,1 1 b 3k 1 l 74 1 n 74 0 3z5 3y8 0 13kr 13i8 0 13y1 @r,2 3oa3va8r 6dp3394w 2 \
q5chhih @16,1 2 1sziur43 36ujjmkg 2 wvlsc85 @1u,1 2 7fmym9u9 @10,2 7e3l6f5v @3,2 7h6c24in @13,2 7 1s 1 d 3k 1 p 74 1 r 74 1 f 3k 1 t 74 1 v 74 0 a7t 9vk \
0 k8z jr4 0 14bb @1i,2 1ml 1kw 0 km9 @9,2 151v @9,2 15f5 @3,2 1 2 3 4 5 6 7 8 9 a -uikuz zd @2,1 @5,3 h @2,1 a 9 a b -spz4s j -spzbx s b -uil98 -i @5,2 a \
@6,2 -b @b,5 -uilgd s 8 9 c @s,1 -2t @u,2 @5,2 h d -uikuy 9 -uil23 s 9 c @m,2 -8 @r,7 @b,3 -b @6,2 @b,5 7 8 e a @w,2 -2f @w,2 @5,2 -i @5,2 @b,3 -b @b,7 e \
@23,3 -8 @11,4 -j @5,1 t @2e,4 @6,2 @b,5 8 e c @v,2 -2w @v,1 t @5,2 -j @5,2 @b,3 -c @b,7 e @2c,3 -9 @10,7 @2n,5 @b,6 f 6 7 9 a g -spzj2 -2e -spzq7 s @5,2 \
-i @5,2 @b,3 -a @b,7 9 c @7,2 -1a @c,4 -h @5,2 @b,3 -b @b,3 -uilni @n,2 t 7 e a @8,2 -v @d,7 @b,3 -b -uilun t @5,2 -j @5,2 e c @7,2 -1b @i,2 @c,5 @b,3 \
@n,8 6 7 h 9 -spzxc -2f @2,1 s 9 -sq04i -1 @2,1 t @b,3 -10 @2,1 t @b,5 7 h e @a,1 -k @n,2 e @a,1 0 @n,3 @b,2 -11 -uim1s t @b,5 5 6 i 8 9 j @7m,1 -7b \
@4z,2 a @6a,2 j @6l,a 9 j @5a,a @b,3 @7x,8 8 9 k @v,2 -2u @10,7 @b,3 @6l,8 9 k @1b,a @b,3 @1b,8 i 8 e @2c,3 -2g @1c,4 @11,3 @2n,5 t d -wb6ze -k @7x,3 \
@2c,3 @98,2 @2n,b @b,3 -k @5,1 u 8 e @2c,3 -2x @2c,7 k @16,2 @2n,4 @5,1 @98,4 @2c,3 @1b,8 @b,3 -c @16,2 @98,7 i 9 j @8a,2 -2d @8x,7 j @7a,3 @7l,4 @98,4 k \
@7,2 @98,4 @8k,4 @b,3 @7x,2 @b,4 @7x,2 i e @10,3 -w @8a,4 @d,2 @1b,4 -a @98,8 @10,3 -1b @c,7 @1b,5 @b,5 u 6 i @8x,3 -2g @98,4 @8l,4 @98,4 @b,6 i h e \
@8v,1 -l @8x,5 -uim8y t @b,3 @98,6 @b,2 4 5 l 7 8 m @fm,3 -6k @5e,7 a @5e,a m @fx,5 @5e,6 @fx,8 @6p,4 m @fm,3 -2y @10,7 c @1b,3 -wb76j u @80,3 @5,2 m \
@fx,5 @6e,3 @10,3 @b,3 @6p,5 @b,3 7 8 n @2c,3 -2i @w,1 @91,4 @11,2 @2n,4 @1c,7 n @2n,8 @11,3 a b -wb7do @2n,2 u @5,2 @2n,4 n @2c,3 -30 @10,6 @2n,c n c \
@v,2 @1b,2 @10,6 @b,3 -b -wb7kt @b,3 -l @5,1 v f l 7 m @gy,3 -2e @8e,7 @h9,b m @h9,4 @c,7 @h9,5 u @5,2 -k @5,2 7 n @ik,4 @o,7 @b,3 @9c,2 @o,6 n @10,3 -1d \
@c,7 @1b,b l 7 h m @8c,1 -2h @2,1 u m @i9,2 @8e,1 u @b,3 -12 @8p,2 m @9,1 @8p,2 u 7 h n @9c,3 u n @c,4 @b,3 -13 @n,2 @b,5 5 l i 8 m j @4x,2 -7l @fp,5 \
@52,2 @b,3 @5d,2 @8b,4 @5,2 m @g0,5 @7p,6 @b,3 @80,4 @6o,5 m @fp,3 -2z @6d,7 @b,3 -d @9b,8 @g0,5 @10,6 k @6,2 @1b,6 @6t,2 i 8 n @2c,3 -2k @11,7 @2n,5 \
@80,7 j @80,3 @7p,4 @11,3 @b,3 -c @7v,2 @80,5 8 n @2c,3 -31 @2n,c v @5,2 -l @5,2 n @2c,3 @1b,7 v @b,3 -d @1b,7 f l i m @h1,3 @9b,2 @ge,6 @b,3 -c @7d,4 \
@9b,4 @h1,3 -1c @c,7 @hc,5 @80,6 i n @in,5 @d,5 v j g -wb7ry @1b,2 v @5,2 -l @5,2 n @10,3 @9b,4 @c,1 @10,3 k @6,2 @1b,4 @b,2 -wb7z3 v l i @9b,5 @90,6 \
@9b,b i @90,3 -m @9b,c @b,3 1 @b,2 o 3 4 p @vx,4 q -sq0ir -6p -qxelh s @5,2 -h -sq0px r @b,3 -9 @6,1 @b,5 s 9 c @7,2 -1b @c,7 @b,3 -a @b,7 7 e @10,3 -v \
@8,1 t @5,2 -i @d,2 @1b,8 @b,2 t e @10,3 -1c @n,6 t @1b,5 @b,3 -j @5,2 6 7 r 9 -qxezr -2k -sq147 t 9 -qxfe1 -2 @2,1 u r 9 @9,1 -10 @2,1 u @b,3 -sq1ih u 7 \
r e @a,1 -k @c,2 e @a,1 @c,2 v @b,3 -12 @2,1 v e c @c,3 b @5,2 k @2,1 a p @qu,4 @1r,2 -4k @37,7 @b,3 @27,5 @35,3 9 k @45,4 @2u,6 @b,3 -b @b,7 i e @10,3 \
-w @d,7 @1b,a t e @10,3 @45,5 @3u,2 u @1b,5 u @45,6 i @3u,3 -2l @3u,4 -1 j @3v,2 @39,2 @e,3 -1c @e,3 @3e,2 -1 @c,2 @5,2 @j,2 b i @43,3 -w j @j,2 @2,1 b e \
@e,2 -c @g,2 @5,2 @l,3 r e k @13,3 b @5,2 @p,2 b e @13,2 @n,3 @5,2 @2,2 b 4 p @mc,4 @2g,2 -3q @38,7 @b,3 @3j,2 @2w,6 m @7d,3 -1d @c,7 c q -uimn7 @n,4 \
@5,1 @3u,3 7 n a @8,2 @4u,2 @d,6 @b,3 -a -uimud @b,3 -k @5,2 n @10,3 -1e @c,4 -j @5,2 @1b,4 @n,6 v l 7 r m @36,1 -2n @81,2 m a @81,4 @5,2 @38,3 @h,3 -1d \
@h,3 @8i,9 b 7 r n @g,1 -v @i,2 n @5e,3 v r n c @a,1 -14 @4j,2 -uin8n k n @r,2 @5t,3 @2,1 l p @hi,4 @3p,2 -4g @4h,3 @36,4 j @3u,4 @b,4 @2o,2 m k @7,2 \
@4h,4 @n,4 @b,3 -b @3h,7 i n @10,3 -w @3j,7 @b,3 @o,2 v @4h,6 @10,3 @4h,2 @c,6 @1b,5 @b,5 v l i r m @7o,2 -2m @37,2 @5,2 @7v,3 m @8i,7 @4n,5 @8d,2 -1e \
@8i,4 @2,2 b m @8i,a i r n @14,2 -w @4g,1 @4i,4 @13,2 @4i,2 c -uinmx k r n @c,1 -14 @2,1 @5a,3 0 @b,1 v 3 4 s @ib,4 t -qxfsb -71 -qxg6l s @5,2 -h @5,2 \
@b,3 -9 @b,7 9 c @7,2 -1b @c,7 @b,3 @n,7 @1e8,4 @8,2 -v @1b,9 -sq1wr -8 @b,3 @5,1 @b,3 e @10,3 -1c @c,6 t c @6,2 @1b,2 t @5,2 -i -sq2b1 t 6 7 u 9 -qxgkv \
-2r @2,1 v 9 -qxgz5 -3 @2,1 v @b,3 -10 c @c,2 @2,1 b @e,2 -e @e,2 7 u e @a,1 -j a @f,4 e @f,3 w u e @r,2 -12 @c,2 @5,2 l @h,3 c @i,3 b @5,2 l @5,2 s \
@in,4 @2j,2 -4o @36,7 @b,3 @2j,4 @5,1 -i @5,2 9 k @36,6 @46,4 k @31,2 -a @36,4 @y,3 i e j @8,2 @4h,2 @3j,4 @5,2 @b,3 -9 @3p,2 @3u,5 e @10,3 -1d @c,6 u \
@1b,4 @b,7 6 i u 9 j @4i,3 c @5,2 @2,2 c 9 j @36,1 -f @2,1 c @5,2 k @3d,2 u 9 k @g,1 -1c @3v,2 @5,2 @2,2 b 9 @g,2 @40,2 c @5,2 @n,3 i u e @14,2 -v @j,2 \
@5,2 @o,2 c e @16,2 @4o,3 @5,2 @4o,3 u e @g,2 -1e @i,2 k -sq2pb @2,2 c e @1b,4 b @5,2 @n,3 4 s @j5,4 @2y,2 -3r @3q,7 @b,3 @41,8 m @87,3 @41,7 @8i,5 @3w,2 \
@5,2 -j @5,2 7 n @10,3 -w @d,7 @1b,5 @b,5 v n @10,3 -1f @n,7 @b,3 @5c,2 v @b,5 l 7 u m @91,2 -2s @41,2 @5,2 l @3e,1 b m @96,5 m @91,2 -13 @3q,2 c @3v,4 m \
@96,5 -sq33l l 7 u n @d,1 -k @2,1 x n @a,1 -3 @2,1 x @b,3 -14 @2,1 w @b,2 -2 @b,2 s @j2,4 @20,2 -4k @7h,7 @b,3 @2g,2 @2r,6 m @84,3 -1e @c,7 @b,3 @4e,8 i \
n @10,3 @4e,7 v @1b,5 @3r,3 -k @4e,3 @10,3 -1g @43,7 @9q,5 @b,5 v l i u m j @30,1 -2t @49,2 @2,1 l m @87,2 -2 @3u,4 u m @47,2 @4e,2 @h,4 @3l,4 i @3x,3 -l \
@3x,7 @48,a y 2 3 v 5 6 w 8 9 x @1i7,2 -hk @1q7,7 @b,3 @1rj,9 x @1zf,7 @1r8,3 @b,3 @1zf,9 9 y @1zf,a @b,3 @1kt,8 9 y @1b,9 t @b,3 @1a7,2 @1b,6 w 8 e x \
@1ji,3 @11,7 @b,3 @1cu,8 e @2n,5 @11,6 @2n,c e y @v,2 -2x @10,7 @b,3 @1b,9 @2n,5 @1e5,6 y @1cu,4 t @5,2 @1b,2 u f 6 w 9 x @189,2 -2d @1ji,7 @b,3 @18w,2 \
@1ru,5 t 9 y @1ji,7 @c,2 s @b,3 @1rj,8 w e @10,3 -x @1av,7 @b,3 @222,9 @1b,8 @10,3 @b,3 @1c5,8 6 w @222,4 -uim1s @1su,8 @9,1 -10 @b,4 @19k,2 s w @1su,7 \
@1a7,3 @1su,8 @1ji,5 6 z 8 9 10 @7p,2 -7h @6o,7 10 @1st,8 @5d,2 9 10 @6o,a @b,3 @1y7,8 8 9 11 @6o,3 @1b,6 u @b,3 @1gv,2 @1b,5 u 9 11 @1b,a @b,3 @6o,8 z 8 \
e @2c,3 @1ji,2 @2c,6 @b,3 @1ku,5 @80,4 @2c,3 -7 @11,7 10 @1i7,3 @1ku,7 8 e @2c,3 -2y @2c,7 @2n,5 @1jt,6 e 11 @1st,8 @10,2 @b,3 @1kt,2 @b,6 f 6 z 9 10 \
@9b,4 @7d,6 @b,3 @9b,5 @b,3 9 11 @80,a @b,3 @n,8 z e @10,3 @9b,2 @1b,b @8o,5 @2o,3 @1kt,7 @1ji,3 @1b,5 @1ji,3 @n,3 6 z @90,3 -2g @90,3 @1ik,3 @9b,4 @8o,3 \
@b,4 s z @90,3 @1ji,2 @90,3 @n,4 @9b,4 s @b,2 2 @b,2 v 5 l w 8 m @fp,3 -6s @53,7 @b,3 @1rj,9 x @1y7,a @b,3 @5e,7 v 8 m @fp,3 @1zi,7 u @b,3 @1b,9 @fp,3 -7 \
@6e,7 @b,3 @1q7,5 @b,3 w 8 n @2c,3 -2l @11,4 @1r8,3 @2n,5 @1rj,7 @2n,4 @1r8,7 @2n,c n @2c,3 -33 @10,7 @2n,5 @1b,7 @2n,a v @2n,8 @1su,5 w m @h1,3 @1su,2 \
@7e,6 @in,5 v @b,5 m @h1,3 @81,8 y @1s6,7 @b,3 w n x @8,2 @9c,2 @d,6 @b,3 -c @1s2,2 @1s7,5 n @10,3 -1e @c,4 -l @5,2 @1b,4 @b,6 w l w @1su,8 @8p,4 @1su,7 \
@b,2 u w @1sj,3 -n @1sj,7 @1su,4 -wb868 @225,3 @b,2 v 5 l z 8 m @fp,3 -7s @7p,7 @g0,8 @80,4 @fp,3 @5d,8 @g0,4 @9b,9 @fp,3 @1zi,8 @g0,5 @6o,6 m @g0,4 \
@90,7 @b,3 @9b,7 v z 8 n @2c,3 -2o @11,7 10 d -y3t3u @1c,4 @5,1 @80,4 @2n,5 @7p,6 @2n,5 w @225,7 @2c,3 -34 @10,6 w 11 @6,2 -e -y3taz @b,4 @5,1 w n @2c,3 \
@1b,8 @2n,8 @b,2 w f l z m 10 @6x,2 -2f @80,7 @b,3 @80,7 u m 11 @7,2 @20u,2 @8c,6 @b,3 -d @8n,7 z n @10,3 -y @8d,7 @b,3 @o,5 @b,3 n @10,3 @9b,7 w @1b,5 w \
@9m,5 l z @9b,8 @hp,3 @9b,4 @8o,2 @9b,5 z h n @a,1 -n @2,1 @9b,4 -wb8de u @b,3 @9b,4 @9,1 2 @b,2 o 3 v p @w0,4 @1op,2 -6q @1y0,7 @b,3 @1wp,8 9 y @20u,a \
@b,3 @1wp,7 @w0,4 @8,2 -x @o,7 x @1q0,7 @b,3 e y @7,2 @1b,4 @c,4 @b,3 @1q0,8 6 w r 9 x @1y1,3 b @5,2 @1op,3 9 x @1o2,4 @5,2 @1x7,4 9 y @1x7,4 @5,2 @n,4 y \
@n,4 @5,2 @n,3 w r e @16,2 -w @1b,7 e @1b,7 @1q0,4 e @16,2 @1uo,2 @1b,6 e @1b,4 c @1b,5 p @s0,4 @3v,2 -4n @40,7 @b,3 @4o,4 @1to,4 9 11 @5b,a 11 @40,3 \
@n,7 @s0,3 @8,2 @5b,4 @4o,2 @4d,1 @1b,3 @4o,9 e @10,3 -1d @1tp,4 @c,3 @b,3 -c @1u0,7 6 z r 9 10 @1u0,4 @5,2 @4o,4 10 @3d,4 @5,2 @5b,5 11 @5b,4 @5,2 i \
@2,1 c 9 11 @4n,4 @5,2 @n,2 c z r e @16,2 -y @1b,5 -uin8n c e @1b,4 b @5,2 @5b,5 @16,2 @5b,3 11 @l,1 @n,2 b e @16,2 -b @1b,7 v p @o0,4 @2y,2 -3v @3q,7 \
@b,3 @1xe,8 m @91,3 @22i,8 @9c,5 @n,6 w n @10,3 -x @1b,i n @10,3 -1f @c,7 @1b,b l w r m @97,2 @23u,2 c x @3e,4 m @97,2 @3e,3 @9c,6 m @97,2 -1e @1yo,3 j m \
@94,2 0 @f,2 @1yo,2 w @1yp,3 -m @1yp,3 @a,1 @1yp,2 @b,4 -15 @2,1 w @b,4 v p @j6,4 @23,2 -4j @36,6 v @b,3 @7v,8 m @87,3 @22i,7 v @8i,b @j6,3 @8,2 -y @8,1 \
w @5,2 -l @5,2 @1b,5 @b,6 n @10,3 -1g @c,7 @1b,5 w q -wb8rn @b,3 l z r m 10 @30,1 -2n @22i,4 m @8a,2 @35,2 @3u,3 r m @c,1 -13 @2,1 u m @3t,4 z @3u,3 -n \
@45,a @235,4 @b,4 3 v s @jb,4 @1mk,2 -74 @1xq,7 @b,3 @217,8 9 y @7,2 @1yo,2 @c,6 @b,3 @1pl,5 @b,3 w e @10,3 @1oy,2 @o,6 @b,3 @o,7 u e @10,3 @1q9,8 @1b,a \
u 6 w u 9 x @1yo,3 b @5,2 @1y1,4 x @1y1,4 @5,2 @1ws,2 c u 9 y @g,1 -1d @i,2 @5,2 @1ti,3 9 y @n,3 b @5,2 @n,3 w u e @16,2 -x @j,2 x @1y1,5 @1b,4 b @5,2 l \
-sq33l c u e y @g,1 -1f @i,2 @5,2 @n,4 @1b,4 c @k,1 k s @j8,4 @2u,2 -4f @3x,7 @b,3 @4l,8 9 11 @1yk,4 @c,6 @b,3 @n,8 @j8,3 @8,2 -x @4l,7 @1b,8 @b,2 v e \
@10,3 @58,7 v @b,3 -b @1uh,7 6 z u 9 10 @23w,4 10 @38,1 @1ud,2 c 9 10 @3a,4 @5,2 @58,5 11 @g,1 -1e @i,2 @5,2 @3x,2 b 9 11 @g,1 -d @i,2 11 @3y,2 @2,1 b z \
u e @16,2 @58,2 @1v0,3 e 10 @1ue,3 @4i,3 @lq,3 @1vh,3 @1zu,3 e @c,1 -1 @2,1 w v s @it,4 @2j,2 -3l @3m,7 @8u,5 @2z,6 m @8j,3 @226,2 @c,6 @8u,5 @1yf,6 w n \
@10,3 @4x,2 @d,6 x t -uio17 @o,4 @5,1 @b,2 w n @10,3 @1z3,4 @c,4 y @6,2 @4x,4 @b,2 -uiofh w l w u m @1z2,3 w @1yj,5 @b,3 @1y7,2 x @b,5 w @1yj,3 -m @232,4 \
@1yu,6 -15 @b,4 @40,2 x s @ib,4 @21,2 -4o @20t,7 @b,3 @6y,5 @2c,3 m @7a,3 @21r,7 @7l,3 @2o,6 @b,3 @ib,3 @8,2 -y @3c,7 @b,3 -b @37,2 @3c,5 n @10,3 -1h \
@c,7 @b,3 -c @b,7 l z @3z,8 @71,3 @3z,b z @3z,a y @3z,4 -uiotr @3z,6 1 2 12 4 5 13 7 8 14 @3je,3 -gc @19l,7 @3jp,b 14 @3je,3 @3ae,8 @3jp,4 @b,7 8 14 \
@3je,3 -32 @19k,6 u @3jp,5 @b,5 v 14 @3jp,4 @10,7 @3jp,8 @b,3 7 8 15 @2c,3 @1k7,2 @11,6 a @1aw,a 15 @2c,3 @19l,8 @b,3 @3d1,9 15 @2c,3 -35 @10,7 c @6,2 \
@2n,4 @5,1 -m @1aw,2 15 @2n,5 @1bw,3 -m @5,2 @b,3 @1b,5 @b,3 f 13 7 14 @3kq,3 @1aw,2 @3b3,6 a @3b3,4 @1ik,6 14 c @19l,3 @n,6 v @b,3 @1iw,7 v 7 15 @10,3 \
-v @d,7 @b,3 @o,2 @1a9,3 -m @5,2 15 @10,3 -1f @n,7 @b,3 -b @b,6 w 13 7 h 14 -uim1s -2j @1jk,2 14 @1jk,5 @b,2 -14 @b,7 7 h 15 -wb868 -l @1aw,2 15 @1aw,3 v \
@b,3 -16 @2,1 v @b,5 5 13 i 8 14 @3je,3 -7y @1qv,7 @3jp,5 @6z,3 -m @80,3 @3je,3 @6o,8 @3jp,c 14 @3je,3 @1hk,4 @1b,4 k @7z,a 14 @3je,3 @1b,8 @3mc,4 @b,7 i \
8 15 j @w,2 -2n @11,7 @b,3 -d @7v,2 @80,6 @3mc,5 @80,6 @b,3 @1k7,5 @b,3 8 15 @2c,3 -36 @10,7 @2n,4 @1b,8 @3mc,5 @1l7,6 k b -y3ti4 @2n,2 w @5,2 @9b,5 i 14 \
@3kq,3 -2g @7d,7 @b,3 @7d,7 @40,3 @1s7,a @b,3 @8n,8 i 15 @10,3 -x @d,7 @3mc,4 @9b,8 @10,3 @9b,2 @c,6 @1b,b 13 i @90,3 -2i @8o,2 @9b,7 @9,1 -14 @b,5 \
@1jk,2 i @90,3 -m @90,3 @a,1 @9b,a @b,4 4 5 16 7 8 17 @fp,3 -72 @1pa,6 @g0,4 -c @b,4 @5e,3 17 @g0,5 @6e,6 a @59,2 @6p,4 @5e,4 8 17 @fp,3 -37 @6e,7 @b,3 \
@6p,8 17 @fp,3 @1b,4 @10,4 c @1b,4 x @5,2 -n -y3tp9 x 7 8 18 @2c,3 -2p @11,4 -n @5,1 x @in,4 @b,7 18 @2c,3 -7 @w,1 @1c,4 @11,2 @2n,4 @6,2 @1c,5 8 18 \
@2c,3 -3a @2n,c x @1b,6 @2c,3 @1b,2 @10,6 @2n,4 @b,7 f 16 7 17 @h1,3 -2h @73,7 @in,4 @b,7 17 @h1,3 -1g @c,7 @in,5 @b,5 x 7 18 @10,3 @9c,2 @22o,3 -n @5,2 \
a g -y3twe @o,2 x @5,2 @b,3 18 @10,3 -1i @c,4 @10,3 c @6,2 @1tj,2 @n,4 -y3u3j y 16 7 h 17 @8c,1 -2k @8e,2 17 @8p,5 @b,2 @8p,3 @b,5 7 h 18 @9c,3 w 18 @c,3 \
w @b,3 -18 @b,7 5 16 i 8 17 @fp,3 -8b @6d,7 @b,3 @1yw,2 @5d,6 17 j @5d,3 @80,7 @b,3 @6o,9 17 @fp,3 -39 @10,7 @b,3 @1b,9 @fp,3 @7z,7 w @b,3 @1b,8 i 8 18 \
@2c,3 -2r @11,7 @in,5 @b,3 -o @5,1 y 18 @2n,4 @11,7 @2n,c 18 @2c,3 -3b @2n,c y d -zwf8a @1b,4 @2n,5 @10,5 y @b,3 -e @6,2 @5,2 -o @5,2 f 16 i 17 @h1,3 \
@9b,7 x @b,3 @7d,4 @9b,5 @h1,3 @9b,7 x k @80,8 @5,2 i 18 j @8,2 @9b,4 @d,4 @b,3 -c @8j,1 @8o,6 18 @10,3 -1i @c,6 @1b,5 @i,2 @9b,6 i @9b,a w @b,3 -17 @b,4 \
@227,2 v i @90,3 @22u,2 @90,5 x h -y3uao -19 @5,1 y o 12 4 p @vu,4 @1lb,2 -64 @3pf,7 @3uj,5 @b,3 @1lm,2 @vu,3 @1qq,a @b,3 @1qq,8 @vu,3 @8,2 @3rd,2 @d,6 \
@b,3 @o,2 @1n8,6 15 @10,3 -1h @c,7 @1b,8 @b,3 13 7 r 14 -uin8n -2o @1ql,2 14 @3py,2 @1mr,3 @b,2 @1qw,2 v 14 @1mr,4 7 r 15 @1rj,3 x 15 @a,1 @n,4 @b,2 -16 \
@y,2 @b,2 @n,3 p @qi,4 @1l,2 -4n @3o,7 @3vc,4 @21,7 14 @3tq,3 @1q8,2 @3b,6 @3u1,5 @2z,6 @qi,3 @1w0,4 @10,6 j @1qr,2 @o,4 @1qw,4 15 @10,3 @3z,4 @c,4 k \
@n,8 -wb8yt @qi,3 @3z,5 @3o,6 @3z,b i @3z,5 @3o,5 x @b,3 -17 @4a,4 @n,3 4 p @l6,4 @22,2 -3m @1r,4 -m @5,1 x a @22,7 @b,3 17 c @7,2 -1i @2p,7 @b,3 -b \
@2k,1 x @n,3 @5,2 @l6,3 @8,2 -x @d,4 -n @5,2 @1b,4 @o,7 18 @10,3 -1j @c,7 @1b,b 16 7 r 17 @30,1 -2q @32,2 17 @7c,3 x @b,3 @3d,3 @b,4 y 7 r 18 @40,2 \
-wb9d3 x 18 @3p,3 y r 18 @9,1 -19 @b,5 -wb9rd y p @fu,4 @1l,2 -4w @5l,2 @5q,5 @6o,4 @2z,6 y 17 @6d,3 @2o,8 @b,3 -c @i,2 @n,5 @fu,3 @8,2 -y @o,7 @b,3 @o,8 \
18 @1b,a y @b,3 -d @6,1 z @5,2 -o @5,2 16 i @3o,3 -2r @31,2 @3o,2 @7c,4 17 @9,1 -18 @b,6 y i r @9,1 -n @3i,2 @5,2 -c @5,2 12 4 s @fn,4 @1k4,2 -6h @1nk,7 \
@3r1,5 @b,6 14 @3qq,3 -1h @1kw,7 @3r1,7 @1kj,4 @fn,3 @8,2 @1ov,2 @1jy,3 -l @5,2 @b,3 -a @1k9,4 -l @5,2 15 c @1kw,3 @1ok,7 @b,3 @n,8 13 7 u 14 -sq2pb -2u \
@1k9,2 14 @3ra,3 y @b,3 -16 @2,1 y @b,5 7 u 15 @3np,3 y 15 @1kw,5 @b,2 -17 -uiotr @b,5 z s @fn,4 @31,2 -4t @1ok,7 j @1o8,4 @1mx,4 @3z,3 k @2o,4 @c,6 @b,3 \
@2o,7 x @fn,3 @1ov,3 @1nx,7 @1b,4 @j,2 @3z,6 @10,3 -1i @10,7 @b,3 @n,7 x 13 i @3o,3 -2w @3o,4 @3c,4 @3z,4 @4a,3 @b,3 i @3o,3 -m @3o,4 @1ok,2 @3z,3 @9,1 \
@3z,6 -uip81 z 4 s @fn,4 @1m,2 -3q @2e,7 @6o,5 @b,3 -m @5,2 17 @6d,3 -1j @c,7 @6o,5 @b,6 @fn,3 @7z,3 @d,6 y @b,3 @3d,2 @1wc,3 @b,3 18 @10,3 -1l @n,7 @b,3 \
@n,5 -n @5,1 z 16 7 u 17 @30,1 -2y @2,1 z 17 @32,4 @b,3 -19 @b,7 7 u @9,1 -l @6,1 x @5,2 -a @5,1 y s @fb,4 @19,2 -42 @2p,7 @6c,5 @2c,5 @z5,3 @3n,9 y @b,3 \
@1v7,2 @2z,6 @fb,3 @8,2 -z @d,7 @1b,8 @30,3 18 @10,3 @3n,2 @c,6 k t -wba5n @1b,2 z -wba5p -n 16 i @39,3 -1z @6m,2 @2v,1 -1 @30,5 i @6,2 d @6,2 @5,2 -b \
@3m,2 2 12 v 5 13 w 8 14 @3d2,3 -i9 @1jv,7 @103,3 @1l7,6 @1db,2 14 @3d2,3 @1l7,8 @3dd,5 @b,5 @1b,3 y @v,2 @1t6,8 @b,3 @12j,2 @1b,7 @3dd,5 @1jv,6 @3dd,5 \
@1es,6 w 8 15 @2c,3 @1d6,5 @1bv,3 @b,3 @157,8 15 @2n,5 @16i,6 @12q,3 @1ft,6 @15i,2 8 15 @2c,3 @1ft,8 @b,3 @1b,9 @13f,3 @1b,6 @10,2 @b,3 @1d6,9 13 w 14 \
@13f,3 @1mi,2 @34g,6 @3ep,8 @b,2 w 14 @3ee,3 @1l7,5 @3ep,8 @1dh,6 w 15 @10,3 @36p,2 @o,5 w @b,3 @156,8 15 @10,3 @156,2 @c,6 @b,3 @n,7 x 13 w @1m7,3 -2j \
@1m7,6 v @b,3 -15 @13v,2 14 @1d6,4 w @1m7,3 @36p,3 @1m7,2 @147,3 @1mi,a w 5 13 z 8 14 @3d2,3 -85 @7p,7 @3dd,4 @5o,7 @n,2 @9b,9 w 10 @1mh,b 14 @3d2,3 \
@1t6,8 @3dd,5 @1b,7 11 @6o,7 @1b,3 @b,3 @1aj,2 @b,4 @5,2 z 8 15 @2c,3 @1d6,2 @11,6 @b,3 @80,9 @2c,3 @1bv,5 @80,3 @2n,4 @1ms,7 8 15 @2c,3 @1ft,8 @2n,a x \
@n,2 @1b,a @2n,5 @b,5 @9b,3 z 14 @3ee,3 @9b,7 @3ep,6 @8o,6 14 @3ee,3 @9b,7 @3ep,9 @80,3 z 15 @10,3 -z @8d,7 10 @1ce,2 -e @1m5,7 15 11 @7,2 -1h @c,7 @b,3 \
-e @1d6,7 13 z @9b,7 @3f2,4 @9b,8 @b,3 z @9b,j @b,3 v 5 16 w 8 17 @59,3 -7b @5e,7 @g0,b 17 @4y,3 @1jv,8 @g0,4 @1mi,9 @fp,3 @1t6,2 @10,6 @g0,b 17 @g0,4 \
@6e,7 @b,3 @6p,5 @1k6,3 w 8 18 @w,3 -2t @2n,9 -zwf8a @1l7,9 @2n,5 @16,3 @2n,6 @1l7,5 @1c,3 8 18 @v,3 -3d @1b,3 @5,1 @2n,5 @1b,2 -zwfff @1b,4 @5,2 18 @v,3 \
-6 @1m7,7 @2n,5 @b,5 z f 16 w 17 @7w,3 -2i @7e,7 @6,3 @1tv,8 17 @7l,3 @1ui,8 @b,3 @1l7,2 @n,6 w 18 @8,3 -z @8e,7 @b,3 @8p,8 18 @7,3 -1j @c,7 @6,3 @n,2 z \
@5,2 -o @1mi,3 @1m7,4 @1mi,5 @8e,2 @1mi,b w w @1m7,2 -o -y3uhu y @5,2 -d @5,1 z 5 16 z 8 17 @fd,3 -7n @6c,7 @fo,7 @5c,4 @n,2 @51,4 @7d,6 @b,3 @7o,8 8 17 \
@fd,3 -3c @1b,6 y 11 @16,2 -f @7n,7 @n,2 @1b,a @b,3 -f @7n,7 z 8 18 10 @w,2 -2v @11,5 @7d,2 10 -zwf8b -f @2,1 a @h,2 @q,2 t @2h,c y b -zwfmk @7i,3 8 18 \
@26,3 -3f @10,2 @x,1 -o 11 @3,1 j @2,1 b @e,2 @r,2 s @m,2 @8k,5 11 @x,2 @28,2 z -zwfml -o f 16 z 17 @g7,3 @6j,8 @gi,4 @b,6 x 17 @gi,4 @86,7 @gi,b z 18 \
@10,3 @8h,5 @7j,2 z @1b,8 @b,3 18 @10,3 @1y,8 @1b,5 z -y3twf -o 16 z @7m,2 -1m @1ty,2 @5,2 -c @7w,2 @b,3 7 @7x,2 @82,5 o 12 v p @uf,4 @1mf,2 -66 @1ps,7 \
@3l4,5 @1ps,6 14 @3kt,3 @1qf,7 w @1hn,3 @3gn,8 @uf,3 @1ig,3 @d,7 @b,3 @1ig,2 @1ir,6 15 @10,3 -1h @c,7 @b,3 @1ig,2 @5,3 @b,3 13 @1q4,4 -2p @1ue,3 @1qf,7 \
@1tr,3 @b,5 @1u3,4 @1qf,c @1j3,2 @b,5 p @p3,4 @37,2 -4r @2o,7 10 @3c,8 @1mq,2 14 11 @7,2 @3km,4 @n,4 @b,3 @3b,8 @p3,3 @8,2 -z @d,7 @1b,4 @3z,8 @10,3 -1i \
@3o,7 @b,3 @3z,5 @1n2,3 13 z @3z,e @3p9,3 @b,5 z r 15 @1mg,2 @2,1 @3z,3 1 @3z,4 @9,1 @3z,2 @b,4 -wb9rd x v p @jr,4 @1m,2 -3s @1oh,7 @6,3 @22,8 17 @7,3 \
@1p4,2 @c,6 @6o,a @jr,4 @40,4 @o,6 @1b,5",
  "@1ps,6 18 @i,3 -1k @n,6 z @1b,8 @b,3 16 w @1q4,3 @1qf,6 @1py,4 -19 @5,2 w @6,2 a @b,4 -b @1tw,4 @er,3 @13,2 -41 @3h,7 @b,3 @3h,9 @5v,3 @3h,8 @66,5 \
@2t,6 @er,3 @8,2 -10 @d,7 @1b,5 z -y3uw5 -o 18 @x,3 @8w,2 z q -y3uw3 @k,3 11 @f,1 -d @2,1 b 16 z @2m,2 -1s @2r,6 z @b,3 9 @6,2 @1tb,4 z 12 v s @ek,4 \
@1fm,2 -6k @1op,5 @1lc,2 @b,3 @3cw,5 @1ne,3 14 @1g9,3 @1o1,5 @n,3 @3gv,4 @n,7 @ek,3 @1pc,7 @d,3 @1b,5 @1op,6 15 @10,3 @1j0,5 @c,3 @b,3 @1j0,8 13 w @1pc,4 \
@3d9,2 @1p1,2 @1op,4 @b,2 @1op,3 @b,5 w @1p1,3 -n @1p1,3 @1ig,2 @1lz,3 @b,2 -18 @1iq,4 s @eh,4 @1i,2 -3y @1y,7 @b,3 @1y,2 @b,6 14 @3gh,3 @1rx,8 @3i3,4 \
@1lw,7 @eh,3 @8,2 -10 @1ml,7 @3i3,5 @o,6 15 @10,3 @3w,8 @3i3,5 @3w,7 z u 14 @2w,1 @3w,2 @3l,4 @1lg,3 @b,2 @3w,4 @3k,3 y z @1ls,2 -n @1p8,4 -9 @b,2 v s \
@e5,4 @1a,2 -2w @22,7 @69,5 @1nm,5 @e5,3 @7,2 -1k @22,7 @69,b @e5,3 @1p9,6 -wba5n @1b,4 -wba5p -c @2,1 c 18 @c,3 @1oy,3 @1os,2 y @3,1 n @e,2 16 w @2h,2 \
-1z @1oj,4 @1ou,3 @b,3 c @6n,3 @1ou,3 10 s @dk,4 @1l,2 -47 @14,2 @1q7,5 10 @1f,2 -d @b,3 @1k,4 17 11 @7,2 @1qu,2 @c,6 11 @1s,1 -d @1u,2 @de,3 @5,1 -1 @7,2 \
@25,2 18 @3,1 -b @2,1 z 16 @1s,3 -1n @1x,6 z z u -wbay7 @28,4 @5,1 @28,3"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block040
