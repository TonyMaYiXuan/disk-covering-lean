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

/-! Deterministic central-range partition subtree with 2874 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block048
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (1 / 8), (117857142857 / 200000000000)], ![(3131 / 3200), (3 / 16), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8778, "1g 2 7v0p0sm3 cre66i9s 0 4nb 4xs 1 5 w 2 1x7stch5 36ujjmkg 0 93z 9vk 1 9 1s 2 y821pkh 1lf9rta8 0 pz sg 1 h 3k 0 zvz 13i8 1 x 74 2 r83w6l5 \
19xtf1ts 1 z 74 0 1099 13i8 2 3tnwwrm3 6dp3394w 1 j 3k 1 11 74 1 13 74 0 iel jr4 0 10mj 13i8 0 7ed 7wg 2 7rxy539b @1r,1 2 7qekp8kx @3,2 1kanwzl5 2jvmu3nk \
1 b 1s 1 l 3k 1 15 74 1 17 74 1 n 3k 1 19 74 1 1b 74 0 em3 fsw 2 7l0rnr7l @2o,2 21fp 270g 0 21sz @3,2 2269 270g 2 7mk53lvz @c,2 1w9 1z4 0 irv jr4 0 11d3 \
@1o,2 11qd @3,2 j55 @9,2 123n @6,2 12gx @3,2 22jj @r,2 40l3e3nt @2l,1 2 3z1py8zf @3,2 zkib2wt @3f,1 2 1zwpc35t @3r,1 2 1mg6qdqh @26,1 2 85sb3rcr @2c,2 \
82pk81zz @19,2 1 2 3 4 5 6 7 8 9 a b -nc94j 13i -nc9it p @5,2 -d @5,2 @b,3 -8 @b,6 o 9 c @7,2 -15 @n,7 @b,3 -9 @b,7 8 d @10,3 -w @8,1 q @5,2 -e @1b,4 \
-p4v8z @1b,2 q @5,2 @b,2 q d c @7,2 -17 @10,3 @5,1 @1b,5 @n,2 -p4vn9 @n,4 @5,2 7 8 e 9 -nc9x3 -2r @2,1 t 9 -ncabd -4 @2,1 t @b,3 -u @b,7 8 e d @a,1 -j \
@c,2 d @n,5 @b,2 @n,3 @b,4 u 6 7 f 9 g @2j,2 -3v @31,7 @b,3 @3c,4 @2c,4 9 h @3z,6 @c,4 h @6,2 @n,2 @2o,6 f d g @8,2 -x @o,5 @d,1 p @b,3 @3c,8 d @10,3 -17 \
@c,7 @1b,4 @3z,8 f @3o,3 -2q @3z,h u f @3o,3 -l -p4w1j @3o,6 e d @9,1 -v @2,1 u @b,3 -p4wft u 5 6 i 8 j @6d,3 -3d @1r,7 @b,3 @22,2 r @5,2 -f @b,2 j @6o,4 \
@n,7 @b,3 @2p,7 r 8 k @10,3 -x @1b,a @40,8 k @10,3 -18 @1b,c @1y,5 r i 8 e j @7z,2 @32,2 j @32,1 -5 @2,1 v e j @9,1 -w @b,4 @3d,3 8 e k @a,1 -k @c,2 k \
@a,1 @c,2 v @b,3 -x @b,7 6 i f j @6d,3 -41 @21,7 @b,3 @21,8 j @6d,3 @2o,8 @6o,5 @n,6 f k @7z,4 @4c,7 @b,3 -a @6,1 s @5,2 -g @5,2 k @10,3 -19 @10,7 @1b,b \
i f @3o,3 -2s @3o,3 @3c,5 @3z,3 h @c,2 @2,1 c @e,2 -g h @43,2 @2,1 d f e k g @e,1 -y @2,1 d @5,2 i @l,2 @40,2 -g g @10,2 @2,1 c e k @10,2 -19 @f,2 @5,2 \
@k,2 d k @13,2 -g @i,2 @5,2 @1d,2 c 4 5 l @gq,4 m -ncapn -7k -ljozh p @5,2 -c @5,1 o @b,3 -7 -ncb3x @b,3 -d @5,2 9 c @7,2 -16 @7,1 o @n,3 @c,2 @b,3 -8 \
@n,4 @b,3 8 d @10,3 -w @10,7 @1b,b d @10,3 -17 @7,1 q @c,5 @1b,5 @b,6 7 8 n 9 -ljpdr -2v @2,1 u 9 -ljps1 -5 @2,1 u @b,3 -u -ncbi7 @b,6 8 n d @a,1 -j @c,2 \
d @c,2 -ncbwh v @b,3 -v @b,3 @9,1 @b,3 l @gq,4 @1l,2 -3y @31,7 @b,3 @3c,5 @21,2 q 9 h @2o,4 @n,6 @b,3 @n,8 f d @10,3 -x @d,7 @1b,5 @3c,6 d @1b,5 @c,3 -e \
@5,2 @1b,5 @n,5 q 7 f n 9 @2z,1 -2w @3o,5 @3c,3 @b,2 @3c,2 v 9 @9,1 -6 @b,2 f @3o,3 -k @c,2 @3o,2 @c,3 @3z,5 @b,3 @y,3 5 l @gq,4 @1m,2 -3e @22,7 @b,3 \
@22,8 j @6d,3 -18 @n,7 @6o,a q 8 k @10,3 @40,2 @d,6 @1b,5 r m -p4wu3 @z,3 k @10,3 -19 @n,3 @c,3 r c @6,2 @n,5 -f -p4x8d r i 8 n j @30,1 -2x @32,2 j @32,4 \
@b,3 -w @2,1 w @b,2 @3o,2 w 8 n k @40,4 k @n,3 w @b,3 -x @n,2 @b,2 @n,2 x l @gq,4 @21,2 -45 @1q,3 @3c,4 @6o,7 @21,1 @3z,4 @6d,3 @2o,2 @n,5 r h @i,2 -9 \
@3b,6 @gq,4 @8,2 -y @31,5 @5,2 @b,3 -8 @37,2 @o,3 @5,2 k @10,3 -1a @c,7 @1b,4 @6,1 s @3z,6 f @3z,g @b,3 -4 @7z,4 @3o,2 -l @3o,4 @3z,7 -p4xmn @b,6 3 4 o 6 \
7 p 9 @jc,3 -ab @rg,7 @b,3 @qt,8 9 @j1,3 -16 @c,7 @b,3 @k4,2 @b,3 @y,2 q p d @8,3 -y @o,7 @1b,a r d @10,3 @m3,2 @5,3 @1b,8 @b,6 7 p @wq,4 @kg,2 @sr,7 \
@9,1 -u r @sg,2 @jn,2 @e,2 -g r @f,2 @2,1 d p @sm,3 -y q @la,4 d @k4,2 q @la,3 c e d @x,2 -17 @f,2 @5,2 @kr,2 d d r @kp,3 @5,3 @kr,2 d 6 7 s 9 t @29,2 \
-4b @3p,7 @b,3 @40,5 @3c,3 9 u @te,9 r @b,3 @n,8 s d @10,3 -z @d,7 @1b,5 @os,6 d @1b,g @n,6 7 s e 9 @48,2 @4o,2 d @5,2 @oo,2 d 9 @4b,2 -g @4d,2 t @3d,3 c \
e 9 @4d,2 @40,2 d @5,2 @40,2 c 9 @4g,2 @40,3 @5,2 @40,3 s e @16,3 -z @j,2 @5,2 @px,3 @16,3 @o,3 @1b,4 d e @16,3 -18 @1b,7 @16,3 -f @1b,7 o 6 i p j @39,3 \
-3v @33,7 @b,3 @81,7 r j @8o,5 @41,6 @8o,8 @y,2 s p k @j,3 @5c,2 @d,6 q b -qxhdf @ur,4 @5,1 @ur,4 r @7,2 @ur,4 @5,1 @n,3 @6,3 -a -qxhrp @b,4 @5,1 s i p e \
j @94,2 -2t @3e,2 @5,2 @8p,3 j @97,2 @41,3 @5,2 @41,4 j @97,2 @u1,2 @9h,3 @n,4 @9c,7 i @5z,2 p e k @16,2 @v9,2 c @5,2 @up,4 @1b,7 @o,2 d e k @16,2 -1a \
@an,4 @n,4 @1b,9 d 6 i s j @91,3 -4h @50,7 t @40,4 @3o,6 j u b v @ys,2 @2,1 f @a,1 c @8,3 -f @i,1 f w -p4vn8 d -p4vud e u b x @a,1 -p @c,7 @b,3 -t @b,3 \
-qxhro @b,3 s k @1l,3 -1e @4t,2 @4y,5 @b,3 -b @b,7 k u b y @8,1 -1a @11,5 -qxhyt e @b,3 @1c,6 @b,2 u b z @1z,4 @x,1 e @8,3 -g @k,6 f i s e j @ad,2 -38 \
@bt,4 @ai,3 j @ad,2 @9v,2 c @5,2 @56,4 j @ad,2 @10i,3 @5,2 @56,3 j @bt,7 @n,3 s e k @16,2 -10 @1b,5 -qxi5z c k @1b,4 @bt,3 @6h,5 @16,2 -1b 10 -qxi5y d \
-p4w8n e u @o,1 4 @2,1 d k @1e,7 j -qxik9 d 4 o l @lw,4 @p6,2 -7o @wb,7 @6,3 @wm,8 9 @pt,3 @10l,7 q @b,3 @py,2 @b,6 p d @8,3 @py,2 @d,6 @6,3 @o,8 d @10,3 \
@v8,5 @1b,5 @tx,3 @u8,6 7 p @xx,7 @py,5 @b,2 @11w,4 @b,4 p @xm,3 @py,2 @xm,6 @xx,b l @l8,4 @1w,2 -40 @21,7 @b,3 @2o,5 @21,3 9 u @2o,4 @tx,6 u @2j,2 -a \
@tx,7 s d t @8,2 -z @ux,7 @b,3 @ta,2 @tl,6 d @10,3 @v8,4 @c,4 @b,3 @n,8 7 s @3o,3 @tx,3 @3z,7 u @40,3 d @5,2 h @5,2 @h,2 -h @2,1 u s n d t @46,3 @5,3 i \
@5,2 @40,2 -i @4b,4 @u,2 @4c,2 @5,3 i @uf,1 @h,3 -h u @i,2 @2,1 d o l @kh,4 @27,2 -3w @6b,7 @6,3 @2n,8 j @7,3 -19 @c,7 @6,3 @n,8 p k @10,3 -z @xk,7 @b,3 \
@yi,5 @b,2 s k @7,3 @yi,8 @1b,5 @y,5 s i p @y7,3 -2y @yi,6 w @yi,4 r @c,2 @3j,2 @e,2 @4i,2 v p n k @a,1 -l @ya,5 -p4y0x x @b,3 -y @b,3 @9,1 -4 @2,1 w l \
@j8,4 @1o,2 -47 @24,7 @7c,8 @24,3 j @7c,4 @n,7 @8n,4 @2r,7 s k @8n,4 @o,6 s @b,3 @o,8 k @10,3 @42,2 @c,6 @1b,5 @s,3 -g @5,2 i s n j @7p,2 -2z @3p,2 t \
@3,1 @7d,2 e @3u,2 -i @37,2 n j u @a,1 @124,2 e @5,2 @7u,3 j @7s,2 @4c,2 d @k,1 j s n k @x,2 -n @l,2 @k,2 @46,4 x n k @u,2 @4i,2 d @2,1 j @e,5 2 3 11 5 6 \
12 8 13 @1qb,3 -9g @sk,4 @nl,3 @1rx,a r 13 @1qb,3 -1a @1mz,7 @1qm,7 @oj,3 r 8 14 a @8,2 @1ny,2 @sw,6 @b,3 @o,2 @b,4 @nb,2 14 c @7,2 -1b @c,7 @b,3 -9 \
@ny,4 @b,3 12 8 e 13 @kr,1 -2u a @3,1 v @m5,2 13 @kl,3 w e 13 c @sa,4 @5,2 @1o9,2 @h,4 c @1nj,3 d 8 e 14 @x,2 @l,3 @5,2 @1s6,2 c 14 @12,5 14 @x,2 @yo,3 \
@12,3 @mv,2 14 @10,2 @o6,3 @5,2 @1o1,2 d 6 12 f 13 @1r5,3 -4l @3i,7 g @3i,4 @w2,6 13 h @7,2 @4t,2 @t1,6 @b,3 @wp,2 @3i,6 f 14 @10,3 -y @d,6 t @b,3 @o,7 t \
14 @10,3 -1c @7,2 @10,5 @1b,5 @b,3 -h @5,2 12 f e 13 @135,2 -2u @1ry,6 d 13 @1rw,2 @1re,3 @5,2 @3d,3 e 13 @xt,2 -1b @i,2 @1s1,5 13 @1s1,9 d f e 14 @16,2 \
@4o,2 d g @4m,1 @4o,4 @16,2 @4o,3 @1b,6 14 h @g,1 -1c @rb,2 @5,2 @n,4 @16,2 @n,3 h @re,1 k @2,1 c 5 6 15 8 16 @8j,3 -3x @33,7 @8u,4 @4p,7 16 @8j,3 @41,8 \
@8u,5 @y,6 8 17 @10,3 @5c,2 @1b,b @b,6 17 @10,3 -1d @c,6 u @b,3 @5c,2 u @5,2 -i @5,2 15 8 e 16 @91,2 -2w @39,2 a @3,1 k @5,2 16 @3d,2 @38,1 w e 16 c @a,1 \
-10 @c,2 @5,2 @h,4 @91,2 @vb,3 @3u,2 8 e 17 @d,1 -m @2,1 w 17 @a,1 -3 @2,1 x @b,3 -11 @b,7 6 15 f 16 @84,3 -4f @2s,7 @8f,5 @2r,6 16 @84,3 @33,8 @b,3 \
@116,2 @33,3 @y,3 f 17 @10,3 -z @d,7 @1b,5 @b,5 u 17 @10,3 @12h,2 @43,6 h b -sq3hv @n,4 @5,1 @b,2 v 15 f e 16 @8a,2 @4e,3 @8f,4 d 16 g @36,1 -g @z3,2 \
@3x,2 e 16 @87,2 @4h,3 @5,2 @4h,4 @87,2 @4z,2 c @k,2 f @4h,g x @b,5 11 5 l @j2,4 @lc,2 -7l @uf,7 @b,3 @qh,8 13 @1sn,3 -1b @nq,7 @1sy,4 @n,7 @j2,3 @8,2 -x \
@d,7 @1b,5 @ne,3 @n3,2 @j2,3 @1b,4 @c,6 @1b,5 @b,5 t 12 8 n 13 @np,1 -30 @qr,2 13 @rs,3 x n 13 @r2,4 @b,4 w 8 n 14 @a,1 -k @2,1 x 14 @rp,5 @b,2 -10 @b,3 \
@9,1 @b,2 y l @i8,4 @1l,2 -4c @ug,7 @1sy,5 @b,6 13 @1sy,8 @3b,3 @1sy,a @i8,4 @8,2 -y @31,7 @b,3 @o,2 @r2,5 s 14 @10,3 -1c @re,7 @b,3 @rp,8 12 f @3o,3 \
@3z,2 x @3o,3 @rj,3 @3z,6 @qh,4 f @3o,3 -m @3o,7 @3z,8 @n,3 5 l @gw,4 @1m,2 -3m @2p,7 @b,3 @2p,7 t 16 @6d,3 -1d @c,7 @b,3 @n,5 -h @5,1 u @gw,3 @vp,4 \
@uw,3 @d,2 t a m -qxiyj @5b,2 t @5,2 @o,3 17 c @7,2 -1e @c,7 @b,3 @1b,2 u @b,3 -qxjct @gw,3 n 16 @30,1 -32 @32,2 16 @3d,5 @b,2 -11 @2,1 y @b,5 8 n 17 \
@zo,3 y 17 @c,3 z @b,3 -12 @b,7 l @gh,4 @2j,2 -4k @3c,7 g @21,8 @3z,3 @6d,3 @3z,4 @c,1 @6o,5 @n,3 @b,4 @2o,2 @gh,3 @8,2 -10 @31,7 @1b,4 @6,2 @b,5 17 \
@10,3 -1f @c,7 @b,3 -a @6,1 v @5,2 -i @5,2 15 f @3o,3 -33 @3o,7 @b,3 @7c,3 @b,2 @7c,2 y f @3o,3 -m -qxjr3 @3o,3 @c,3 @3z,4 @b,1 z @3z,5 3 11 o 6 12 p 13 \
@1qn,3 -ba @om,7 @1qy,4 @ol,7 13 @u4,3 -1a @n,7 @1qy,5 @lh,6 p 14 @10,3 @kj,2 @d,6 @1b,8 @b,3 14 @10,3 -1b @c,7 @1b,b 12 p e 13 @1qt,2 @u9,3 q @j7,1 \
@1kh,2 d 13 @1qy,b 13 r @g,1 -1b @i,2 @5,2 @n,4 @1qy,7 @1ke,3 p e 14 @16,2 @la,2 @1b,3 @lu,3 14 @1b,3 @j,2 q @3,1 @o,3 e 14 @16,2 @u9,2 c @5,2 @n,4 r \
@lx,4 @5,2 @u9,2 @zk,3 s 13 @2x,3 -4p @50,6 t @1qd,5 @3d,6 13 u b 18 @41,2 @2,1 g @a,1 d @8,3 @1pq,3 @1py,2 @ov,3 @t,5 @14,3 s 14 @8,3 -10 @qo,7 @1h,a u \
14 @10,3 @vp,5 @c,3 @1b,5 @qb,6 12 s e 13 t @3c,1 -2v @3e,2 @5,2 @xs,3 13 @1py,3 @3e,2 t @46,3 c e 13 @1pq,2 @5h,3 @5,2 @5h,4 u @46,3 d @5,2 i @2,1 e s e \
14 @16,2 @pw,2 @1b,5 d 14 @16,2 @5h,3 @1b,4 e e 14 @16,2 -1d @1b,4 @n,4 @16,2 @ry,5 o 6 15 p 16 @94,3 -3q @3b,7 @b,3 @um,7 u 16 @94,3 @v9,8 @b,3 @n,4 \
@ty,1 @b,3 p 17 @10,3 @59,2 @ub,6 q @6,2 @o,5 -i -sq3w5 v 17 r @7,2 @v9,4 @n,4 @b,3 -b @i,2 @5,2 -j @5,1 w 15 p e 16 @9a,2 -2x @54,2 @uo,2 16 @u7,5 16 \
@91,2 @4c,3 @3o,2 @e,2 -2 @e,2 p @um,3 -o @um,4 @c,3 @b,3 -12 @b,7 6 15 s 16 @3d,3 -4j @27,7 t @6,2 -c @6,2 @b,4 u 16 @i,3 @45,2 @3u,6 @6,3 @2u,2 @3h,6 s \
17 @10,3 -11 @37,4 @d,3 @1b,4 @b,7 17 @v,3 -1f @3p,2 @3u,5 @b,3 @n,5 @45,4 s e 16 @7y,2 @45,2 @3r,8 e 16 @7p,2 @45,a s @45,4 -sq4af @45,8 @9,1 -12 @b,5 \
-sq4op y 11 o l @j2,4 @mh,2 -7p @u5,7 @1qu,5 @b,6 13 @uy,3 @xr,5 @c,3 @1pj,8 @nf,3 @j2,3 @r3,4 @of,6 @b,3 @ug,4 @o3,4 14 @10,3 @v3,4 @c,4 r @n4,3 @p2,6 u \
12 p @us,3 -31 @v3,3 @m6,3 @z2,4 -z @b,4 @ug,3 p @us,3 @1mc,2 @us,5 @v3,b @z2,3 @hq,3 @21,2 -4f @3c,7 @1qr,5 @b,5 @hq,3 @xr,a @2j,3 @3b,8 @hk,3 @r3,4 \
@d,6 @6,3 @qg,2 @qr,6 14 @7,3 -1d @c,7 @1b,4 @b,7 12 s @3z,5 @yr,6 @3z,a y s @3o,3 -o @rq,2 @3z,8 -11 @re,2 @b,5 o l @gb,4 @1m,2 -3s @2p,7 @b,3 @ts,8 16 \
@6d,3 -1e @c,7 @6o,4 @b,7 @gb,3 @40,3 @d,6 v @b,3 @o,7 @gb,3 @7,2 -1g @us,7 @1b,5 @b,5 @gb,3 @us,3 -34 @v3,4 @3d,4 @z2,3 @3d,1 @v3,3 -3 @b,2 p n 17 @a,1 \
-n @v3,5 -qxk5d @z2,3 @9,1 @v3,2 y 17 @9,1 -3 @b,2 l @g5,4 @1l,2 -4o @2d,7 @b,3 -b @2c,7 16 @i,3 @3z,7 v @6,3 @n,8 @g5,3 @8,2 -11 @d,7 @7z,5 @3c,6 17 \
@10,3 -1h @7,2 @n,5 @1b,5 @b,5 @g5,3 n 16 @2z,1 -35 @y4,2 @3z,3 @31,1 @3z,3 @9,1 @7c,3 @b,4 z s @3o,3 -o @yr,3 @a,1 @3z,6 -13 @b,2 @3y,2 1 2 19 4 5 1a \
@3h9,4 -ljq6d -h3 @2,1 d a 1b -ljq6b i -ljqkl o @5,2 -c @5,1 p 9 c @7,2 -17 @7,2 @c,5 @b,3 -7 @b,7 8 @10,4 -w @d,4 -d @5,2 @b,3 -6 @o,7 d @10,3 -18 @1b,c \
q 1b -nccar @y,2 q 7 8 1c -ljqyv -31 -ljrd5 p 1c 9 @6,1 1 @2,1 w @8,1 -7 8 1c d @7,1 c @9,4 @8,3 @h,3 d @9,2 @2,1 x 1a @3gr,4 @1e,2 -40 @1p,6 o @b,3 \
@2c,8 9 h @3n,7 @21,3 @b,3 -8 @2c,3 @b,4 f d @10,3 -x @o,3 @2p,1 @10,3 g @6,2 @30,8 d h @7,2 @3n,4 @n,4 @b,3 -7 -nccp1 @n,4 @5,2 7 f @3i,3 -31 @31,2 9 \
@31,3 w @b,3 -v @b,7 f @3o,3 -j @3o,6 w @b,3 @n,3 @3z,5 5 1a @3gr,4 @2p,2 -3g @2e,7 a @2p,8 @22,2 j c @7,2 -19 @c,7 @b,3 @2p,8 8 k @10,3 -x @d,7 @b,3 -6 \
@b,4 -e @5,1 r k @10,3 -1a @n,6 r @b,3 -8 @6,2 @n,5 i 8 1c j @30,1 -33 @2,1 x j @32,4 @b,3 -w @3d,2 @b,5 8 1c k -ncd3b -j @2,1 x k @n,5 @b,2 -x @b,5 \
-ncdhl y 1a @3gr,4 @1l,2 -47 @2o,7 @6o,4 @b,7 j @6d,3 -19 @c,7 @6o,a @3gr,4 @8,2 -y @31,7 @b,3 @3c,2 s @3z,6 @10,3 -1b @n,7 @1b,5 @3z,7 f @3z,4 @31,2 \
@3z,7 @3c,4 @b,2 -6 @3c,1 x f @3o,3 -l @2,1 y k @a,1 @3o,3 @b,3 -y @3z,3 @9,1 @n,2 y 4 5 1d @fh,4 -jr5n1 -7w @2,1 d a -ljrrh j @2,1 d 9 c @9,1 -j @6,2 c \
@b,4 8 @i,3 -7 @7,2 @5,2 k @5,2 @i,3 @n,8 7 8 1e -jr6fj -2g -jr6tt o @5,2 3 @5,2 8 1e -ljsjz f @b,3 @5,1 3 -ljsy9 o 1d @dz,4 @u,1 -34 @w,2 @5,2 @1z,4 h \
@1c,3 e @5,2 j 1f -ljrrf d -ljs5p p f @l,3 -x @f,2 @q,3 @f,4 q d h @7,2 -19 @7,2 @5,2 -c @r,2 @b,3 -6 @b,4 -d @5,2 7 f @21,2 -36 @26,6 p @b,3 e @6,2 @5,2 \
2 @5,1 q 5 1d @ch,4 @1n,1 -2k @1s,2 @3u,5 j @3p,2 -k @3u,4 @b,2 e 8 k @4h,7 l @5,2 k @n,3 @2l,4 r @8,2 -6 @8,5 i @4c,3 -39 @1q,2 @5,2 1 @5,2 @4n,4 @b,4 \
@26,3 1d @an,4 @z,1 -3b @z,5 g @6,2 -7 @6,2 @3g,5 j @3s,3 -1a @43,6 q @b,3 @n,7 @ak,4 @8,2 -y @d,4 -e @1b,5 @4r,2 r 1f -ncdvv @o,3 k @10,3 -1c @c,7 h \
@6,2 @1b,2 s @5,2 @y,2 s i @53,3 -3a @38,6 r @5e,5 r @b,5 19 4 o 1a @34r,4 @hx,2 -9t @kz,4 @jz,3 @d6,3 @la,4 @ka,4 9 @c7,3 @lx,4 @c,4 @b,3 @el,8 p d @8,3 \
@dy,2 @d,6 @1b,4 @db,7 d @7,3 @f9,7 r @b,3 @n,2 @b,6 7 @pf,4 -32 @lx,a -u @2,1 v @b,2 -6 @b,2 p @lm,3 -k @dn,1 @lm,6 1c d @9,1 -w @dy,2 @b,3 @el,2 1a \
@34r,4 @1l,2 -43 @2o,7 @b,3 @21,8 9 u @7,2 -18 @n,7 @b,3 @n,8 s d @10,3 -z @1b,c @3h,3 @o,3 d @10,3 @lw,2 @c,6 @b,3 -9 @b,7 7 s @3o,3 @hx,2 @3z,3 @3o,3 \
1c 9 @9,1 -u @b,5 @3c,1 w s @3o,3 -m @3o,3 @hm,3 @3z,6 w @b,5 o 1a @346,4 @1m,2 -3l @6d,7 @6o,b j @6o,g @n,6 p k @7z,5 @1b,b @lx,7 @i,3 @lx,2 @c,6 @1b,5 \
@b,3 -f @5,2 i p @lm,3 -34 @lm,3 @3d,5 @lx,6 @b,4 p @lx,g @b,3 @lx,3 1a @343,4 @1l,2 -4b @5q,7 @b,3 @61,2 @2c,5 s j @6d,3 @2o,8 @6o,5 @n,6 s k @10,3 -10 \
@d,7 t 1b -p4yf7 @o,4 @5,1 @3c,2 t k u @7,2 -1c @c,4 @n,3 @b,3 @n,2 @s,3 -f -p4yth t i s @3o,3 -36 @3o,4 -5 @3z,c y s @3o,3 @7z,3 @3o,2 @n,2 @pw,9 @b,3 4 \
@nx,3 p 9 @il,3 -81 @mo,2 @5,2 -b @5,2 @b,3 @i2,2 @b,3 @j1,3 9 @ik,3 @ng,7 q @b,3 @i2,2 @nr,6 p d @8,3 @jd,2 @o,6 @6,3 @o,7 q d @1b,8 @jd,3 @1b,8 @b,3 7 \
@ob,3 -38 @ma,7 @b,3 d @ml,8 @fb,4 @x,2 -38 @2d,7 @b,3 @20,8 9 u @7,2 -18 @3n,6 r @b,3 -8 @n,6 @fb,4 @8,2 -10 @n1,7 @b,3 @o,2 @b,6 d @10,3 @nz,2 @c,6 u \
@mj,2 @n,4 @mz,3 s 7 s 1e 9 @px,2 @2,1 x @2y,1 -7 @8,3 2 @2,1 y @8,1 -8 s 1e d @3i,2 @9,4 @8,3 @h,4 -7 o 1d @ez,4 @1l,2 -2p @1q,7 @5o,5 @b,6 j @7,3 -1b \
@c,7 @28,3 @n,4 @p1,4 p k q @8,2 -z @pp,7 @b,3 -7 -ncea5 @pp,4 @5,2 k @i,3 -1c @7,1 @n,4 @5,2 @1b,4 @n,7 i @6o,3 -3b @q1,4 @6z,6 @qc,2 s 1e -nceof @qc,3 \
1d @eb,4 @x,2 -3e @20,7 @b,3 @51,2 @1d,3 @1o,3 j @5d,3 @3b,4 @c,3 s @5o,4 @20,7 s k @10,3 -10 @d,7 @1b,4 @b,6 t k @10,3 -1d @c,7 @1b,a t i s @30,2 -3c \
@3b,3 @30,1 @3b,2 r @36,3 d -ncf2p @3b,4 @5,1 t 2 19 11 5 1a @2y3,4 @ga,2 -8u @ke,7 @1bl,4 @b,7 13 @19z,3 @16b,8 @1bl,5 @ke,6 8 14 @10,3 @lp,2 @d,6 @1b,5 \
@b,6 14 @10,3 -1d @c,6 t @1bl,5 @id,6 12 8 1c 13 @hq,3 y 13 @l2,5 @b,2 -z @b,4 @hq,3 8 1c 14 @a,1 @to,2 y 14 @n,3 z @b,3 -10 @2,1 z @b,5 1a @2y3,4 @1q,2 \
-4f @2d,7 @1aa,8 @b,3 13 @1aa,a s @b,3 @2o,7 @2y3,4 @3z,6 @d,4 g @6,2 @o,2 @l2,4 @5,2 14 h @7,2 -1e @c,6 @1b,3 @n,2 @lk,2 @5,2 -g @5,1 u 12 f @3o,3 -37 \
@3o,7 @3z,b f @3o,3 @po,2 @3o,3 @n,4 @3z,7 @b,2 z 5 1a @2y3,4 @1m,2 -3o @2p,7 @b,3 @6o,2 @22,5 t 16 c @2p,7 @c,3 @b,3 @2p,5 @oe,3 8 17 @10,3 -z @2x,2 \
@o,5 @b,3 @o,2 @b,6 17 @10,3 -1f @c,4 -h @5,2 @1b,5 @b,5 v 15 8 1c 16 @30,1 -39 @32,2 @70,2 @8,3 -2 @2,1 10 @8,2 8 1c -p4z7r f -p4zm1 t @5,2 -2 @5,1 u 1a \
@2xl,4 @3h,3 @1v,7 @66,4 @5j,7 16 @5v,3 @26,5 @n,3 @66,5 @2h,6 f 17 @10,3 @3h,5 @d,3 @1b,5 @2u,6 17 @10,3 -1g @c,7 @b,3 -9 @6,2 @3h,6 f @39,3 -3a @2y,1 \
@3h,2 -6 @8,2 @34,2 @2,1 10 @36,1 -6 f @3c,2 e @3c,2 @5,2 -3 @5,1 v 11 5 1d @ez,4 -ljrrh -7e @1dg,3 -ncdvx l @2,1 e 13 @1d8,2 -l @gd,2 @1c9,2 s c @c,1 -7 \
@e,2 @ee,3 @5,1 -6 @7,2 @q,5 14 @i,2 -m @6,2 @5,2 m @2,1 d 12 @1dp,3 -2j @kg,4 0 @5,2 8 @h0,2 g @kg,4 @b,2 s 1d @d2,4 @u,1 -3i @11,2 @5,2 @22,4 h @4,1 -l \
@6,2 @5,2 k @5,2 @ce,3 @1z,4 @n,5 14 @n,7 @b,3 12 f @1j,2 -2k @1o,7 @b,3 f @iz,2 @b,3 @5,2 5 1d @b2,4 @v,1 -2q @2w,2 @5,2 n @5,2 16 @3c,5 @3b,2 8 17 @4,1 \
9 @2,1 11 @5,2 -9 @5,2 15 @39,3 -28 @ke,4 @1a,3 @b,3 h @1l,4 -1 @5,1 u 1d @95,4 @u,1 -3q @19,4 16 @2p,2 -8 @8,4 f @1h,3 -p500d @1h,4 @5,2 15 @2r,3 @1h,2 \
u @16,5 @b,3 g @b,6 v 19 11 o 1a @2l6,4 @gv,2 -av @12k,7 q @11x,8 @i6,3 r @12k,7 @h7,3 @b,3 @9e,2 @e6,6 p 14 @10,3 -10 @d,7 @1b,4 @b,7 14 @10,3 -1e @c,7 \
@1b,5 @cb,5 u 12 p @hv,3 -38 @hv,6 z @i6,a z p @hv,3 -m @bc,2 @hv,5 @b,2 @9,1 -11 @b,2 @b4,1 -5 1a @2l3,4 @1i,2 -3k @1y,7 @16g,4 @el,6 t 13 @25,3 -1d \
@n,7 @16g,4 @b,7 s 14 @8,3 -11 @2y,7 @1b,5 @e9,6 14 @7,3 @fw,7 u @6,3 -a @el,7 12 s @3l,3 -39 @2y,2 @3w,7 @9,1 -10 @b,7 s @3l,3 -n @f0,4 @8,3 -1 @3t,4 o \
1a @2kx,4 @1g,2 -2w @1w,7 @6f,5 @b,6 16 @64,3 @kl,7 v @b,3 @2j,8 p 17 @10,3 @3u,2 @d,6 @b,3 @o,2 w @5,2 -i @5,2 17 @10,3 -1h @n,4 @c,3 r -p4yf9 -a @2,1 e \
15 p @hn,2 -2f @hs,4 @l9,3 @b,3 d @hy,2 @b,4 v 1a @2k3,4 @12,2 -3s @1u,7 @b,3 @2i,8 16 @30,3 @k9,2 @c,6 @5o,a w s 17 @10,3 -13 @2u,7 t -qxkjp -a @2,1 e \
17 u @4,1 -l @6,2 @5,2 l @2,1 f 15 s @2d,2 -2g @2i,6 u @b,3 @2t,2 w @kw,4 w 11 o 1d @dq,4 @ep,1 -7k @f2,2 @5,2 @iu,4 r @4,1 -k @6,2 @5,2 @b,3 @d2,3 @l0,4 \
@n,4 f 14 @i,2 @hh,3 @5,2 @kt,2 e 12 p @iu,3 @h9,7 @b,3 @iu,8 1d @bt,4 @u,1 -3m @w,2 @5,2 @1z,4 u @k6,3 f @5,2 @b,3 @b5,3 @1z,4 @5,2 @1o,3 14 @n,4 e \
@ho,1 m 12 @1r,3 -27 @1l,4 @13j,3 @b,3 e @ho,4 @1w,2 u o 1d @9w,4 @x,1 -2x @1m,2 @j6,3 @j5,2 @is,2 p 17 @4,1 8 @j3,3 @3,1 @b,2 12 15 @30,3 -29 @14,7 @b,3 \
@j3,2 v 1e -p50sv @j3,3 1d @85,3 @t,1 -3v @10,2 @5,2 @1b,3 s @1b,4 12 @1b,6 @2f,3 @1b,2 v @1b,4 v s -p50sx f @2,1 u"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block048
