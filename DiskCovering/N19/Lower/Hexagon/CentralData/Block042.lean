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

/-! Deterministic central-range partition subtree with 3769 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block042
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), 0, (117857142857 / 200000000000)], ![(337 / 320), (1 / 8), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11487, String.intercalate " " [
  "1o 1 1 g 2 7v0p0sm3 cre66i9s 0 50l 4xs 1 1 w 2 1x7stch5 36ujjmkg 0 9uj 9vk 1 1 1s 2 y821pkh 1lf9rta8 0 jif jr4 1 1 3k 0 7rn 7wg 1 1 74 2 r83w6l5 \
19xtf1ts 1 3 74 0 137h 13i8 2 3tnwwrm3 6dp3394w 1 3 3k 1 5 74 1 7 74 0 3z5 3y8 0 13kr 13i8 0 13y1 @l,2 7rxy539b @1r,1 2 7qekp8kx @3,2 1kanwzl5 2jvmu3nk 1 \
3 1s 1 5 3k 1 9 74 1 b @x,3 3k 1 d 74 1 f 74 0 a7t 9vk 0 k8z jr4 0 14bb @16,2 1ml 1kw 0 km9 @9,2 151v @9,2 15f5 @1f,2 40l3e3nt @20,1 2 3z1py8zf @3,2 \
zkib2wt @2u,1 2 1zwpc35t @36,1 2 1mg6qdqh @1l,1 2 85sb3rcr @1r,1 1 3 w 1 5 1s 1 9 3k 1 h 74 1 j @1u,3 3k 1 l 74 1 n @20,3 1s 1 d 3k 1 p 74 1 r @26,3 3k 1 \
t 74 1 v 74 0 1 2 3 4 5 6 7 8 9 a b c -p4v8z 16r -nc9it q @5,2 -f -p4vn9 q @b,3 -5 @6,2 @5,2 -g @5,1 r a d @7,2 -1b @c,4 @n,3 @b,3 -6 @i,2 @n,4 q 9 e \
@10,3 -r @d,6 r @b,3 @o,7 r e @10,3 -1c @1b,a @1y,2 @n,3 -h @5,1 s 8 9 f a -nc9x3 -2v -p4w1j w a -ncabd -6 @2,1 w f a @9,1 -10 @b,5 -p4wft w 9 f e @a,1 \
-g @2,1 x e @a,1 @c,3 @b,3 -11 @b,6 x 7 8 g a h @1l,2 -4b @2d,7 @b,3 @2o,2 @2c,6 a i @3z,4 @n,6 @b,3 @3b,8 g e @10,3 -t @d,6 s @b,3 -7 @6,2 @3c,5 e @10,3 \
-1d @c,7 @b,3 @n,8 8 g @3o,3 @3z,6 @31,2 @b,3 @3c,2 w a @9,1 -5 @3n,2 g @3o,3 -h @3o,7 @3z,5 w @b,2 @n,2 x 6 7 j 9 k @6d,3 -38 @6o,c @22,6 k @6d,3 @2p,2 \
@n,6 @7z,5 s c -qxhdf @n,3 9 l b @8,2 -s @d,7 @b,3 -6 -qxhrp @b,4 @5,2 l d @7,2 -1e @n,5 @c,2 @b,3 @n,8 j 9 f k @30,1 -2x @3d,2 k @32,4 @b,3 -12 @b,4 \
@3o,3 9 f l @7z,4 l @n,3 y @b,3 -14 -qxi5z y @b,2 @n,2 y 7 j g k @6d,3 -4h @7z,9 @21,2 @2z,7 k i @7,2 @3z,4 @5,1 @7b,3 @b,3 -7 @2o,6 t g l @10,3 -t @31,7 \
@1b,4 @o,7 l @10,3 -1f @c,7 @1b,5 t @5,2 -i @5,2 j g @3z,e -13 @2,1 y @3z,4 y g @3o,3 -h @3o,1 @3z,8 @9,1 @3z,5 -5 -qxik9 y 5 6 m @fz,4 n -ncapn -7m \
-ncb3x p @5,2 -e @5,1 q @b,3 -5 @6,2 @5,2 -f @5,1 r a d @7,2 -1c @c,6 q @b,3 -4 @b,7 9 e @10,3 -r @v,2 @5,2 -g @5,2 @1b,5 r n -p4wu3 @1b,3 e @10,3 -1d \
@1n,7 d @i,2 @n,5 @y,3 8 9 o a -ncbi7 -30 @2,1 x a -ncbwh -7 @2,1 y @b,3 -11 @b,7 9 o e @a,1 -g @2,1 y e @a,1 -8 @2,1 z @b,3 -12 @b,4 @n,3 m @fz,4 @1w,2 \
-4d @31,7 @b,3 @21,4 @b,4 a i @3z,4 @c,6 @b,3 @3b,8 g e h @8,2 -t @d,7 @b,3 -5 -p4x8d @3c,4 @5,1 s e i @7,2 -1e @n,5 @h,2 @b,3 @n,8 8 g @3o,3 -31 @31,2 \
@3o,2 @3c,2 @3z,6 @b,3 @3c,3 g @3o,3 -h @3o,6 @3z,5 -p4xmn @3z,6 6 m @fz,4 @1m,2 -39 @5q,5 @1w,2 @b,3 -4 @22,7 k @6d,3 -1f @7,2 @n,5 @6o,4 @b,6 @fz,4 \
@8,2 -s @d,4 -h @5,2 @b,3 @o,5 @b,2 t l @10,3 -1g @7,2 @n,5 @1b,5 @b,3 -i @5,2 j 9 o k @32,1 -33 @32,1 z k @7c,5 @b,2 -13 @b,4 @3o,3 9 o l @a,1 -g @c,2 l \
-p4y0x -7 @2,1 z @b,3 -14 @b,6 10 m @fz,4 @1l,2 -4m @31,7 @b,3 -6 @b,7 k @6d,3 @3z,7 s @b,3 @n,2 @2z,6 g l @7z,4 @d,6 t @1b,5 @b,6 l @10,3 @3z,2 @4b,6 \
@1b,a t j g o k @2z,1 @3z,2 y @3o,3 @31,2 @b,3 @3c,3 k @3n,4 g @3o,3 -h @2,1 10 @3o,5 @b,3 -15 @b,7 4 5 p 7 8 q a @jw,3 -bc @k1,7 @6,3 @rd,8 a @o7,3 \
@uo,2 @c,3 @sc,2 r @b,3 @qp,2 @rn,6 q e @8,3 -u @p0,4 @1b,6 @rd,4 @l0,4 e @i,3 @lc,8 @i,3 @n,5 @s0,4 q @s0,7 @rp,4 @s0,5 x @b,2 @o0,3 q @rp,3 -i @s0,4 \
@ko,4 @b,2 @on,3 @b,5 7 8 t a u @21,2 -4d @3o,7 @b,3 @u1,5 @3z,4 v @3z,4 @sb,6 v @2o,a t e u @8,2 @3z,4 @d,4 @b,3 @nd,5 @ob,3 e @10,3 -1d @on,7 @1b,4 \
@ob,7 8 t @3o,3 -2w @3z,6 @vz,9 -4 @4a,2 t @3z,f @ob,2 @b,4 y p 7 j q k @5w,3 -3d @u1,7 @b,3 @q2,8 k @i,3 -1e @c,7 @6o,4 @2p,7 q l @10,3 -u @o,7 @1b,5 \
@45,3 -j @5,2 l @v,3 @s0,2 @1b,b @b,5 u j q @rp,3 -2y @32,2 @s0,4 y @s0,4 @b,7 q @rp,3 -i @rp,3 @rn,1 @rp,3 @s0,7 @b,3 z 7 j t k @28,3 -4l @31,7 @b,3 -8 \
@6o,6 t k @6d,3 @2o,5 @c,3 @b,3 @n,5 @2o,3 t l @10,3 -v @3o,4 @3c,3 @1b,5 @b,5 u l @10,3 -1g @n,7 @1b,5 @5,3 @4m,3 j t f k @2z,1 @3z,5 -4 @3c,3 @b,2 \
@3c,3 k @3n,4 t @3o,3 -j @3o,4 @n,4 @3z,a 5 p m @fz,4 @r2,2 -7q @qp,7 @6,3 -6 @b,7 a @il,3 @uo,2 @c,6 @b,3 @ko,7 r q e @j,3 @k1,2 @d,6 @b,3 @o0,7 s e \
@1b,4 @pn,7 @1b,a s 8 q @s0,5 @vz,b @s0,6 q @s0,4 @rp,4 -6 @n,3 e @9,1 @s0,5 -6 @k1,1 y m @fz,4 @1l,2 -4g @21,7 @b,3 @21,2 @b,6 a v @2o,4 @2d,6 @b,3 -7 \
@b,7 t e @10,3 -u @d,7 @1b,5 @no,6 e @10,3 -1e @c,7 @1b,5 @o0,6 8 t @3o,3 -32 @31,2 @3z,7 @9,1 -11 @b,4 @3n,3 t @3o,3 -i @3o,3 @3m,1 @3o,2 z @b,3 @sm,3 \
@b,2 @on,3 p m @fz,4 @1m,2 -3e @22,7 @7z,4 @b,7 k @7,3 @s0,8 @6o,5 @2p,6 q l @10,3 @40,2 @d,6 @1b,5 @s0,7 @10,3 @vz,5 @vo,2 u s n -qxiyj @40,2 u @5,2 \
@b,3 j q @rp,3 -34 @rp,6 @s0,b 10 q @rp,3 @40,2 @s0,e @4b,2 @vz,3 t k @6d,3 -4p @3o,7 @6o,5 @2o,6 k @6d,3 @yn,7 @6o,4 @n,8 t l @10,3 -v @31,7 @6,3 @3c,6 \
-qxjct u l v @7,2 -1h @n,7 @b,3 -7 @i,1 @5,3 -j @5,2 j t @3o,3 -35 @3o,4 @7c,4 @3z,4 10 @b,5 t @3z,5 @zn,3 @c,2 11 @b,3 -16 @3z,6 11 3 4 w 6 7 x 9 y \
@1ie,3 -9c @m3,7 @b,3 @m3,8 y @1ie,3 @ir,2 @n,6 @b,3 @nd,8 9 z @10,3 @1g1,2 @d,6 @1b,5 @b,6 z @10,3 -1h @c,7 @1b,a v x 9 f y @j2,1 -30 @2,1 z y @vp,2 \
@j4,2 @b,3 -15 @jf,2 y @k2,4 9 f z @a,1 @1g1,2 z z @jr,4 @b,3 -16 @b,7 7 x g y @1ie,3 -4q @3c,7 @b,3 @21,5 @b,3 y @1ie,3 @mq,5 @2o,3 @1ip,5 @b,6 g z \
@10,3 @s0,2 @nq,6 @1b,7 -sq3hv @3z,4 @10,3 @3z,7 v i @i,2 @o1,4 @5,1 -k @3z,3 g @3z,7 @rd,5 @3z,4 @b,5 z g @3o,3 @o1,2 10 @3z,8 -17 @b,6 10 6 7 10 9 11 \
@6d,3 -3h @6o,9 @1x,1 @2p,2 @22,6 11 d @7,2 -1i @31,6 v @b,3 @n,6 -sq3w5 v 9 12 @10,3 -u @8,1 w @5,2 -l @5,2 @1b,4 @j,2 @o,4 w 12 @10,3 -1k @c,7 @b,3 -8 \
@y,4 @b,3 10 9 f 11 @30,1 -33 @32,2 11 @32,4 @b,3 -18 @b,7 9 f 12 @w0,2 -sq4af 10 12 @c,3 11 f 12 @9,1 -19 @b,4 -4 -sq4op 11 7 10 g 11 h @1l,2 -50 @3o,7 \
@b,3 @2o,8 11 @6d,3 -1j @c,6 @6o,4 @n,8 g 12 @10,3 -v @31,7 @b,3 @3c,5 @4a,2 x 12 @10,3 -1l @n,7 @7z,4 @n,7 10 g @3z,f @3c,2 @b,2 @vo,2 @n,3 @3o,2 -j \
@2,1 11 @3z,3 @3o,2 @b,3 -1a @b,2 @8,1 -4 w 6 m @fw,4 @io,2 -73 @1ho,7 @1im,5 @mb,6 y @1ib,3 @io,2 @n,6 @1im,a @fw,4 @8,2 @vx,2 @jc,6 b @6,2 @kn,2 @jz,6 \
z d @7,2 -1j @n,7 @b,3 -6 @jz,7 x 9 o y @iz,1 -37 @j1,2 y @nb,5 @b,2 @nb,3 @b,5 9 o z @1jx,3 10 z @c,3 11 @b,3 -17 @2,1 11 @b,4 12 m @fw,4 @2o,2 -4v \
@1im,9 @2o,7 @3z,3 @1ib,3 -1i @c,7 i @n,7 @2o,3 g z @10,3 -u @3j,2 @3o,5 @1b,4 @b,7 z @10,3 -1j @3o,7 @b,3 @ny,8 x g @3o,3 -36 @3o,6 11 @b,3 @nb,3 @b,5 g \
@3o,3 -i -qxjr3 11 @nm,2 @8,3 -7 @8,2 -qxk5d -6 6 m @fq,4 @1g,2 -2i @1l,7 @6i,4 @b,4 -k @5,1 w 11 @67,3 -1k @2v,4 @n,3 @6i,5 w @n,5 @fq,3 @3u,4 @10,6 \
@1b,5 @o,6 12 @10,3 -1m @c,7 @1b,6 -qxiyl -k @73,3 11 @2w,1 -2e @2w,1 12 @2w,1 -7 o @5,1 -7 @5,1 v 9 @6,2 l @6,2 @b,4 w m @f2,4 @12,2 -42 @3b,7 @5u,5 \
@1o,6 11 @5j,3 -1l @n,6 w @5u,5 @n,6 @f2,3 @8,2 -v @d,7 h @2j,1 -6 @2,1 c 12 @u,3 -q @c,1 x @9,1 -l i @3,1 q -sq531 c 10 g @2g,2 -2e @2g,2 @2l,5 @b,3 k \
@b,4 -8 @5,1 x 4 w p 7 x q y @1ge,3 -bf @to,7 @b,3 @1c3,8 y @1ej,3 @op,5 @n,3 @b,3 @1dd,4 @mb,4 q z r @i1,3 @jc,4 @10,3 @b,3 @mo,8 z s @nb,4 @n,5 v @b,3 \
@i1,2 @jc,6 x q @pp,3 -31 @pp,7 @b,3 @tc,3 @b,4 10 q @q0,5 @to,5 10 @q0,5 @b,3 @io,3 7 x t y @37,3 -4u @3c,7 @37,3 @s1,8 y @7,3 @3z,2 @3b,6 @6,3 @n,5 -j \
@2t,2 t z @10,3 -w @31,4 @d,3 @1b,4 @3c,7 z @7,3 @nb,2 @m0,6 @b,3 -9 @b,7 x t @3z,5 @xn,3 @31,2 @3z,9 @b,3 t @3z,4 @lp,1 @3o,6 f z @9,1 @mn,3 @b,5 p 7 10 \
q 11 @6d,3 -3m @2e,7 @b,3 @o2,7 w 11 @6d,3 @so,2 @2e,6 @6o,5 @op,6 q 12 @10,3 @40,2 @o,6 @1b,5 x @5,2 -m @5,1 y 12 @10,3 -1m @c,4 @10,3 @b,3 @40,2 @b,6 \
@7c,3 11 @30,1 -33 @pp,4 @tc,4 @b,2 @tc,3 @q0,3 @po,2 q f @9,1 -k @6,1 x @5,2 -9 @5,2 7 10 t 11 @61,3 -42 @2p,7 @b,3 @5p,8 11 @45,3 @3n,8 @6c,5 @2c,6 t \
12 @7n,5 @3c,6 @1b,5 @3n,7 @10,3 @3n,2 y @c,5 @b,3 -a @6,2 -uipmd -m 10 t @39,3 -26 @39,2 @sm,2 @30,2 -8 @30,2 t @6,2 g @3b,6 y w p m @ez,4 @g6,2 -77 \
@og,7 @b,3 @n5,8 y @1fe,3 -1i @o4,7 @1fp,4 @n,7 q z @10,3 @hy,2 @d,6 @1b,5 @i9,6 z @10,3 @mk,2 @n,6 @1b,5 @n,3 @p3,4 q @t2,8 @1g2,3 @p3,4 @oj,2 @p3,5 q \
@ik,2 -i @ll,8 @en,4 @19,2 -3x @30,7 @1fd,4 @3n,8 @7,3 @3n,2 @c,6 @6,3 -8 @2c,7 t z @10,3 -w @3c,7 @1b,5 @3n,7 @10,3 @3n,7 w @1b,5 x @n,5 x t @3c,3 -38 \
@2y,1 10 @rv,2 @33,2 -6 @38,2 t @6,2 i @me,7 p m @e2,4 @11,2 -2n @1t,7 @5r,a x 11 @5g,3 @r0,7 x s @ny,1 -8 @2,1 d @dw,3 @5,1 0 @7,2 r @o8,1 p @2,1 d 12 s \
@4,1 -q @og,2 @2,1 q 10 @5i,3 -21 @o7,7 @b,3 j @6,2 @b,4 y m @ct,4 @1m,2 -46 @sg,4 u @3,1 @1c,2 c 11 v @6,1 -p @1n,2 v @1n,3 c t 12 @4,1 1 @2,1 12 @5,2 \
-d @5,2 10 @3u,3 @1q,5 @3u,2 x @b,3 @1q,2 y o -sq5vj @1q,3 2 3 13 5 6 14 @2w9,4 15 -ljq6b -i6 -ljqkl p @5,2 -e @5,1 q b 15 -nccar -3 @6,2 @5,2 -f @5,2 a \
d @7,2 -1c @c,4 @n,3 @b,3 -4 -nccp1 @b,4 @5,2 9 e @10,3 -r @d,7 @1b,4 @b,4 -f @5,1 r e @10,3 -1e @7,2 @c,5 @1b,5 @b,6 8 9 16 -ljqyv -36 -ljrd5 q 16 a \
@6,1 -2 @2,1 z @8,1 -9 9 16 e @7,1 k -ncd3b z -ncdhl -9 16 e @6,1 -2 @8,4 14 @2vu,4 @16,2 -3g @39,5 @1b,2 @b,3 @2x,8 a i @7,2 -1d @1y,7 @b,3 -5 @b,7 g e \
@10,3 -s @d,7 @1b,5 @b,6 e @10,3 @3k,8 @b,3 @n,2 s @5,2 -g @5,2 8 g @3f,3 -37 @2y,2 @3f,2 @3n,4 @36,3 -8 g @3f,3 j @2,1 10 @3n,5 -3 @8,3 -8 6 14 @2vi,4 \
@1a,2 -2b @1q,4 @1f,3 @b,3 @2d,8 k @5m,3 -1f @22,7 @5x,a @2vi,4 @3o,7 @o,2 t @1b,5 @z,6 l @10,3 -1h @i,2 @5,2 -h @5,2 d 15 -p4yf7 @n,4 @5,1 @n,3 j 9 16 \
@6s,2 -39 @37,5 @8,2 @37,5 9 16 @6,1 l @6,1 s @5,2 -4 @5,2 14 @2v0,4 @1e,2 -3o @1v,7 @5u,5 @b,6 k @5j,3 -1g @c,7 @5u,a @3az,4 @8,2 -t @2j,7 h @2u,4 t \
@5,2 @35,3 l i @7,2 @3h,4 @c,4 @b,3 -5 -p4yth @b,4 @5,1 u j g @2v,2 -3a @2v,1 r @5,2 -3 @30,2 @b,3 @3b,5 @b,3 5 6 17 8 9 a -ljrrh -7d @2,1 10 @5,2 -b \
@2,1 z 9 e @4,1 c @b,2 @5,2 -c d @6,2 @2,1 d 8 9 18 -ljsjz -2m -ljsy9 q @5,2 -1 @5,2 @b,3 m @6,1 r @5,2 -2 @5,2 17 8 g @19,2 -3j @1e,5 i @13,3 c g e h \
@5,1 -1 @7,2 @5,2 o @1f,2 e @i,2 -o @b,2 -ncdvx o 8 g @17,2 -29 @1n,4 0 @5,2 @b,3 @1n,8 6 17 @9w,4 @x,1 -2b @15,2 @z,2 k @3,1 -c @2,1 11 9 l @4,1 @b,2 11 \
@5,2 @b,3 j @2r,3 -2a @14,7 9 18 -nceof o @6,1 s @5,2 -3 @5,1 t 17 j g @16,2 -3r @v,2 @1b,4 12 g @16,2 @2l,2 12 @5,2 -d @2,1 13 j @2f,3 -2b @1b,3 @10,1 \
@1b,2 s g @6,2 n -ncf2p t @1b,3 @5,2 13 5 p 14 @2k6,4 @7w,2 -at @cd,7 @6,3 @co,8 a @8r,3 @f1,7 s @b,3 @gc,8 q e @8,3 @97,4 @9v,4 @b,3 @o,2 @b,6 e @7,3 \
@dz,5 @1b,8 @gc,7 @jr,3 @8s,1 @gc,3 @co,3 @8,2 @gc,5 q @gc,7 -8 @9g,5 14 @2jr,4 @16,2 -3k @2m,7 @b,3 @1m,8 a v @3k,4 @c,6 @b,3 @n,8 t e @10,3 -u @d,7 \
@1b,5 @fw,3 @3k,4 @10,3 @hj,7 t v @cm,2 -6 @d2,7 8 t @3c,3 -38 @3c,4 @3k,5 @3b,3 t @3c,2 i @cx,6 t p 14 @2j9,4 @1f,2 -2g @5r,9 @eb,2 @1k,4 @g9,4 @i,3 \
@g9,2 @1w,6 @fr,3 @n,5 @b,3 q l @10,3 @3i,2 @10,4 @fg,2 @1b,4 @fm,7 l @10,3 -1i @7,2 @5,2 -i @5,2 @1b,4 @6,2 -p4yf9 -i j q @2t,2 -2h @2y,7 q 16 -p4z7r k \
@6,2 @5,2 -4 -p4zm1 u 14 @2ii,4 @z,2 -3s @2a,7 @b,3 @1x,8 k @54,3 @i6,6 @c,2 @5f,4 @n,7 t l @10,3 -v @2l,4 @d,2 t @2g,2 -5 @2,1 c l @u,3 -o @2r,3 -h v \
@3,1 o @2,1 d j @2g,3 -2i @2l,4 @2w,3 @6,3 k @2r,1 @2w,5 v 5 p 17 @d8,4 @fy,1 -7i @gz,2 @5,2 @ha,2 c a s @4,1 -n @gb,2 @5,2 n @5,2 q e @i,2 -2 @gc,3 o e \
@gc,4 8 @hm,3 @hr,2 @gc,3 @je,2 r @b,3 l @b,6 s 17 @be,4 @13,1 -3n @1a,2 u @14,2 @g9,2 a v @4,1 -n @1e,3 n t @1f,2 b @1f,2 @5,2 -b @1k,3 t @1k,9 s @gg,3 \
k @hw,4 -1 @gl,1 s p 17 j q @hs,2 -2g @hx,7 q @hx,7 @b,2 13 j q @w,2 -2c @is,2 @hx,3 @11,2 @b,3 @hx,7 u 17 j t @16,2 -3v @10,2 @1b,5 t @1b,4 13 @1b,6 \
@v,3 -2c @10,4 @1b,2 t @6,3 m @16,2 -nceoh -3 3 13 w 6 14 @27f,4 @74,2 -7s @8w,7 @b,3 -4 @89,6 t y @u8,3 -1i @8w,6 @uj,5 @b4,7 9 z @10,3 -t @d,7 b @8g,1 \
-4 @8w,2 z d @4,1 -q @8o,2 @5,2 p @b,2 x @uv,3 @8t,5 -5 @5,1 u 9 @6,2 m @8t,6 u 14 @269,4 @1d,2 -3x @ae,7 @b,3 @cz,4 -h y @th,3 -p @22,7 i @ay,3 d g z h \
@5,1 0 @1y,2 @5,2 q @2e,3 @i,2 -p @6,2 @5,2 @b,3 x g @1y,2 -2j @29,2 @2e,3 @23,2 @b,3 @2e,2 @b,5 v 6 14 @24u,4 @v,1 -2i @x,2 @5,2 @12,2 d 11 @3m,2 -r \
@6,2 @a,2 9 12 @4,1 e -qxkjp 14 12 @3,1 -f @5,2 10 @3o,3 -29 @15,2 @1a,5 @b,3 n @6,1 w @5,2 -6 @5,2 @o,2 g 11 @10,1 -46 @2,1 13 @5,2 -e @10,1 13 g @16,2 \
@1b,5 @b,2 @n,3 @1b,4 @10,6 @2w,5 x -qxlc9 -6 w 6 17 x 9 y @8w,1 -71 @99,2 @5,2 @sb,3 9 z @c7,3 14 @5,2 -e @5,2 x @tm,3 -2e @ae,7 @tx,4 @9e,4 17 x g \
@13,2 -36 @13,2 @18,5 g @13,2 e -p500d @18,4 @5,2 x @tj,3 -2d @18,7 g @13,1 o @2,1 @we,3 @58,3 @q,1 -1o @q,1 15 11 @3,1 -f @5,2 9 @3,1 f @2,1 q 10 9 @n,1 \
-1a @p,2 -p50sx 1l @q,2 g @d,1 -2m @2,1 r @5,2 1k @5,2 10 g @g,1 -1a @2,1 @k,2 1m 13 w p 14 @1q6,4 @4x,1 -ag @6l,2 @5,2 @a1,2 d y s @7y,4 @5,2 @b,3 q z \
@i,2 @8l,3 @6x,2 z @3,1 -d @2,1 12 x @m4,3 -26 @81,4 @af,3 @b,3 l @72,7 14 @1o9,4 @u,1 -40 @1a,2 @5,2 @kk,3 y @kq,2 @1q,2 @c1,3 t @1f,2 d @6v,1 12 z @3,1 \
-d @7b,2 x @bu,3 -27 @19,4 @ks,3 @l3,5 @7b,3 @1k,2 @3b,3 @1mf,3 @u,1 -2o @w,2 @5,2 @81,3 q @87,2 @1c,2 15 @9n,4 15 10 @2l,3 @8c,7 x q @87,1 m @2,1 r 14 \
@1l6,3 @n,1 -3d @10,2 @15,5 t @9g,3 q 10 t @m,1 -14 @o,2 @2,1 1j w p 17 x q @7m,2 -6f @8j,2 @7r,3 @5w,1 13 q z @4,1 d @6r,2 @2,1 -e x q @6m,1 -19 @6o,2 \
@5,2 1i @2,1 s 17 x t @r,2 -39 @87,2 y @3,1 @w,2 14 t @v,3 r x t @t,3 s @6x,1 1i p 17 10 q @e,1 -10 @g,2 @7h,2 10 @d,1 -i @2,1 2e @e,2 @u,2 -2p @2,1 s \
-qxm4t 1l @e,4 2f 1 2 19 4 5 1a 7 8 1b a 1c @3y6,2 -oy @3xn,7 1c @31n,3 @3v9,7 a 1d @7,2 @3yy,4 @n,4 @b,3 @3rm,7 s 1b e @10,3 @2cy,2 @d,6 @1b,4 @34k,7 e \
@10,3 @3w9,5 @n,2 t @1b,8 @n,3 8 1b @3yy,5 @42m,3 @3yy,e 1b f e @2cy,3 @3yn,3 @c,2 x @b,3 @3yy,5 @28z,2 x 7 8 1e a 1f @1l,2 -4g @3uy,7 @b,3 -9 @2c,7 a 1g \
@7,2 @41m,7 t @b,3 @2o,8 1e e @10,3 @3z,2 @1b,9 @3w9,8 e @10,3 @3z,8 @b,3 @1y,2 @2f7,6 8 1e @3o,3 -2x @31,2 @3z,7 @9,1 -11 @2,1 @3z,4 @3c,2 1e @3o,3 -k \
@2dl,2 e @2cn,3 @3z,4 @3zk,2 @b,6 1a 7 j 1b k @6d,3 -3i @22,7 @b,3 @3xn,7 t k @6d,3 @3yy,2 @c,6 @6o,5 @2p,6 1b l @10,3 -w @d,7 @b,3 @3d,2 @2kl,6 l @10,3 \
@2i9,4 @2mk,4 1d @2iw,a j 1b @3yy,7 @3yb,5 @3yy,7 @b,3 1b @3yn,3 @40,3 @3yy,4 z @b,3 @3fj,3 @b,5 7 j 1e k @6d,3 -4p @2o,7 @7z,5 @2c,6 k @6d,3 @3z,7 u \
@6o,7 @2o,1 @b,3 1e l 1f @2da,3 @2p9,7 @b,3 @2da,2 @2l8,6 l 1g @7,2 @2m8,6 @c,2 @b,3 @n,8 j 1e @3o,3 -2z @3o,7 @3z,b 1e @3z,8 -3 @3z,5 -16 @2l8,2 @3z,5 5 \
1a m @fz,4 @32e,2 -7t @3ub,7 @b,3 @3yb,8 a 1d @7,2 @3yy,8 @b,3 @n,8 @fz,3 @3qz,4 @34c,6 @1b,5 @b,6 e @10,3 @3w9,2 @c,6 @1b,5 @b,5 u 8 1b @3yn,3 @4my,3 \
@3yn,3 @41z,2 @3yy,7 @2e9,3 y 1b @3yn,3 -j @3yn,4 @3yy,b @b,3 m @fz,4 @1l,2 -4k @31,7 @b,3 @2o,8 a 1g @7,2 @41m,5 @n,2 t @b,3 -8 @2o,7 @fz,3 @8,2 -w \
@10,7 @1b,7 -qxiyj @3z,4 @10,3 @3z,7 u 1g @2ea,3 @2k6,7 8 1e @3z,7 @2z,1 -5 @3z,5 @469,3 @b,5 1e @3z,l 10 1a m @fz,4 @1x,2 -3l @1r,3 @3e1,4 1c @2ev,3 \
@2p,6 u k 1d @7,2 @3xn,5 @6o,5 @3ya,9 @fz,3 @2ia,4 @2hh,3 @d,3 @1b,4 @2jw,6 @fz,3 @2n8,9 v @b,3 @2ia,2 @2il,6 j 1b @3yn,3 @3b0,2 @3yy,5 @42x,9 @b,3 1b \
@3yn,3 -j @2ix,2 @3yy,7 @9,1 @2mk,2 @2j8,2 -5 m @fw,4 @1i,2 -3t @5n,7 @b,3 @1y,5 @2w,3 k @6a,3 -1h @c,7 @6l,4 @b,7 @fw,3 @8,2 -x @d,6 v @1b,8 @39,3 l \
@10,3 @3ew,5 @n,3 @1b,8 @3w,4 1e @3w,8 @7l,2 @3w,4 -15 @39,2 @3w,5 1e @3l,3 -k @3l,4 @2ii,2 -5 @2mt,2 4 5 1h 7 8 1i a 1j @ir,2 -au @no,7 @b,3 @ro,9 1k \
@ro,4 @c,6 @b,3 @n,8 1i e @10,3 -x @kd,7 @1b,5 @b,6 e @10,3 @l0,8 @1b,5 @3yw,6 8 1i @rd,3 @ro,2 @rd,5 y @b,3 @v0,3 a @r1,4 1i @rd,3 -l @rd,6 y @ro,5 x \
@b,5 7 8 1l a 1m @1l,2 -4k @21,7 @b,3 -a @b,7 a 1n @uc,4 @c,6 @b,3 @n,5 @3z,2 u 1l e @10,3 -y @1b,9 @30b,2 @rn,7 e @10,3 @3z,4 @oo,3 v 1n @n,4 @b,4 @no,2 \
8 1l @3o,3 @rn,3 @3o,4 @3z,6 w @b,2 @nc,2 x 1l @3z,5 @3o,3 @c,2 @3z,9 @b,3 1h 7 j 1i k @6d,3 -3n @qd,7 1j @pq,3 @r1,7 k 1k @7,2 @46k,2 @31,6 @b,3 @qd,8 \
1i l @10,3 -y @d,7 @1b,4 @b,6 w l @10,3 -1i @369,7 @b,3 @34y,2 @b,6 j 1i @rd,3 @46k,2 @rd,3 @3d,4 @ro,9 z 1i @rd,3 -l @rd,1 @ro,8 @9,1 @ro,5 -3 -sq4op z \
7 j 1l k @6d,3 -4t @tp,6 w @6o,4 @2z,7 k @6d,3 -1g @c,7 @6o,4 @2o,7 1l l @10,3 -z @d,7 @1b,5 @b,5 x l @10,3 @3z,8 @1b,a x j 1l @3o,3 -31 @3c,2 @3z,4 z f \
k @9,1 -15 @b,4 -2 @4a,2 1l @3o,3 -m @3o,7 @3z,6 @8,1 -3 5 1h m @fw,4 @ng,2 -6y @pn,4 @qy,3 @b,3 @qy,8 a 1k @qa,a 1k @qa,4 @o8,6 @fw,3 @jp,3 @d,7 @b,3 \
@j2,2 @o9,6 e @10,3 @4nu,2 @ow,4 @c,2 @1b,4 @nw,7 8 1i @ra,3 @4qi,2 @ra,5 z @b,3 @qy,3 @vk,4 z 1i @ra,3 -k @ra,4 @n,4 @b,2 -14 @jv,1 @b,5 10 m @fw,4 \
@37,2 -4o @2o,7 1m @6,2 -9 @r8,6 @fw,3 @7,2 @3z,2 @ob,6 @b,3 @2o,8 @fw,3 @8,2 -z @o1,7 @b,3 @o,8 e @10,3 -1g @c,7 @b,3 -9 @nz,7 8 1l @3z,j @b,3 1l @3o,3 \
-l @3o,7 o e @9,1 @3z,5 -4 @nx,1 z 1h m @fw,4 @1m,2 -3q @2p,7 @6o,5 @22,6 k @6d,3 @3du,5 @c,3 @b,3 @2p,8 @fw,3 @8,2 -y @3e7,7 @1b,5 @3be,6 l @10,3 @3du,2 \
@n,5 w @1b,5 @3du,6 j 1i o k @30,1 -37 @r1,5 @8,2 -5 @8,4 1i @ra,2 f @3a3,4 @3e8,2 w m @fe,4 @13,2 @3hb,2 @1j,6 @7h,4 @t7,7 k @5v,3 @3h,8 @66,5 @y,6 \
@fe,3 @7h,4 @1b,b @b,5 @fe,3 @3h,a 1n -sq531 -9 @3ev,2 j 1l @2p,2 -2b @3k5,4 @u9,2 w @b,3 e @3en,4 @35,2 x 19 4 w 1a 7 x 1b y 1c @g9,2 -93 @lz,7 @b,3 \
@3rk,7 v y @1gn,3 -1h @3vu,7 @b,3 @mm,8 1b z @10,3 @3z7,5 @o,3 @1b,5 @3s8,6 z @10,3 @3sv,8 @1b,5 @n,6 x 1b @3yw,3 -32 @3yw,7 @3z7,4 @i0,2 @b,4 10 1b \
@3yw,3 @mm,2 @3yw,4 @if,1 @3z7,7 @in,2 7 x 1e y @1gk,3 -3y @1y,7 @b,3 @lw,8 y @1gk,3 @l8,8 @b,3 @l8,8 1e z @10,3 @qi,2 @1b,9 @3w,9 @10,3 @3w,2 @c,6 @1b,5 \
@3w,7 1e f y @2w,1 -32 @3l,4 @lw,4 @b,2 @3w,5 @b,3 1e @3vn,2 -l @6,1 w @3w3,5 1a 7 10",
  "1b 11 @5y,3 -2r @3z4,7 @69,b 11 @5y,3 @4rg,2 @c,6 @69,a y 1b 12 @10,3 @3o,2 @3yh,6 1c -uipmd -a @2,1 c 12 1d @4,1 -o @6,2 @5,2 o @5,2 @6f,3 @3yo,2 \
@3yb,4 @2j,3 @b,3 @3ym,2 y @5,2 -a @t0,3 10 1e 11 @4v,3 -47 @1i,7 @6h,5 y c -uipmb @b,3 11 @4v,3 @40m,5 @2i,3 1g @1s,1 -b @1u,2 1e 12 1f @5,1 0 @7,2 @2,1 \
p 12 @3,1 -d @2,1 11 10 @4r,3 -1u @1x,4 @40j,3 1e f -uiqev f @5j,3 @5,1 @28,3 w 1a m @cn,4 @dt,2 -7b @fl,7 @b,3 @i2,7 w y @1db,3 @4om,7 w @1dm,5 @n,6 \
@cn,3 @8,2 @1b1,2 @f9,6 1c @3ug,3 c z @u,3 -o @4is,3 -k 1d @3,1 o @fn,2 x 1b @f7,2 -2d @ih,6 v @b,3 @3wp,7 x m @bn,4 @14,2 @4lo,2 @1l,6 @1cm,5 @ky,6 y \
@1cb,3 @hh,5 @2l,3 @1cm,5 @3v8,3 @bk,3 @5,1 -1 @3v4,2 1f @27,1 @29,3 z 1g @4,1 -p @6,2 @3ve,2 x 1e @21,2 -20 @ky,7 @b,3 h @i4,4 @2h,3 1a m @ah,4 @v,1 -2t \
@z,4 11 @3w5,4 1b @3wb,2 @b,2 @3wg,5 13 @q,2 @3wg,4 @3xv,6 1b @3wb,2 @3w,2 z -sq5vl -8 m @8z,3 @q,1 -3c @2,1 11 @5,2 -c @12,2 1e @18,4 13 @18,6 1e @x,2 \
@18,2 @3xd,6 1e @13,1 i @2,1 r 4 w 1h 7 x 1i y @15k,3 -b3 @fd,7 @b,3 @eq,8 y @15k,3 @4ig,7 x @15v,a x 1i z @10,3 @137,2 @10,6 @1b,5 @bt,6 z @10,3 @eb,2 \
@bi,5 @1b,3 @c0,1 @c5,8 x 1i @gd,3 @4fr,3 @4c7,4 -7 @dl,2 1i @6,2 d @bo,7 7 x 1l y @14z,3 @4fi,2 @23,3 @2g,3 @b,3 -b @fr,7 y @14z,3 @ir,7 @b,4 @n,8 1l z \
@10,3 -10 @2g,7 1m @e9,3 d z 1n @c,2 -n @4f1,4 1n @3,1 n @e,2 x 1l @2g,2 -25 @gh,6 y @b,3 @2w,7 z 1h 7 10 1i 11 1j @15,2 -2y @15,4 1j @hm,4 11 1k @hx,3 d \
@a,2 1i @fs,2 b @fs,2 @5,2 -c @fx,3 @49,3 @fx,2 @fm,3 @49,3 1i @fx,3 -uiqt5 @fx,4 @5,1 10 7 10 1l 11 @2y,2 -4b @19,4 11 @13,4 1l @1e,7 @3g,2 11 @q,2 @y,2 \
@1e,6 @13,2 1l -uiqex d @2,1 r w 1h m @98,4 @db,2 -6g @e9,7 1j @da,1 @v3,3 y 1k @6,1 -o @di,2 1k @di,4 @8q,3 @5,1 -2 @b1,3 o z @3,1 -b @bh,2 x @ym,3 -1z \
@dd,7 @b,3 g @bc,4 @b,2 y m @7q,4 @u,1 -46 @13,4 y @ww,2 @14,2 @8,3 1l @1c,2 b @co,2 @5,2 @ct,3 x @wy,3 @1h,4 @16,4 1l @6,2 @1h,3 @cl,1 -7 1h m @68,3 @r,1 \
-21 @t,2 @dr,4 13 1i @4cz,3 r @h,2 @n,1 -y @da,2 @2,1 1g m @5b,3 @e,1 -2o @q,2 @p,2 -uir7h 1f @b,2 @g,1 -6 @k,3 1h 2 19 13 5 1a 14 @28r,4 @3jt,2 -h3 \
@3kg,7 @b,3 @3ny,9 1d @3ny,a @b,3 @n,4 @3l3,3 t @28r,3 @d,2 -v @d,7 @b,2 @3nb,6 @3kr,3 e 1d @7,2 @3lr,8 @b,3 @3ij,2 @37s,6 8 1b @3nq,3 @446,4 @3ny,9 @h,2 \
@3ny,5 -p4z7r -2 @3rf,4 @289,3 @26,2 -3n @3t1,7 @b,2 @26,7 @3h,3 1g @7,2 @3q4,2 @c,5 t @b,3 -7 @2t,7 @289,3 @8,2 -w @3ct,4 @d,3 @1b,4 @b,7 e @10,3 -1g \
@c,7 @1b,4 @3h,6 v 8 1e @446,4 @3o0,3 @30,3 @b,2 @36,1 @3b,2 @3lf,4 @3cg,2 1a 14 @27l,4 @y,2 -2l @3n3,7 @5i,4 @1e,6 u k @57,3 @3py,5 @c,3 1d -p4yf9 -7 \
@323,2 @27f,3 @5,1 -1 @33u,2 @5,2 @3ei,3 l @i,2 -o @i,2 @5,2 @3nm,4 1b @22,2 -2h @3ei,4 @27,2 u @b,3 i @32u,7 14 @266,4 @1p,2 -3w @3ei,4 1f @3,1 n @14,2 k \
1g @4,1 -n @6,2 @5,2 @b,3 @25l,3 @5,1 -2 @7,2 @5,2 @1r,3 l @i,2 @22,3 -qxkjp p j @46,3 -25 @362,4 @1z,3 @4h,4 @34i,7 5 1a 17 @bb,4 -ncdvx -7n @3nk,4 a \
@3,1 -a @3mi,2 1b @3nk,2 @8,2 @3np,5 12 8 1b @3ab,2 @3np,4 @3ne,2 @3nj,2 @b,3 k @3ld,6 u 17 @98,3 @45l,4 @1b,5 1e @1b,4 12 @1b,6 1e @v,2 -2a @3md,7 @b,3 \
@1b,8 1a 17 @78,3 @u,1 -2m @3np,4 @11,3 1b @3np,3 @35i,2 l @3,1 -c @5,2 j @2c,3 @3np,2 u @11,5 1b -nceoh l @35l,3 @5w,3 @u,1 -34 @15,5 @u,1 12 1e @10,2 \
@15,7 @6j,3 @15,4 v @3f5,2 1e @3,1 1g -p50sx s 13 5 1h 14 @1ti,4 @71,2 -ak @bw,7 @b,3 @aw,2 @b,6 a 1k @cu,3 @c,7 @b,3 @bj,7 @1ti,4 @8,2 -y @d,7 @1b,5 \
@3xi,3 @3mw,2 v e @10,3 -1h @n,7 1k @at,4 8 1i @7r,2 -2g @3xs,7 @b,3 h @8i,7 14 @1so,4 @12,2 -3r @2i,6 u @b,3 -8 @1i,7 a 1n @eo,4 @c,6 @b,3 @n,2 @2h,3 \
@b,3 @1so,3 @35,5 @bh,2 1m @b6,4 e 1n @bh,3 @5,3 @b,3 8 1l @2q,3 @cw,4 -2 @2f,2 @b,3 g @2q,6 v 1h 14 @1rf,4 @v,1 -2r @x,2 @5,2 @12,2 e k @3y,2 @c7,3 @5,2 \
@ci,3 1i l @ct,2 @cg,1 11 l @3,1 -b @3h8,2 j @43,3 @cl,2 @e9,5 w @4e,5 @cl,3 @b,3 14 @1pl,4 @3in,4 @y,1 o k @2s,2 -b @3qp,3 o 1l @1c,2 a @1c,2 @1h,6 @2u,3 \
-24 @1h,7 @b,3 @1h,2 x 16 -qxlc7 @e2,2 x 5 1h 17 @92,3 @a2,1 -7s @co,7 1i @co,8 @ai,2 8 1i @dz,3 @cd,4 @41d,2 t @b,3 j @bn,6 v 17 @78,3 @40c,3 @1b,3 -9 \
@5,2 1l @1b,3 @16,2 @3pt,2 -a @1b,3 1l @1b,9 u 1l @bl,1 j @cn,2 1h 17 @5n,3 @o,1 -1x @cd,2 @5,2 @26,2 13 1i @3,1 b @3hf,2 j @3iv,2 -18 @2,1 t 1i @cd,1 \
@cf,2 t 17 @4t,3 @h,1 -38 @o,2 @s,2 1l @3,1 1f @2,1 t j 1l @j,1 -18 @l,2 @p,2 19 13 w 1a 14 @1f9,4 @5a,1 -7s @3nw,4 y @3,1 -c @56,2 1b @3nw,2 c @3n0,2 \
@5,2 @b,2 13 x @l7,3 @3o1,8 @b,3 @3o1,2 @3v1,3 14 x 1e y @q,1 -38 @13,2 @5,2 @6e,3 1e @18,b @kg,3 @18,2 x @kg,5 1e @13,1 k @3n9,2 1a 14 @1cc,3 @o,1 -1x \
@3nt,2 @3q3,2 1b @3,1 1i @2,1 r @e,2 @3nv,5 1k @n,2 1e @d,1 -2p @f,2 -sq6o5 1i 10 @c,1 -c @2,1 2c w 1a 17 @3k,3 @42,1 -6j @hc,2 @hg,2 1b @3,1 1h @51,2 x \
1b @47,1 -19 @hb,2 @2,1 1j 17 x 1e @d,1 -2k @f,2 @2,1 1i x @c,1 -h @2,1 2d 1a 17 10 @a,1 -15 -qxm4t 2e @3n7,2 @c,2 2g @b,2 @9,1 -2s @2,1 2f @b,4 2i 13 w \
1h 14 x 1i @3v,2 -b6 @3k,2 @5,2 @3p,3 @2v,2 @3z,2 r x 1i @a3,2 -13 @4r,3 -5 1i @3,1 1g @2,1 s 14 x 1l @r,2 -3b @4w,6 13 1l @w,3 s x 1l @m,1 -13 @o,2 @2,1 \
1h 1h 14 10 @1c,2 -19 @g,2 @3u,4 -b @2,1 2d @e,2 @9,1 -2s @2,1 2b @b,3 -sq7gp 2f w 1h 17 x @8y,2 -6p @88,2 @2v,1 @3i,3 -g @3qr,3 x @9,1 -2n @2,1 2c @b,2 \
-f @b,2 @q,2 @3i,2 -19 @2,1 2g -qxmxd -f @8,3 -d @2,1 2h @8,1 -e"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block042
