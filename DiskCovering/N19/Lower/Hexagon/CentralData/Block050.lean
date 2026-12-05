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

/-! Deterministic central-range partition subtree with 1423 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block050
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), (1 / 8), (117857142857 / 200000000000)], ![(337 / 320), (1 / 4), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4446, "1n 1 3 g 2 7v0p0sm3 cre66i9s 0 50l 4xs 1 5 w 2 1x7stch5 36ujjmkg 0 9uj 9vk 1 9 1s 2 y821pkh 1lf9rta8 0 jif jr4 1 h 3k 0 7rn 7wg 1 x 74 2 \
r83w6l5 19xtf1ts 1 z 74 0 137h 13i8 2 3tnwwrm3 6dp3394w 1 j 3k 1 11 74 1 13 74 0 3z5 3y8 0 13kr 13i8 0 13y1 @l,2 7rxy539b @1r,1 2 7qekp8kx @3,2 1kanwzl5 \
2jvmu3nk 1 b 1s 1 l 3k 1 15 74 1 17 74 1 n 3k 1 19 74 1 1b 74 0 a7t 9vk 0 k8z jr4 0 14bb @16,2 1ml 1kw 0 km9 @9,2 151v @1c,2 40l3e3nt @1x,1 2 3z1py8zf \
@3,2 zkib2wt @2r,1 2 1zwpc35t @33,1 2 1mg6qdqh @1i,1 2 85sb3rcr @1o,1 1 7 w 1 d 1s 1 p 3k 1 1d 74 1 1f 74 1 r 3k 1 1h 74 1 1j 74 1 f 1s 1 t 3k 1 1l 74 1 \
1n 74 1 v 3k 1 1p 74 1 1r 74 0 1 2 3 4 5 6 7 8 9 a b c -qxhdf 1gv -qxhrp u @5,2 -h @5,2 @b,3 -a @b,3 -sq3hv -i @5,2 a d @c,2 -1e @n,4 @c,3 d @i,2 @n,2 v \
@5,2 -j @5,2 9 e b @8,2 -z @d,7 @b,3 -a -sq3w5 @b,4 @5,2 e @10,3 -1f @c,7 @b,3 -b @6,1 w @b,5 8 9 f a -qxi5z -2y @2,1 x a -qxik9 -3 @2,1 y @b,3 -13 @b,7 \
9 f e @a,1 -m @c,2 e @n,5 @b,2 -13 -sq4af @b,3 -2 @b,2 7 8 g a h @1l,2 -4o @2o,4 @3c,3 @b,3 @2o,2 @3z,4 @21,2 a i @2o,3 @3b,5 @c,2 @b,3 @2o,8 g e @10,3 \
-10 @d,7 @b,3 @o,7 w e @10,3 -1h @n,7 @1b,a w 8 g @3o,3 -2z @3o,4 @31,2 x @b,3 -12 @3c,2 @3z,5 g f e @a,1 -n @2,1 y @3z,3 -sq4op z @b,3 -15 @b,4 -2 @b,2 \
6 7 j 9 k @6d,3 -3u @1r,4 -k @5,2 @b,3 @22,8 k @6d,3 @2p,5 @n,3 @6o,5 x @b,5 9 l @10,3 @40,2 @d,6 @1b,5 @b,5 x l @10,3 -1j @c,7 @b,3 -c @6,1 y @5,2 -l \
@b,2 j 9 f k @30,1 -31 @2,1 z k @3d,5 @b,2 -16 @b,3 @9,1 @3d,2 y 9 f @3z,2 @6,1 x @5,2 -7 @5,2 7 j g k @61,3 -3x @30,7 @6c,5 @20,6 k @61,3 -1i @n,6 x \
@b,3 @2c,2 @n,6 g l @10,3 -11 @d,7 @1b,7 -uipmb @30,2 y l @10,3 -1k @3c,6 y i @i,2 @3n,4 @n,4 j g @3c,3 -32 @3c,4 @3n,6 @70,3 @3m,2 g @3f,2 c @3k,7 5 6 m \
@f8,4 n -qxiyj -72 -qxjct u @5,2 -h @5,2 @b,3 -9 @b,7 a d @7,2 -1f @c,4 -i @5,1 v @b,3 @n,5 @b,3 9 e @10,3 -z @8,2 @d,5 @1b,5 @b,6 e @10,3 -1h @c,7 @1b,5 \
@b,6 8 9 o a -p4xmn -35 -qxjr3 z a -p4y0x -5 @2,1 10 o a @9,1 -14 @b,4 -4 @2,1 z 9 o e @a,1 -m @2,1 10 -qxk5d -5 o @5,1 -5 @5,1 w m @ez,4 @1c,2 -3t @1h,7 \
@b,3 -a @6,1 w @5,2 -j @5,2 a i @2f,9 w @b,3 -b @n,4 @y,3 g e @10,3 -10 @o,7 @1b,b e @10,3 -1i @c,7 @b,3 @n,7 x 8 g @3f,3 -36 @3q,5 @31,1 @3q,7 @8,1 -4 g \
@3f,2 d @3f,2 @3k,5 6 m @ek,4 @17,2 -2w @1n,7 @b,3 @1n,8 k @5p,3 -1j @n,7 @b,3 @n,2 x @5,2 -k @5,2 9 l @10,3 @3l,2 x -sq531 -k b @3,1 n @2,1 d l d @4,1 \
-n @6,2 @a,2 j 9 @28,2 -1y @2d,7 @b,3 f @6,1 x @5,2 -7 @5,1 y m @dk,4 @1c,2 -41 @2c,7 h n -sq52z @5l,2 @1n,2 -j k i @9,2 -n @29,3 @5,1 @k,3 i @f,1 -b \
@1t,2 g l h @5,1 -4 @2,1 e @20,2 l @3,1 -a @2,1 11 j @4i,3 @25,2 @1u,3 -6 @5,2 g o -sq5vj e @20,2 @5,2 @25,2 z 4 5 p 7 8 q a r @dp,2 -bg @pg,4 @n4,3 @b,3 \
@du,2 @jf,6 a s @7,2 -1g @n,7 @b,3 @k2,5 @gq,3 q e @10,3 @fs,2 @10,6 @1b,5 @g3,6 e @10,3 @kq,7 x @b,3 @n,8 8 q f a @f4,1 -30 @n4,4 @qg,3 @b,3 @qr,3 @b,3 \
@jf,2 q @n4,3 -o @n4,3 @jr,3 @nf,8 @9,1 -1 @n,2 7 8 t a @qy,3 -4r @tf,6 w @b,3 @3z,9 @i,3 @3z,2 @c,6 @b,3 @n,8 t e @10,3 -12 @31,7 @1b,5 @3z,7 @10,3 \
@l2,2 @c,6 @1b,5 @ke,3 @3z,4 t @3z,5 y a @n3,4 @b,3 -14 @b,6 z t @3o,3 -q @ke,2 @b,2 @jx,2 -6 @jx,2 p 7 j q k @64,3 -31 @1t,7 @6f,b k @64,3 @2g,5 @lw,3 s \
@2b,2 -d @m7,7 q l r @8,2 @3r,2 @d,6 r -uipmd -c @2,1 d l @u,3 -m @h,5 -uiq0l y s @h,4 j q @2k,2 -24 @mm,7 @b,3 b @3k,3 -uiqev -8 @3e,2 7 j t k @54,3 -42 \
@1o,7 u @2c,9 z k v @7,2 @p6,4 @c,4 @b,3 -d @20,2 @1x,1 -l t l u @5,1 -5 @24,2 @2,1 m l v @4,1 -9 @8,4 j t @23,2 -1q @2e,6 y t @29,2 @5p,2 z @2e,3 -uiqt5 \
10 5 p m @d5,4 @f8,2 -77 @ll,7 @b,3 @ll,9 s @ll,4 @c,6 @b,3 @g0,3 @b,5 q e @10,3 -12 @d,7 @1b,7 @gf,4 e @10,3 @jb,2 @gr,5 w s @hb,4 y @iy,2 8 q @l7,3 -2a \
@l7,3 -3 @io,5 q @6,2 c @gu,4 @ow,5 t a @rj,3 -3w @2o,7 @b,3 @2o,8 a @3t,3 @3b,7 x v @20,2 -c @j2,7 t e u @8,2 -13 @d,7 u @jf,4 e v @4,1 -m @je,2 @5,2 m \
@5,2 8 t @2d,2 -2a @lh,6 x @b,3 b @jc,4 @jn,2 y p m @bk,4 @v,1 -33 @18,2 @5,2 @mr,3 k s @1d,4 @1c,2 q @ks,2 9 @ks,2 @kx,6 q @15,2 -1x @43,3 @1a,4 @b,3 d \
-sq69t z @kx,3 @5,2 m j t k @t,1 -46 @2,1 10 @5,2 -8 @5,2 t @1b,7 -9 @1b,3 t @1b,3 @v,1 @2l,4 @10,2 t -sq5vl c @2,1 s 3 4 w 6 7 x 9 y @13w,3 -8y @dq,7 b \
@ar,2 @lg,2 @b2,3 @d1,3 y @13w,3 @be,7 y @as,2 @d8,3 9 z b @5,1 -3 @b3,3 n z @4,2 -b @8,4 x @13v,3 -1s @de,3 @5,1 @de,2 y 9 @b6,2 @10m,2 @bb,3 -9 @dp,3 x \
g y h @1j,2 -46 @1j,2 @cr,2 h @cd,2 @16,2 y i @4,1 -m @cn,4 g z @4,1 a @2,1 10 @5,2 -a @5,2 x @11y,3 @1n,4 @f1,4 g @1n,3 @ct,1 @1n,4 @cy,2 6 7 10 9 11 \
@u,1 -34 @w,2 @5,2 @2q,2 11 9 @3,1 b -wbbqt q 10 @2i,3 -s @q,2 -uiqex -9 9 @3,1 1d @2,1 r 7 10 g @r,2 -3f @r,2 @v,2 g @r,1 1c @2,1 r 10 g @j,1 -s @l,2 \
@2,1 1e w 6 m x 9 @c3,2 -5t @6d,2 @5,2 @7t,3 9 z @4,1 @vb,2 12 @5,2 @a0,2 12 x 9 @6o,2 -20 @sl,2 @7t,4 y 9 @6r,1 f @6t,2 m x g @10,2 -3b @15,7 g @14,2 \
-uir7h r x g @m,1 -x @o,2 @2,1 1e 6 m 10 @8b,2 -1e @g,2 @2,1 1g 10 @d,1 -6 @2,1 29 m 10 @9,1 -2r @2,1 27 @b,2 -4 -uis01 2a 4 w p 7 x q @kz,3 -az @5j,4 \
@5z,2 @id,2 z q @5o,b q @4i,2 -1r @5d,7 q @3w,1 b @4l,3 x t @10,2 -3a @p,2 @5,2 @u,3 t @14,2 @4o,2 x @ja,3 @5h,2 11 @5h,2 t @3,1 1b @w,2 p 7 10 q @k,1 \
-29 @63,2 @5e,2 @5z,2 0 -wbcjd 26 7 10 @9,1 -2r @2,1 24 10 @9,1 1 @b,2 w p m x q @4a,2 -5w @54,2 @4e,2 q @3h,1 1c @2,1 s x q @4c,3 @bx,2 1e m x t @d,1 \
-2m @f,2 @2,1 1d x @40,3 27 p @4c,3 -1i @2,1 28 10 @a,1 -3 @2,1 2b @b,3 -2u @2,1 29 @a,2 2 3 12 5 6 13 @1b3,4 14 -p4yf7 -fj -p4yth v @5,2 -h @5,1 u @b,3 \
-8 @b,2 -p4yf9 -h a d @9,2 -n @k,7 d @f,1 -8 @2,1 e 9 e b @5,1 -5 @7,2 @5,2 n @2,1 d e @i,2 -n @b,2 -qxkjp n 8 9 15 -p4z7r -23 -p4zm1 u @5,2 -3 @5,1 v \
@b,3 g @6,2 @5,2 -4 @5,1 w 13 @19o,4 @1m,2 -3w @20,4 h @3,1 m @16,2 a i @4,1 -m @1i,2 @5,2 n @1f,1 e g e @i,2 -5 @7,1 d @1o,2 @1r,2 -9 @2,1 11 8 g @1t,4 \
@1i,3 @1t,2 w @b,3 f @6,2 @1t,5 6 13 j 9 k @u,1 -2x @w,2 @5,2 -a @2,1 12 9 l @4,1 a @6,2 @5,2 @b,3 j @2u,3 -25 @11,3 -qxlc7 @11,2 x 9 -qxlc9 h @2,1 s 13 \
j g @10,2 -37 @15,4 @26,2 12 g @15,5 @14,2 j g @x,2 -12 @x,2 @u,1 -4 g @3,1 1d @2,1 t 5 6 16 8 9 a -ncdvx -70 -p500d 11 a @3,1 -9 @2,1 12 9 e @4,1 9 @2,1 \
13 @5,2 -a @5,2 8 9 17 -nceof -2a -ncf2p u @5,2 -1 @5,2 9 -p50sx i @2,1 u 16 8 g @10,2 -34 @10,2 @15,5 g @3,1 @7,2 t 8 g -nceoh -17 @o,1 t g @3,1 1d @2,1 \
v 6 16 j @1l,2 -23 @j,2 @2,1 1f j @d,1 -f @2,1 2b 16 j @x,2 -2i @2,1 u -qxm4t @e,3 -e @2,1 2c 12 5 p 13 @ux,4 @64,1 -af @6m,2 r @3m,1 m @6g,2 a s @4,1 -m \
@6,2 @6f,2 q @4,2 8 @4f,2 @6l,4 12 8 q @6l,a q @4i,2 @6l,2 x @5k,5 13 @t6,4 @u,1 -41 @19,4 @5a,2 -8 @2,1 10 t @9,2 9 @1e,4 @b,2 11 8 t @y,2 @1e,2 @13,6 t \
@5m,1 e @2,1 u p 13 j q @6j,2 -27 @24,2 @6o,5 q @6n,3 t j q @n,1 -12 @6d,2 @2,1 1e 13 j t @d,1 -2i @2,1 u -sq6o5 1c j @d,2 -8 @16,2 @h,2 5 p 16 8 q @5f,2 \
-6c @6g,2 @5r,5 q @5r,5 q @4r,1 @5r,2 v @5q,2 16 8 @5j,2 -2d @2,1 v @5,2 1c @5c,1 u 8 t @k,5 1e p 16 j @d,1 -1d @2,1 2a @5r,2 -d @2,1 2d @b,3 -2l @2,1 2b \
@b,2 -c -qxmxd 2e 3 12 @b3,3 x @42,2 -8p @2,1 s @2k,1 1f @9g,2 -a @2,1 2a 13 x g @c,1 -2m @c,1 @e,2 1g @e,2 -9 @2,1 2b 6 13 10 @a,1 -1e @2,1 2c 10 -sq7gp \
-9 @2,1 2f @b,3 -2v @2,1 2d @a,2 w 6 16 x @1r,1 -4d @2,1 2d x @7v,2 @1t,1 2f @b,3 -2q @2,1 2e @8,1 -d 6 16 @6,1 13 @6,1 25 16 -sq899 -d @5,1 27 12 w p 13 \
x @15,1 -9f @2,1 29 @1u,3 @1a,1 2d @b,3 -2q @2,1 2a x @9,1 -7 @2,1 2e p 13 -uissl -1j @6,1 27 @5,2 -h @5,1 29 w p @1l,3 -4i @2,1 2g @1l,2 @1f,2 -b @1k,2 \
p @6,2 12 @6,1 2a @5,2 -f -sq91t 2d 1 2 18 4 5 19 7 8 1a a 1b @vj,2 -pt @1dc,7 @b,3 @1aj,8 a 1c @1gy,4 @c,6 @b,3 @187,2 @b,5 y 1a e @10,3 -14 @d,7 1b \
@18v,4 @1dn,5 y e 1c @7,2 @21o,2 @xh,3 @1b,5 @18v,4 @1b0,4 z 8 1a @1dz,3 @21o,2 @1dz,6 @1ea,5 x @1hl,2 1a @w3,2 9 @191,4 @1e4,2 y 7 8 1d a 1e @24,2 -3y \
@29,4 @3k,2 x 1e @29,a a 1f @7,2 @1e3,4 @c,4 @b,3 -e @2k,5 @2e,2 1d e @10,3 -15 @1dm,6 z @b,3 -e @1bs,4 e @x,3 @s,3 @k,5 1f @f,1 -e @to,2 8 1d @2m,2 -22 \
@2r,7 1d @si,2 7 @z5,4 @b,3 19 7 j 1a k @51,3 -37 @18,6 y 1b @16,1 -d @18,2 k 1c @1t,2 @2,1 e @5,2 l @b,2 1a @4,2 @1dr,2 z @5,2 -8 @5,2 j 1a @v0,3 @120,4 \
-7 @v5,2 @b,3 9 @vb,4 @1dm,3 7 j 1d k 1e @u,1 -46 @1c,2 @1b,2 k @13,4 1d @19,2 8 @1e,6 10 j @2x,3 @we,2 10 @13,5 @10x,2 8 @2,1 s 5 19 m @9q,4 @1a3,2 -6b \
@1a8,7 @b,3 @1aw,3 @1u7,2 a 1c @9,2 -m @1d5,2 @5,2 -k -sq5h9 y 1c @f,1 -d @199,2 @9h,3 @5,1 -6 @19g,4 e @f,2 @18b,2 @8,3 8 1a @1an,2 @19d,5 -4 @5,2 1a \
@6,2 @1ay,6 @19d,3 @8e,4 @1j,2 -42 @1j,2 @1et,2 1e @3,1 @198,2 e a 1f @4,1 -l @1c,4 1d @4,2 7 @19v,2 @5,2 @1a0,3 8 1d @17,2 -1w @1c,4 -5 @12w,2 @b,3 a \
@1b0,4 @1n,2 10 19 m @6z,3 @u,1 -3a @1b1,6 11 1a @3,1 8 @xn,1 t j @2i,3 -w @v,2 @12r,2 1a @3,1 1b @yz,2 m @62,3 @13z,4 @o,1 -8 1d @3,1 1a @t,3 1d @j,1 -w \
@2,1 u @p,2 4 5 1g 7 8 1h a 1i @8g,2 -ab @1nz,7 @b,3 @ad,3 @a9,5 a 1j @bo,3 @c,7 @b,3 -f @am,2 @97,2 1h e 1i @5,1 -7 @80,2 @5,2 @80,2 e e 1j @9n,4 @8b,2 \
8 1h @7q,2 @1mv,2 @99,4 @5,2 @b,3 7 @99,4 @9k,3 7 8 1k a 1l @1j,2 -42 @1j,2 @ca,5 1l @15,1 -f @19,2 a 1m @26,4 @20,3 1m @1t,4 1k @1p,2 @9m,2 y @5,2 -6 \
@5,2 8 1k @1g,2 -1o @1g,1 @co,4 @1l,2 @b,3 6 @a2,4 @1w,2 11 1g 7 j 1h @15,2 -3g @as,2 @5,2 @3a,2 z 1h -wbbqt 8 @2,1 s j @2r,3 -r @16c,3 -8 1h @3,1 18 \
@2,1 t 7 j 1k @r,2 -3a @m,1 z @2,1 -7 1k @3,1 17 @2,1 t j 1k @j,1 -q @l,2 -wbcjd 18 5 1g m @5z,4 @6o,1 -5m @8v,3 l a @3,1 -7 @7t,2 1h @90,7 @b,2 11 8 1h \
@1ip,4 @8p,3 @90,2 z 1h @78,1 @1by,2 u m @4q,3 @n,1 -37 @u,2 @5,2 @br,2 10 1k @7y,1 6 @2,1 u 8 1k @u,2 -v @8t,3 -5 1k @3,1 18 @2,1 v 1g m j 1h @k,1 -2h \
@m,2 @2,1 19 j @d,1 -1 -uis01 26 m j @9,1 -2l @2,1 25 j @9,1 @b,2 27 18 4 w 19 7 x 1a @it,2 -93 @f6,2 @3i,1 -9 1a @3,1 @2,2 r x 1a @3n,3 s @1ao,2 7 x 1d \
@d,1 -2m @4v,2 @2,1 19 x @c,1 2 @41,1 24 19 @1am,3 -1n @1am,4 3 @2,1 27 @b,3 -2u @2,1 25 @8,1 @1n,3 m x @20,1 -3s @22,2 x @20,1 -2 @2,1 28 @b,3 -2p \
@1ef,2 @b,4 2a 19 m -wbdbx -1o @6,1 29 @5,2 -k @1ae,2 4 w 1g 7 x @18,1 -9e @2,1 22 x @1l,3 24 @b,3 -2o @b,4 5 @2,1 25 1g 7 -y3xv9 -1r @6,1 2a @5,2 -o \
-y3ynt 2e w 1g @1o,3 -3v @1o,2 @1a,1 0 @1f,2 -i @1q,2 1g @6,2 j -wbe4h 2e @5,2 -m @5,1 2h 2 18 12 5 19 13 @iu,3 @wb,1 -gh @10o,2 @5,2 -7 @5,2 1a @12i,4 \
@16m,2 -9 8 1a @10w,2 -11 -qxlqh @uy,2 -3 1a @3,1 1b @zs,2 13 @hl,3 @17l,4 @z,5 1d @vb,1 8 @2,1 u 8 @178,2 -11 @2,1 v @s,2 19 13 j 1a @e,1 -1i @g,2 @2,1 \
1d j @d,1 @vv,2 29 13 j @9,1 -2k @2,1 27 j @9,1 -6 @2,1 2b 5 19 16 8 1a -p500d -6i @10g,2 @vy,1 1c 8 @xu,1 -b @2,1 29 16 8 @9,1 -2f @2,1 28 @b,2 -a @w1,1 \
2b @q,2 @10a,2 -1i @2,1 2c @9,1 -b @8,3 -9 @ye,3 -a 12 5 1g 13 @b3,3 @2k,1 -8s @3f,2 @1q,1 -8 @2,1 1a 8 1h @24,1 -6 @2l,3 1c 13 8 1k @d,1 -2g @2,1 v @h,3 \
@c,1 -5 @29,1 28 @z,2 @2l,2 -1n @z2,2 @2l,2 @c,2 2c @b,3 -2o @z2,2 @8,1 -4 5 1g @2f,3 -4b @2,1 29 8 @1w,2 @2,1 2d @b,3 -2j @12o,2 @8,1 -9 @k,2 @yp,1 r \
@6,1 26 @5,2 @j,2 29 18 12 w 19 @10a,3 -7c @2,1 2b @43,2 @101,2 -f @1x,2 @e,2 @6,1 s -uitl5 2c @5,2 -i @5,1 2f w 19 @z,2 -4n @11j,2 @5,2 -c @zy,1 2b 19 \
-sq89d z @2,1 1z 12 w 1g @p,2 -7x @10,1 2a @5,2 -g @u,1 2d 1g -uissp p @2,1 1y w @23,3 -28 @u,1 2e @r,1 -e -uiudt 3e"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block050
