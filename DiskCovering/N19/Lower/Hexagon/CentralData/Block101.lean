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

/-! Deterministic central-range partition subtree with 3706 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block101
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (1 / 2), (803571428571 / 1000000000000)], ![(87 / 128), (9 / 16), (830357142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11310, String.intercalate " " [
  "1s 0 367 4xs 1 h w 2 57njpymh 6dp3394w 0 65r 9vk 1 x 1s 2 5646a3y3 @9,2 c4v jr4 1 1t 3k 1 1v 3k 0 2i1 3y8 0 otn 13i8 0 p6x 13i8 1 3l 74 2 1ac4e1nh \
1lf9rta8 1 3n 74 2 2lfxi0n5 36ujjmkg 1 3p 74 1 3r 74 2 23od9ix5 2jvmu3nk 2 ajx7rha3 cre66i9s 2 agugvrxb @3,2 58t2sumr @1c,1 2 2msdrdzh @l,1 2 5acg8pb5 \
@1i,2 1ekh 270g 1 z 1s 1 1x 3k 1 3t 74 1 3v 74 1 1z 3k 1 3x 74 1 3z 74 0 6j1 9vk 0 cvf jr4 0 pk7 13i8 2 abgnuajz @19,1 0 1fb1 270g 0 56p 7wg 0 1fob @6,2 \
1g1l @19,2 79 e8 1 7b e8 2 22llutuh @20,2 aejepzwr @o,1 1 7d e8 1 7f e8 1 7h e8 0 d8p jr4 0 qar @36,2 1gev @x,2 ak1 fsw 0 qo1 @9,2 1h5f @9,2 1hip @3,2 \
a6r fsw 1 77 e8 1 75 e8 1 7j e8 1 7l e8 1 7n e8 1 7p e8 1 7r e8 1 7t e8 1 7v e8 0 1 2 3 4 5 6 -28zos 1se -4078s 1x 6 -290a8 -17 7 -3yt9s 1y @2,1 1e 5 6 \
-2ae98 -1d -41lt8 1y 6 -2aeuo -17 8 -407u8 20 @2,1 1f 4 5 9 7 a -3ysoc -2z @2,1 10 @5,2 e @5,2 7 b c -3xe3w -d @2,1 p c d -5olnu c -5olv0 f @5,2 a @5,2 b \
@m,2 -r @2,1 q e @h,6 -5q08a b @5,2 9 7 f a -3xepa -4u @2,1 11 a -3xf3k -n @2,1 11 f a -3yt9q -1 @2,1 12 a -3yto0 @b,3 7 f b @l,1 -s c -5om9a 12 @2,1 p b \
@d,1 -1c c -5n834 11 -5omnk q @h,3 -r e @h,3 r b e @i,1 -1e @2,1 q e @i,1 d @k,2 5 9 8 a @3v,1 -3p @29,1 11 @5,2 f @2,1 11 8 b g @a,1 -e @2l,2 g @2g,2 \
@2l,2 @5,3 a -5q0fg g b h @f,1 -s @2,1 r h @h,3 @c,2 @32,3 @5,2 9 8 @2r,3 -4z @2,1 11 @2r,3 @2,1 12 @b,3 0 @32,5 @b,2 8 f b @a,1 -u g @2j,1 13 @2l,3 g \
@2l,4 g @2l,3 r @k,3 -s h -5q0tq 13 @2,1 s b h @y,1 -1g @2,1 r h @k,2 -5q180 s 3 4 i 6 -2912r -by 7 -3yu2b 1z @2,1 1e 6 -27n3r -2o 7 -3xg3b 20 j -3xg39 \
1e -3xghj d @k,3 -1p 8 @i,1 21 -408mr 1f 6 -291o7 -2q 8 j -3yunp 22 -3yv1z d @5,2 13 @5,1 e 4 i 9 7 a -3xfhv -3d c @3,1 11 @2,1 q @8,2 -c e @8,4 7 b c k \
-3w0xd -13 -3w14j e k -3xfht c @5,2 c k -5n8hd -2 -5n8oj e @5,2 c l -5n8oi f -5n8vn 7 b @l,3 -y @q,5 -3xfoz e e k -5on1t -2 @l,5 @8,2 5 @8,5 9 7 j a \
@2z,1 -57 -3w1it 12 a -3w1x3 -p @2,1 12 @b,3 0 @2,1 12 a @3d,1 -o @2,1 12 7 j b c @m,1 -r @2,1 q c m -5n92s d -5n99x 7 @5,2 j @5,2 b c @y,1 -1m @2,1 q c \
n -5n9h2 d -5lv3r 7 @5,2 j -5n9o7 @z,3 e @x,1 -y @2,1 r e @z,7 k @z,3 e @x,1 -1o n -3w1x2 r -3w247 7 e @x,2 6 @x,2 @5,2 k o @6,2 @2,1 l i 9 8 a @5j,1 -4i \
g @4m,1 13 @4w,3 @8,1 -c h @3,1 13 @2,1 r 8 b g @41,2 -16 @41,1 f @46,4 f g @46,4 -5on8y f -5ong3 7 k o @47,2 @2,1 k @b,2 -5 @b,1 8 b h @r,2 -10 @r,1 g k \
-3yu29 @w,3 h @o,3 -2 @o,7 @b,3 4 @2,1 l @b,5 9 8 @4x,3 -5e @4x,4 -p @2,1 13 j a @7v,1 1 @b,1 13 @b,3 h @3,1 14 @2,1 s 8 j b g @e,1 -1l @2,1 r g @4c,6 \
-5onn8 @4c,2 8 b g @4a,2 -1p @4a,2 n -3xghi l @5,2 g n o @4g,2 @4d,4 -d @2,1 k @b,3 0 @2,1 l @b,5 j b h @1f,1 -1j @1h,2 h @1c,2 d -5onud 8 @1h,3 o @6,2 \
@2,1 l b h @1f,2 -2b -3xgon 8 @5,2 k @5,2 h n o -5oo1i 5 @19,6 l @b,3 0 @2,1 l o -5oo8n -e @b,2 2 3 p 5 6 -2bsto -af @j3,1 21 @j3,2 -18 q @j1,1 21 -41meo \
1h @e,3 -1f -430do 23 6 -2btf4 -19 -430z4 24 p 5 9 q @g7,2 -1r @2,1 12 a @v,1 g @5,1 13 q b r @5,1 -g @2,1 r r @fv,4 h d -5resq @fv,2 h b s @f,1 -t @2,1 \
s s @c,2 c -5rezw @h,4 @5,2 9 q f -407u6 -56 a -4088g f @ey,1 13 @8,2 0 @8,2 g @2,1 14 q @fm,3 -w r @fk,1 14 @fm,3 r @fm,3 s r @fk,1 c @2,1 t f b @u,1 -t \
s @i,1 15 @k,3 @x,1 -1h s @f,1 15 @h,2 5 9 t @2r,2 -3y @2,1 13 @2,1 h t b u @2a,1 n @2,1 t u -5ress c @2,1 t b @f,1 -c v @6,1 15 -5std8 u 9 t f -41mem \
-4w @26,5 @8,2 1 -41msw g @1r,4 8 u -5rfe6 16 @2,1 t @1r,2 -1i u @1p,1 16 -5rfsg @28,5 @g,2 @e,2 -p v @c,1 17 @2,1 u 3 p i 6 -2afn7 -cu q @hm,1 23 @2,1 \
1i 6 -2ag8n -2t q j -40985 23 @hj,2 @5,2 15 -409mf e i 6 -2bu7n -1t t -41n77 25 @2,1 1l @n,2 -2x t -40987 26 -41nsn 1l p i 9 @d1,3 -3b r @3,1 14 @d1,2 a \
@1a,1 -c s @8,3 t q b r @c8,2 -18 -3yu9f f @5,2 d @5,1 g r @c2,3 -4 @c2,7 k -5q1m9 5 @8,2 g @d9,3 s @r,2 -11 @r,2 @w,5 s @l,2 -3 l -5q1te g -5q20j @t,5 \
@8,1 h @8,2 9 q @cs,3 -5m @2,1 14 a @37,1 -q r @cq,1 15 @5,1 s @e,3 -r @e,5 @2,1 16 q j b r @bk,1 -v @d,1 s r @bm,7 l @5,2 b r @be,2 -1r @be,1 @d3,4 \
@bj,2 r @b8,3 6 @b8,5 @2,1 @bj,4 1 @b,6 m j b s @1f,1 -1m @2,1 t s @1h,6 -5q27o m -5q2et 8 b s @1c,2 -1t @d0,3 -3yv1y m -3yv93 8 s @d0,4 @2,1 m @16,5 \
@d0,5 @b,6 i 9 t @5r,2 -4u u @3,1 15 @2,1 @8,3 -c @7,2 t b u @4v,2 -h @4v,1 h k -408mp @50,3 u @50,7 9 @50,3 -5q1tf h b v @l,2 -u -408tv @q,4 @5,2 v k \
-5rg6p -4 @i,2 @5,2 e -5rgdv h 9 t j a @8j,1 -5m @8l,2 a @8m,1 @56,3 @b,3 2 @2,1 16 @b,2 -r @2,1 17 t j b u @3y,1 -x @2,1 u u @3v,2 d @3v,2 @40,4 9 b u \
@3v,2 -1u @3v,2 @40,5 u n -5q2ly 5 @3m,2 9 @3x,3 @8,1 0 o -5q2t3 8 @2,1 n j b v @19,1 -1p @1o,1 v v @1b,4 9 @5,2 n @5b,3 v @29,1 -1v @2,1 v v @x,2 d @u,1 \
9 @5,2 n @5,2 1 2 w 4 5 x 7 y @102,3 -e3 @x0,3 @102,3 g @b,3 -3 z -5n7aj f -5n7ho 8 d 10 @9,1 3 @2,1 j z -5oluz -4 @b,2 y @10h,3 -10 @w,7 e @o,3 -3 @o,4 \
-3 -5om24 @z,4 2 @2,1 k @z,3 @b,2 7 11 c d 12 -5n73e -1s @2,1 k @1o,2 -4 12 @1e,2 @2,1 k d 12 @q,1 -h @e,1 j z 12 @f,1 -3 @2,1 k @h,2 -c @h,2 c d 13 @g,1 \
-v -7eene k z 13 @x,2 -7eeuj k 13 @i,2 -7ef1o k @h,3 -i @h,5 -3 @h,7 11 e @1i,3 -1m @2a,3 12 @2b,2 @l,1 l @1i,5 @h,3 -i @h,6 @2,1 l 12 @2v,1 @h,3 e d 13 \
@g,1 -w 14 @1j,2 @2,1 e @1l,3 -h @1l,6 l @k,3 -j 15 @i,1 l -7ft7u d @k,5 l @25,5 x 7 f y c -5n7ou -5w -5om9a q c 16 -5n7ot d -5n7vy 8 @5,2 i @5,2 y \
@14q,2 -1m 17 -5n833 q -5n8a8 8 c @6,2 5 @6,2 @5,2 j @5,1 7 f y @152,2 -10 @12h,2 e 16 -5om99 @12,4 @5,1 j -5omge 7 y e 17 -5omnj -1m @p,2 @5,2 j -5omuo \
8 e @15,3 10 @16,2 @2,1 k 17 10 @9,1 -1 @2,1 l @b,2 -d @2,1 l 7 f 11 c 16 12 @28,1 -2d @2,1 k 12 @1e,1 -c @2,1 k @b,3 -1 @b,7 c 16 13 @a,1 -f -7ef8t l 13 \
@a,1 -d -7effy l @b,3 -2 @b,7 11 c 17 12 @1o,1 -28 @2,1 k 12 @1o,1 -c @21,3 @b,2 @21,2 @b,6 c 17 13 @a,1 -f -7d12n l 13 -5ltps -d -7d19s l @b,3 -2 -7efn3 \
l 13 @2o,2 @b,2 f 11 e @2c,3 -1m @2n,h l e @2c,3 -g @2c,4 -c @2c,1 k @b,3 -1 @2n,8 e @2c,3 -29 @2n,c l @b,2 @4o,3 e @2n,4 @2c,5 -7efu8 @2n,4 -1 @b,7 5 x \
8 y @1a7,3 -4s @1at,5 @5,1 h g @cm,3 -4 @cm,6 9 @cx,8 @d8,3 y @1bb,3 -12 @vg,3 @1bb,4 h d 10 @7,1 -4 @2,1 l @z,7 @9,1 2 @2,1 k z -5q0ff @z,2 9 8 11 g \
@bj,3 -1w @bj,5 -3 @2,1 k @bj,3 @2,1 l @h,3 -j @2,1 l @c0,9 @2,1 k g @c0,4 18 @be,1 k @2,1 @c0,3 @j,1 -h -7ftez l 13 @j,1 -d @c0,6 19 @i,1 @c0,2 @k,a \
-7ftm4 l 11 h @1o,3 -1o @1o,c @25,3 @2y,1 @25,6 @2m,2 @h,3 -d @h,2 h @1l,3 -y 1a @1l,3 f @1l,3 -i @1l,4 -c @1l,2 @25,4 @j,2 @h,3 -3 @h,7 x 8 f y g @cq,2 \
-64 @cq,1 @cv,5 8 @b,3 5 @b,7 y g @d1,2 -1o @d1,2 @5,2 k @5,2 g 17 10 @7,1 5 @9,2 @cy,2 @8l,4 @b,2 -1 @2,1 l 10 @l,1 -c @2,1 k f y h @17,2 -1m @1c,3 \
-5q0tp k @5,2 @b,3 @1n,5 @b,3 y h @1i,2 -1p @1n,7 h @1n,5 @1c,5 l @1n,8 -d @b,2 8 f 11 g 16 12 @19,1 -2h @2,1 l 12 @1c,1 @c9,5 @9,1 -1 @b,5 @2,1 k g \
@ew,d @n,2 @ck,6 l 11 g @by,3 -2b @by,7 @b,2 @21,2 @b,7 g @c9,j -c @b,2 f 11 h @2c,3 -1p @2c,6 l @2n,8 -d @2,1 m h @2c,3 -g -7ftt9 l 13 @c,2 -7fu0e m \
@b,3 -2 @b,1 m @b,5 11 h @2c,3 -2d @4d,2 12 @4o,5 @2n,3 @b,4 @4o,2 m h 17 13 @a,1 -g @2n,6 m @b,3 -1 -7fu7j m 13 @n,2 @b,2 4 5 1b 7 1c c d 1d @nc,1 -6k \
@ph,3 1d @na,1 @py,2 l 1d @bu,1 @py,4 @h,2 @py,4 @h,2 @py,3 @h,4 l c d 1e @g,1 -x @od,2 z 1e @i,2 -7d0a3 k 1e -7d0h8 -c @2,1 l @h,3 -j @z,3 @h,3 @1g,2 1e \
@z,4 1c e d 1d @pw,2 -1p @2,1 d @5,2 7 @q1,3 @1o,2 @ph,3 @1o,2 @e1,4 1d @pz,2 @17,2 e @5,2 @n,e e d 1e @16,2 @2c,2 e @1b,6 @20,2 @o,3 @20,2 @o,2 m d 1e \
@16,2 -k @1b,8 @n,7 @2n,3 7 1f c d 1g @i,1 -2h @3o,3 1g @3m,1 -4 @2,1 l 1g @3o,5 @h,2 @16,2 m z 1g @54,2 @h,7 c d 1h -7d02y -x -947my l z 1h @g,1 -3 \
-947u3 l 1h @i,2 -94818 l d 1h @z,2 @h,7 m @h,2 -d @h,1 m 1f e d 1g @37,2 -1s @2k,2 @2,1 8 @1l,4 @2,1 m 1g @39,2 @o,1 m d 1g @34,2 -l @2,1 f @39,6 @n,2 \
@39,3 @n,2 @39,2 m e @1r,3 -z -95m7e m z 1h @6e,2 @1r,7 @h,3 -l @h,6 -95mej m 1h @1m,2 @h,2 1b 7 f 1c c 16 1d @da,1 -6a -7d0od l 1d -7d0vi -d @2,1 l @b,3 \
@sj,3 1d @dl,1 -c @b,1 @t6,3 1e @l,1 -f @n,2 1e @a,1 @c,2 l @b,2 @n,2 @b,7 1c c 17 1d @sh,1 -2b @sj,2 1d @s6,1 -c @2,1 k @b,3 -1 @b,4 @sj,3 c 17 1e @a,1 \
@t6,3 1e @n,3 l @b,3 -2 @b,4 @n,2 m f 1c e @2c,3 -1p @2c,4 @ga,4 @b,2 @ga,3 @b,4 m e @2c,3 @t6,3 1e @2z,3 @2n,5 @2,1 m @b,2 @n,3 1c e 17 1d @dl,1 -2c \
@dn,2 1d @da,1 @v6,4 @b,2 @ga,3 @b,3 @dn,2 e @2c,3 -g @2,1 m @2c,4 @2n,3 @n,3 @b,3 -e @2n,2 7 f 1f c 16 1g @4b,1 -2h @4d,2 1g @5b,3 m @b,3 @4o,3 @b,5 c \
16 1h @5b,2 -9488d l 1h @c,2 -948fi m @b,3 -2 @b,1 m @b,5 1f c 17 1g @1z,1 -2d @4d,2 1g @4d,4 @b,3 @4o,2 m @b,5 c 17 1h @2o,2 -948mn m -948ts -d @8,3 k \
@8,2 1h @k,2 @b,1 m f 1f e @29,3 -1s @2,1 m @2k,7 @4l,4 1g @4l,2 @b,2 e @29,3 -g @29,7 @2k,a n 1f e @29,3 -2f @29,4 @4a,2 n @2k,8 @b,3 e @2k,6 @2c,5 @b,3 \
-2 @b,1 n @b,2 -e @b,1 n 5 1b 8 1c g d 1d @ve,2 -57 @uu,2 18 @cb,2 @uz,3 @gv,9 m d 1d @vh,2 -k @i,2 @5,2 @n,2 f z 1d @ti,1 @u1,3 @jt,5 g d 1e @16,2 -y \
@dh,2 @5,2 8 @gv,5 -i @e9,2 @hi,7 @1b,6 @e9,3 f @n,b 1c h d 1d @vw,2 -1r @p,2 @5,2 @2n,5 @1y,1 @xm,3 1d @vi,1 @w1,4 1d @1b,3 m @h,3 @w1,2 m @h,2 @y3,2 m \
h d 1e @10,2 -z @15,6 @1u,3 @35,2 @2h,9 @15,5 @h,2 @15,3 1e @15,4 8 1f g d 1g @3j,2 -2m @2w,2 @4z,3 @ha,7 @hx,4 @17,3 1g @3j,2 @hx,3 @3o,6 @n,2 @1u,3 \
@n,5 g @hx,a @hg,5 -95mlo n d 1h @10,2 -m @10,2 @k,1 8 @k,b 1f h d 1g 1a @k,1 -1v @3g,2 @5,2 @62,2 @1r,4 -j @2,1 n @2e,7 @k,1 -l @2,1 n z 1g @3j,1 @ks,2 \
@h,5 n h @28,3 -11 @1o,1 n @1o,5 n @1o,2 -e @1o,1 o d 1h @x,1 -n @h,7 o @h,5 1b 8 f 1c g @h7,3 -6l @ju,5 @hi,d g @hi,5 @h7,6 @hi,c g @h7,3 -2e @gk,2 \
@h7,5 @b,3 @1co,2 @b,6 g @h7,3 @vs,2 m 1e @a,1 -e @2,1 n @b,3 @n,3 @b,2 @n,3 f 1c h 16 1d @xf,1 -1r @2c,7 @b,3 -1 @xs,2 1d @xq,1 @b,3 h @2c,3 -h @2,1 n \
@2n,7 @l,1 @2n,2 @b,6 1c h @2c,3 -2g @2n,a @ji,3 @b,5 h @2n,8 @n,4 @k5,4 n @2y,5 8 f 1f g @ha,3 -2n @ha,5 @21,3 @hl,4 n @b,5 g 16 1h @5b,2 @ha,7 @b,3 -2 \
-95mst n 1h @l,1 -e -95mzy n 1f g 17 1g @1o,1 -2h @ju,6 @hl,3 @4o,3 n 1g @21,4 g @ha,3 -h @ha,6 o @b,2 @n,2 @hl,7 f 1f h @2c,3 -1v @2c,6 n @2n,8 -e @b,2 \
h @2c,3 -h @2c,4 -d @2c,2 @2n,5 o @2n,6 h @2c,3 -2j @2c,7 @b,3 @4o,3 @b,4 o h @2c,3 -i -95n73 o 1h @c,2 @2n,6 @b,1 n @b,3 -95ne8 o w 4 i @1wh,4 k 1i \
-5n8hd -ec @2,1 k @2nv,2 -5 @2o3,3 @b,2 4 @b,7 c k 10 @a,1 -9 @c,3 10 -5lu42 -5 @2,1 k 10 -5lub7 -c @2,1 k @h,3 -g @h,4 @u,2 @2,1 k 10 @x,1 @h,3 y e \
@1c,3 -1k @1n,a 5 @b,5 1i @c,2 @2,1 l e @19,3 -u @19,7 l @19,2 -d @2,1 @1q,6 l @1q,8 @h,2 l 7 11 c k 12 @i,1 -2d -5ltwx l l 12 @2r,4 12 @28,1 -d @2,1 l \
@h,3 -h 1j @i,2 @5,1 e @k,3 -j @2,1 l @k,4 k c k 13 1k @j,1 -u @2,1 e 1k -7d1gx 7 @2,1 d l 13 @m,1 -i -7d1o2 l 13 @o,2 -7d1v7 k k 13 @16,2 -h @n,2 1j \
@n,3 e @n,3 -j @n,6 l 11 e @1x,3 -1m 14 @3g,2 @1x,4 @2z,1 -j @3i,2 12 @31,2 @2h,4 15 @2i,2 @i,2 @5,2 7 @n,b @4n,4 13 14 @1v,1 -v @j,2 14 @1x,f k 13 @1b,6 \
-7eg1d 7 @2,1 @n,3 @1b,2 @n,1 m @n,2 -e @n,1 m x 7 j y @2v2,3 -64 -5luph @2u3,4 1i @2px,2 @8,1 k c m 10 -5luic -e @2,1 k 10 @a,1 -d @2,1 l @b,3 -1 @2,1 l \
@b,4 k y c n -5luwm -29 1i @2vo,2 @2,1 l n 1i @9,1 -1 @2,1 l @b,2 -e @b,2 c n 10 @a,1 -e @2,1 k 10 @a,1 -d @n,3 @b,2 @n,3 @b,2 @n,3 j y e m 1i @27,1 -1k \
@29,4 -d @2,1 k @b,3 0 @b,6 l e m 10 @a,1 -f @2,1 l 10 @c,2 @2k,4 @9,1 -1 @b,5 @n,2 y e n 1i -5n9h2 -2b @2r6,2 1i @2r6,2 @1p,1 k @b,3 @2sq,2 k @b,3 \
@2r6,2 e @2c,3 -f @2c,4 @2n,5 @l,1 @2n,5 @b,3 7 j 11 c m 12 @48,1 -2d @4l,2 12 @4l,5 @b,2 @4l,3 @b,5 c m 13 @a,1 -f -7d22c l 13 @c,2 -7d29h l @b,3 -1 \
@b,7 11 c n 12 @1o,1 -2b @1q,2 12 @4d,4 @b,3 @21,3 @b,2 @21,3 c n 13 @5b,2 -7d2gm l 13 @n,2 -7bo3b l @b,3 0 @b,5 -7d2nr m j 11 e @2c,3 -1n @2c,7 m 12 \
@4o,2 @b,7 e @2n,g m @b,2 -e @b,1 m 11 e @2c,3 -2d @2c,7 @2n,5 m @2y,4 m e @2c,3 -f @2c,4 -d @2c,1 @2n,4 -1 @b,1 m @2n,5 i @21e,4 k 1i -5on1t -4u @gd,3 \
1i @gd,4 @gv,2 @c8,3 @h,3 -h @2ps,3 1i @2pt,2 @h,7 g @gv,3 @co,2 @hc,b l k 10 @x,1 @j2,6 -4 @h,4 -e @2,1 m y h @1i,3 -1n @1i,6 @2,1 l 1i -5ong3 -d @2,1 \
@1z,b @h,6 m h @1i,3 -w @i,3 10 @2h,4 @1z,8 @z,2 m @h,4 @z,2 10 @z,2 @h,2 8 11 g k 12 18 @2i,1 -2h @f2,2 @5,2 @gd,d m k 12 19 @g,1 -i @2,1 f @5,2 @h0,e g \
k 13 @16,2 -w @o,2 18 @gd,8 -7eg8i l 13 @o,2 -7egfn m k 13 @1b,4 e 19 @l,1 8 @n,7 m @n,2 -e @n,2 11 h k 12 1a @n,1 -1p @p,2 @5,2 @20,2 f @20,b k 12 1l \
@3v,3 f 1l @n,2 @5,1 @2n,6 m @n,2 @5z,3 h k 13 @16,2 -x @16,2 1a @2n,3 f @20,3 -k @20,6 n k 13 @16,2 -j @n,2 1l @2n,e n x 8 j y g @h1,3 -6d @h1,7 @b,3 \
@gp,3 @b,5 g @hc,9 @n,3 @hc,b g @hc,5 @h1,6 @hc,5 @hn,3 @38i,3 g @h1,3 -f @2,1 m 10 @c,4 @b,3 @n,3 @b,2 @y,3 j y h m 1i -5onn8 -1m @2c,4 -e @2,1 m @b,3 \
-1 @2,1 m 1i -5onud @b,2 l h @2n,e @km,2 m @b,2 @y,3 y h @2c,3 -2e @jz,5 @2n,a @b,3 h @2n,5 @2c,6 @2n,5 @2y,5 m 8 j 11 g @h1,3 -2i @1q,2 12 @2o,5 @hc,3 \
@2c,2 @b,2 @2c,2 m g m 13 @a,1 -g @h1,7 @b,3 -1 -7egms m 13 19 @ho,2 @o,1 e @e,1 @c2,3 n 12 @1r,1 -2f @h4,6 @hf,3 @24,4 12 @24,2 19 @hg,2 @2,1 e g n 13 \
18 @p,1 -u @2,1 f @ha,1 7 @8,2 @u,3 f @hd,1 7 n 13 19 @kc,2 @h,2 19 @i,2 @2,1 f @b,2 @i,1 -t @k,2 19 @l,2 @2,1 f j 11 h @30,3 -24 @3b,c @b,3 @3b,3 h \
@3b,4 @30,3 1a @o,3 f 1a @31,2 -7egtx f m 13 1l @i,2 @2,1 f @k,1 7 @8,2 @k,4 1l @i,1 @k,3 11 h @3c,3 -2w @3c,5 1a @3c,2 @5,1 f @e,3 -f 1l @f,2 @2,1 f \
@h,2 -t 1l @5y,2 @2,1 g h n 13 1a @3a,1 -w @g,2 1a @3a,1 8 @3c,3 @10,2 @3c,3 1a @3c,3 @4g,3 @13,2 -g @n,2 1l -7eh12 7 @2,1 g @b,2 @14,1 -u @1n,2 1l @l,1 \
8 -7eh87 f 4 i @28h,4 k 1d @105,2 -72 @105,2 @2,1 8 l 1d @wy,1 -5 @xn,2 1d @wy,1 @xn,4 1d @102,2 -i @y5,2 @107,4 f @n,3 -k @xn,2 @n,5 c k 1e @g,1 -v @2,1 \
l l 1e @15,3 m 1e @g,1 -e -7bnar m k 1e @15,5 @14,2 @k,8 @12,2 m 1c e k 1d @zw,2 -1q @m,2 @5,2 8 @5,2 @1r,3 @101,3 @1r,4 m k 1d 15 @19,2 @g9,2 @5,2 @2e,e \
e k 1e @16,2 -w @j,2 @11c,4 f @20,3 @o,3 @2k,3 @2,1 n k 1e @16,2 -j @i,2 @1b,6 @n,7 @1y,3 7 1f c k 1g @i,1 -2i @2,1 m l 1g -7bn3m -5 @2,1 m 1g @3p,1 \
@3r,4 @h,2 @16,2 @h,3 @3o,2 @h,1 n @h,5 c k 1h -7bmwh -w -92ugh m l -92unm -5 -92uur 8 k 1h @r,1 3 -9490x n @b,4 9 1f e @16,3 -16 @16,6 @2,1 n 1g @2u,5 \
1g @2p,2 -k @2p,2 @73,3 @k,9 m e @1f,3 -x @1f,3 1h @i,2 @1i,1 n 1h @26,1 -f @1l,1 n @h,3 -j @h,6 -94982 n 1h @z,2 @h,2 1b 7 j 1c c m 1d @ff,1 -6k @fh,2 \
1d @c0,1 -e -7bnp1 m @b,3 @zg,3 @b,2 @x4,3 c m 1e -7bnhw -f @2,1 m 1e @l,1 @n,4 1e @n,2 @b,7 1c c n 1d -7bnw6 -2e @2,1 m 1d @ze,1 @zg,2 m n 1d @bl,1 -2 \
@b,7 c n 1e @a,1 -f @c,2 1e @c,3 n @b,3 @n,3 @b,5 j 1c e @2c,3 -1q @2n,5 @i4,3 @2n,4 @b,6 e @2c,3 @103,2 m 1e @n,5 @2n,3 @2,1 n @b,2 -f @2,1 n 1c e @2c,3 \
-2g @z5,2 1d @d6,1 @z5,3 @b,3 @zg,3 @b,4 n e n 1e @a,1 -g @2c,1 n @2c,2 -f @2n,4 @n,3 n 1e @l,1 @b,3 7 j 1f c m @4a,1 -2j @47,1 8 m 1g @6,1 l @2,1 n 1g \
@4i,4 c m -92v1w -f -92v91 8 @5,2 l @5,1 9 1f c n @1g,1 -1u @12,1 8 n 1g @6,1 l @1o,2 @1n,2 c n -92vg6 8 -92vnb 8 @5,2 l @5,1 9 j 1f e m 1g @38,1 -16 \
@1f,6 n @b,3 -2 @3l,2 1g @76,3 n e @1l,2 -g @1l,2 m 1h @27,2 @8,1 o @8,1 -f 1f e @1o,3 -1w @1o,2 1g @5z,5 @b,2 @5z,2 o @b,2 @3c,3 e @1x,2 -f @22,4 m \
@22,2 i @26q,4 k 1d @yb,2 -4n @vo,2 @yg,4 @es,3 @v4,1 @es,7 @ff,3 @yb,2 -j @i,2 @5,2 @n,6 @vt,3 1d @vr,1 @bd,3 g k 1e 18 @be,2 @by,2 @5,2 @es,6 @1g4,3 \
@ff,7 @1b,6 @n,2 @1b,3 @ff,4 n @n,5 1c h k 1d @yb,2 -1s @k,2 @yg,6 @2n,3 @2,1 n @20,3 @yg,3 1d @yb,2 @1c,3 @5,2 @n,2 g @n,5 @2n,4 @n,2 h k 1e @16,2 -y \
@1b,6 g l 1e @1b,4 1e @m,1 -f @20,1 o k 1e @16,2 -k @i,2 @1b,6 @n,2 -l @2,1 o @n,3 @2,1 o 8 1f g k 1g @3v,2 -2o @fy,e @gi,3 @3s,2 @gi,3 @5,2 @la,2 f @n,3 \
@3x,3 @n,5 g @g4,3 -y @g4,7 o @g4,2 -f -949f7 o @h,3 -l @h,1 o @h,b 1f h k 1g @3g,2 -1v @3l,3 @1o,e o k 1g @3g,2 -l @3g,2 @13b,2 l 1g @3g,1 @2v,2 o @k,2 \
@45,3 h @1r,3 -10 @1r,a -e @28,4 @11,2 @h,7 p @28,5 1b 8 j 1c g @fv,3 -6v @fv,6 n @g6,a n g @fv,3 @yx,3 @g6,4 n @g6,a o 1c g @fv,3 -2i @g6,c n @g6,5 g \
@g6,4 @fv,5 @c,2 @g6,8 @n,3 j 1c h m 1d @x0,1 -1s @xm,2 1d @wu,1 @2n,5 @9,1 @10x,2 n @b,3 @2,1 n h @2c,3 -h @2,1 o @2c,5 m 1e @l,1 @f8,2 @b,6 1c h @2c,3 \
-2k @2c,4 @20,4 1d @we,1 @20,2 o 1d @wb,2 @c,2 g @x2,2 h @2q,8 @2f,3 @2q,5 o @31,4 o 8 j 1f g @h1,3 -2p @1t,2 @h1,2 @24,4 @hc,4 @b,6 g m 1h @2r,2 -949mc \
o 1h @c,2 @ha,1 o @b,3 -2 @b,5 -949th p 1f g n 1g @1o,1 -2m @21,2 1g @21,2 @hl,4 @21,4 @b,2 @32,3 g n 1h @hv,1 -g @hj,1 o @hj,1 -f n 1h @t,2 @8,2 1h \
@i5,2 @b,1 o j 1f h @29,3 -1w @2k,a @7b,2 @b,6 h @2k,9 @29,2 @2k,5 p @2k,6 h @29,3 -2p @29,6 o @2k,a p h @2c,3 -h -94a0m o 1h @c,2 -94a7r p @b,3 -2 @b,1 \
p @8,1 -f 2 w p 5 x q y @4k2,3 -bl @3om,6 h r @3om,7 -5q0ff -4 -5q0mk 9 @h,2 2 @8,2 i @8,2 y @4kh,3 -13 @4ky,6 i s @l,2 -5 @l,5 @t,8 q 11 r @3mq,3 -20 \
@1f,3 12 @3pr,2 @3n7,b @h,6 @2,1 m 12 @z,1 @3n7,2 m r d 13 @g,1 @2q3,2 @3mn,b m @h,3 -k -7h7sa @h,6 m @3p6,4 m 11 s @1i,3 -1r @2,1 m @3rp,3 @1f,2 9 @2,1 \
@1w,6 @e,3 @3s,2 a s @19,3 -f @19,1 m z 13 @r,2 -7h7zf m 13 @28,2 @19,1 n @h,3 -l @h,1 n @h,3 -4 @h,1 n @h,3 -7h86k m x q f y @4o5,2 -6e @4nl,2 r @3n7,2 \
d -5omge 9 @5,2 k -5q10u 9 y r 17 -5q17z -1q @3n1,3 @5,1 k",
  "-5q1f4 9 r @3mq,3 4 @2,1 m @3mq,5 @3ni,2 -1 @8,2 9 @3ia,2 f y @4oz,2 -1p @2,1 t s @1e,3 @19,2 @5,2 l @1e,3 s @19,2 -1s @19,2 @5,2 l @5,1 8 @b,3 5 10 \
@c,2 @1b,3 @8,1 0 @7,2 q f 11 r @3l8,3 -20 @3l8,7 @3lj,5 m @b,5 r @3l8,3 -h @3l8,7 @3lj,5 n @3lj,6 r @3l8,3 -2f @36,2 @3l8,4 @3lj,4 0 @3lj,7 r @3lj,4 \
@3l8,4 -e -7fueo n @3lj,9 @b,1 m f 11 s 16 12 @3n,1 -1r @3p,2 12 @3q,1 @3o6,2 @2n,3 @9,1 -1 @2,1 m @b,2 -d @2,1 m s @2n,d @n,2 @2n,8 s @2c,3 -2g @2n,4 -e \
@2,1 n @b,2 @4j,1 @3o6,2 @2y,5 m s @2c,3 -h @2c,1 n @2n,a @b,6 5 x t y u @cg,2 -58 -5rezw i @4x7,4 i @b,3 -5 @cr,2 @b,5 y v @7,2 -v @n,6 j @b,3 -6 @6,2 \
@b,5 t 11 u @ap,3 -1v @b3,5 @do,3 12 @k,1 @433,2 @b,5 a u @b0,7 @ag,1 -3 @ag,2 a @ag,2 @cn,5 @e,4 @b,1 a 11 @1r,3 -17 z -5rezv j @n,2 @8,2 2 @1u,1 k v d \
13 @26,2 @bo,3 @r,4 d -7imcq 2 z -7imjv k @8,2 x t f y u @aa,1 -62 -5rfe6 u u @ac,7 m @ac,3 @4xt,2 -1u @2,1 v u @9y,2 d @ah,4 m @5,2 f y v @x,1 -15 @2,1 v \
@5,2 d @2,1 w y @4y8,2 -1m @2,1 v v @o,2 e @o,2 @8,1 n t f 11 @1l,3 -1w @7s,2 9 @2,1 n @8,2 -1 @5,1 a u @7m,3 4 -7h8dp n 13 @89,2 -7h8ku n 16 @8,1 -1 @8,2 \
9 @8,1 o 11 u @7j,3 -2j @21,2 12 @1e,1 -d @2,1 n @1l,2 -1 @8,2 9 @8,2 u 17 13 @a,1 -i @7g,4 @a3,2 @7r,3 @l,2 -7h8rz n 13 @v,2 @b,2 f 11 v @20,2 -1u @3t,3 \
-5rfe5 @3t,2 a v @1u,2 5 @1r,1 a @5,2 m @5,2 11 @36,3 -1x @3z,4 n @5,1 a v @1c,3 4 @1c,1 o @1c,2 -e -7h8z4 o 17 @8,1 -1 @5,1 a p 5 1b q 1c r @3an,3 -6o \
@3an,5 -4 @3an,4 @k1,4 1d @6l,1 @36e,2 @3b4,6 n @3b4,5 r @3ah,3 -10 @3ah,c n @h,3 @z,4 @h,4 n @h,5 1c s @1i,3 -1v @85,3 @3cm,9 n @1z,4 @9d,3 1d @8n,2 \
@ka,2 @h,5 s @1i,3 -12 @38v,3 @1i,a d 1e @x,1 -m @1g,3 @h,4 o @h,2 -e @2,1 o q 1f r @39w,3 -2t @39w,5 @11,3 1g @11,2 @39w,2 @h,3 -m @h,b @1i,2 r @39w,3 \
-12 -970ru @39w,c @3ad,4 @h,1 o z 1h @z,2 -970yz o 1h @20,2 @h,2 1f s @1i,3 -1y @1i,7 o @1i,2 @2j,3 @1z,7 @g,2 @b,1 b s @1c,3 -g @1c,3 @19,1 -3 -97164 a \
@b,3 1 @b,1 p @b,5 1b q f 1c r @38w,3 -68 @38w,5 @it,3 @397,8 @2,1 n r @38w,3 @jg,3 1e @39j,3 n @397,4 @jg,2 @b,3 @n,2 1c r 17 1d @b0,1 -2i @b2,2 1d @ap,1 \
@33w,4 @b,2 -2 @b,4 @b2,3 r @38w,3 -i @38w,4 @397,2 @3bu,3 @n,2 @b,1 o @397,5 f 1c s @2c,3 -1u @2c,7 @2n,5 n @b,2 -e @2,1 o s @2c,3 -j @2,1 o @2c,2 @c,3 \
@2n,5 @b,6 1c s @2c,3 -2l @2,1 o @2n,3 @dp,3 @b,2 @lg,3 @b,4 o s @2c,3 @ec,2 o 1e @n,5 @b,2 @n,2 @b,5 o q f 1f r @38w,3 -2u @2,1 o @38w,4 o @b,2 @4o,4 1g \
@4z,4 r @38w,3 -i @38w,6 o @397,a p 1f r @38w,3 -2m @38w,7 @3bu,5 o @b,5 r @397,9 @38w,2 @b,3 -1 @b,7 f 1f s @2c,3 -1y @2c,5 @4o,3 @2n,4 o @b,2 @5b,5 \
-971d9 -i @29,2 a @29,2 @8,2 -2 -971ke a 1f s 17 1g @42,1 -1z @23,4 -f @2,1 p @b,3 @7p,2 p 1g @4d,1 @b,3 s @23,3 -j @23,1 p @20,1 -e 17 -971rj n @5,1 a 5 \
1b t 1c u @f7,3 -52 @nt,5 1d @nm,1 9 @2,1 o @e,3 @em,4 @o7,4 u @ey,3 @po,2 @c,4 @ev,2 a @cc,3 @fc,4 o @q,5 1c v @13,3 -1a @d,7 d 1d @pb,2 @1e,6 b v @10,3 \
-h @n,6 b d @8,1 2 @8,2 l @8,2 t 1f u d 1g @c,1 -2b @dd,1 o @dy,4 a @b,3 @19,2 @x,4 @e9,2 u @dy,3 -h @dy,6 b d 1h @l,1 @e9,7 b 1f v @10,3 -1d @2,1 p @2k,6 \
@1a,2 -7h7zg m v d -98fca -6 @r,2 m @12,3 @8,1 1 -98fjg n 1b t f 1c u 16 1d @ns,1 -6b @6w,2 @c7,5 @o2,2 -2 1d @o3,2 @8,2 u @cf,a p @k,3 @5,1 a 1c u @by,3 \
-1y @by,7 @c9,5 @ck,5 o u @by,3 -j @7j,2 @by,5 17 @m,2 @8,2 a @2,1 p f 1c @q7,3 -1z @q7,4 n @5,1 b @b,3 4 @6,2 @b,5 1c v @pw,2 -21 1d @px,2 @y,2 @q4,5 v \
@1c,2 5 @b,1 b @b,2 o @b,2 t f 1f u 16 @33,1 -2b @2v,2 @5,2 n @5,1 b u @ad,2 5 @ad,1 b @5,2 o @5,2 1f u @11,2 -23 @11,3 @3d,2 @5,2 u @9y,2 6 -971yo a @5,2 \
o @5,1 b f 1f v @16,2 -1d @16,2 @2f,2 o @2q,4 @1b,3 c -971da o 1f @29,3 -1t @18,4 o @5,2 v @18,4 b -971rk p w p i @1fn,4 @31e,3 -eu @31e,d @31v,b m @h,2 \
-e @h,2 r @31e,3 -x @31e,7 m @31e,2 @i,3 @31v,5 @32c,5 @h,4 @1g,3 y s k 1i -5q1m9 -1p @2,1 m @5v4,3 @1f,2 8 @1w,4 @c,1 -h @2,1 l @5pp,2 -4 @e,5 s @1c,3 -y \
@1t,a @2s,4 10 @u,1 -i @h,5 -4 @2a,6 n q 11 r k 12 1m @j,1 -2n @30e,2 @5,2 @30e,2 f l 12 @o,1 -k @q,2 12 @34e,3 m k 12 1n @g,1 @18,2 f @5,2 @n,8 n @n,2 \
@45,5 13 @16,2 @2d,2 f 1m @30e,3 @311,e @1b,6 -7fult 7 @2,1 g l 13 @19,1 @21a,2 n @n,5 11 s k 12 @m,1 -1s 1o @3,1 n @2k,b @3r,3 @k,2 -i 1p @3s,2 @2,1 g \
@2h,a n s k 13 @13,2 -10 @j,2 1o @1u,8 -7fusy n 13 @o,2 -7fv03 @2h,3 @16,2 -j @n,2 1p @n,7 -k @n,7 x q j y r @30k,3 -6o @30k,5 @2,1 @30v,4 0 @602,2 @b,2 \
-d @2,1 l r m 10 @a,1 -g @n,2 10 @317,3 m @b,3 @n,2 @b,4 @2,1 n y r n 1i -5oo1i -2g @5yp,2 1i @5yp,2 @2tz,2 @b,3 @5z0,3 @b,3 @5ve,2 r @30k,3 @2tk,2 @30k,6 \
n 10 @n,2 @b,7 j y s @2c,3 -1p @2n,4 @2c,2 @33i,6 n @2y,5 s @2c,3 -h @c,2 @2c,4 @2n,6 @b,3 -f @2n,3 s @2c,3 -2h @2c,7 @2n,a n s @2c,3 -h @2,1 n 10 @a,1 -f \
@c,2 @2n,4 @b,7 q j 11 r @2zw,3 -2n @2,1 n @307,7 @21,2 @30i,6 n r m 13 1m @b,1 -h @2zq,3 8 @8,2 @g,3 f @2zp,2 @33o,5 n 13 1n @e,6 11 r @2zn,3 -2j 1m \
@2zn,3 g @2zn,2 -u 1m @3,1 n @304,5 @5e,2 n @30i,3 1n @e,4 r n 13 @u,2 @301,2 g 1m @2ze,5 @x,2 @2ze,3 1m -7eh87 @2ze,2 g @1u,3 @l,1 -h @n,2 1n @l,1 8 @2,1 \
f @b,2 @n,3 g 1n @l,1 7 @n,2 j 11 s @3i,3 -28 @5j,2 12 @86,4 @b,3 @6h,2 o @b,2 @5u,3 s m 13 @6h,2 @3c,3 1o @3c,3 g @3q,4 @q,2 -7fv78 o 13 @q,2 @b,1 o 11 s \
n 12 @5k,1 -2m @23,1 o @36,2 -f 1o @36,3 g @e,3 -g @60,2 12 @6n,2 1p @e,4 s @1f,3 @s,1 -x @2x,2 1o @3k,3 h @b,2 @h,1 -v @j,2 1o @2x,3 h n 13 1p @3k,4 \
@3j,2 @8,2 @1k,2 @k,2 @43,2 i @1nq,4 @j7,3 -5b @jl,3 @j7,1 -5 @68w,3 @b,2 4 @b,4 -4 @b,1 8 u @iy,3 -c @c,3 10 @d,2 @iy,7 @jf,4 @2,1 n @h,3 -5 @2,1 n 10 \
@x,1 @h,3 y v @6a8,2 -1s @19,2 i @1k,3 -5rg6p 5 @8,5 v @10,3 -e @10,3 @1g,2 @x,2 9 @2,1 @1e,4 -j @2,1 o @2i,5 t 11 u k 12 @c,1 -25 1q @i0,3 @hg,4 -l @hg,7 \
@k,3 @y,4 @h,2 @m8,2 @h,5 o u k 13 @10,2 -11 @10,2 1q @ha,3 h @hx,a o k 13 1r @l,1 -k @n,2 1r @l,1 8 @ik,7 o @n,5 11 v @1u,3 -1v @36,3 12 @46,3 o 12 @46,3 \
o @h,3 -k @2b,4 @h,7 @2,1 o v k 13 @g,1 -12 -7h969 o @1i,3 -5 @1i,1 p @1i,2 -f @25,4 @z,2 @h,1 p l 13 @z,2 @h,6 p x t j y u m 1i -5q27o -72 @jw,6 n m @a,1 \
0 1i -5q2et 9 @gu,2 u @h6,a n @h6,a o y u @gv,3 -2k @gv,7 @h6,5 n @b,5 u @gv,3 -i @gv,4 @n,4 @h6,4 o @h6,4 o j y v @29,2 -1s @28,1 8 @5,2 o @5,2 v m 10 \
@7,1 6 @2,1 n 10 @a,1 @2b,5 @2w,2 @k,2 @b,2 -f @2,1 o y v n 1i -5q2ly -2m @2,1 n 1i -5q2t3 @1o,4 @8,1 0 @8,2 9 @2,1 o v @28,8 @1x,3 n 10 @l,1 1 @28,3 @l,1 \
@b,3 t j 11 u @fa,3 -2u @fl,6 o @fl,a o u @f7,3 -i @f7,5 -7fved o @b,3 0 @b,6 p 11 u @f4,3 -2o @1q,2 @f4,2 @21,4 @b,2 -1 @b,7 u n 13 @m2,2 -7fvli o 13 1q \
@em,6 @e,3 0 @e,3 @q,2 -7fvsn p j 11 v @2f,3 -1w @2f,7 m 12 @4o,2 @b,1 p @b,5 v @2f,3 -j @2f,1 p @2f,5 @i8,5 @b,6 11 v @2f,3 -2r @2,1 p @2q,8 @6z,2 @b,3 \
-g @2,1 p v @2c,3 -j @2c,1 p @2c,5 @2n,5 @b,3 -g @b,1 q p i @1w2,4 k 1d @xw,2 -7j @xw,2 @y1,6 @30m,c 1n @30m,2 @di,1 f @5,2 @n,2 @30m,4 @2zb,3 @n,2 @2zb,3 \
r k 1e @16,2 -10 @j,2 @5,2 @2zz,b @1b,4 1e @16,2 @30m,3 @1b,6 @30m,9 p 1c s k 1d @y2,2 -1w @fi,2 @5,2 @fn,2 @2n,3 @dm,1 @2n,7 o k 1d @y2,2 -k @n,2 @5,2 \
@ga,4 @n,2 @ga,3 1d @e9,1 @2n,3 s k 1e 1o @1t,1 -11 @1v,2 @5,2 @20,8 p @32m,5 k 1e @1b,5 @1a,2 @k,3 -5 @k,7 q 1f r k 1g @3s,2 -2u @30b,8 @37,2 1g @37,4 k \
1g @30u,3 o @h,5 p @h,5 r @30b,3 -12 -95nld o l 1h @g,1 -4 @32j,6 p @30s,4 @h,6 -95nsi p 1h @x,1 -g @h,1 q 1f s @1i,3 -20 @2,1 p @1i,b @h,3 -m @h,7 q @h,2 \
-g @2,1 q s @1i,3 -13 @1i,1 p l @1f,1 -5 -95nzn a @b,3 4 @b,6 b 1b q j 1c r @2zh,3 -6k @2zh,7 @2zs,5 o @b,2 @tb,3 r @2zh,3 @u1,2 o 1e @c,4 @b,3 @n,3 @b,5 \
1c r @2zh,3 -2m @2,1 n 1d 1m @2tv,2 @vr,2 @dt,3 @2zv,3 @2,1 o 1d @9,1 @d,2 o r n 1e @a,1 -h @2zh,7 @b,3 @n,2 p 1e @l,1 -g @2v7,2 j 1c s @2f,3 -1w @2f,7 \
@b,3 0 @b,7 s @2f,3 -i @2,1 p @2q,a @b,5 @ae,3 @2c,3 -2q @1p,2 @2c,2 -g @2,1 p @2n,5 @b,6 s @2c,3 -i @2c,5 @n,3 @2n,4 q @b,5 q j 1f r m 1g @1o,1 -2v \
@2zk,6 p @b,3 -2 @21,2 1g @21,2 @b,2 r @2zk,3 -i @2zk,7 @2zv,5 q @b,2 -g @b,1 @ah,3 @2zk,3 -2s @2,1 p @2zk,5 @b,3 -2 @2,1 q @b,2 @4o,3 r @2zk,3 -i -94a0m \
q -94a7r -g n @300,2 @5,1 a j 1f s @23,3 -1a @23,4 -g @2,1 q @2e,5 q @b,5 s m -95o6s -j -95odx a @5,2 p @5,2 1f s n 1g @3q,1 -24 @3s,2 1g @6f,4 @b,3 @43,3 \
@b,3 @2,1 q s @1u,2 -j @1u,2 n -95ol2 @31o,2 b i @1x8,4 k 1d @wb,2 -57 @e8,5 @fg,2 @tr,3 @fg,3 @u8,3 1d @er,3 o @h,3 -4 @fx,5 @u8,2 u k 1e @g,1 -13 @2,1 p \
l 1e @z,4 1e @gf,3 p @h,3 -l @h,7 q @h,2 -g @2,1 q 1c v @1i,3 -20 @j,3 @1z,9 p k 1d @w5,1 @10,4 @1z,4 @h,6 v @1i,3 -14 @2,1 q l @y,2 @1f,2 a @1f,2 @e,3 -m \
@e,5 @d,2 t 1f u k 1g @c,1 -2c @1a,3 @ev,2 -4 @fc,6 q @h,3 -n @v,5 @b,1 b u @ev,3 -f @ev,1 q @ev,5 k 1h @l,1 3 @b,1 r @b,5 1f v @10,3 -1e @10,4 -4 @1v,2 \
@b,3 4 @2,1 r @26,4 b v @10,3 -g -9725t r l -972cy @1b,4 @8,1 4 -972cz m 1b t j 1c u m 1d @r1,1 -6p @r3,2 1d @r1,1 @cn,3 @b,3 @re,3 @b,3 @re,2 u @da,3 -j \
@da,7 m 1e @n,2 @96,2 @b,2 @96,3 1c u @da,3 -2t @da,4 @fx,2 @dl,3 @rc,1 @8v,3 @dl,5 u @dl,a q @dl,a @iy,3 v @2c,3 -20 @2c,7 @b,3 @wr,2 q @b,2 -g @2,1 q v \
@2c,3 -k @c,2 1e @c,3 r m @2m,2 @5,1 a 1c v @26,3 -25 @tk,2 1d @ti,1 @tv,4 @b,2 @tv,2 q @b,2 @tv,3 v n 1e @a,1 -j @26,7 n @m,2 1e @i,1 a @8,1 r t j 1f u \
@da,3 -34 @da,7 m @hz,2 @5,1 a u @da,2 7 @da,1 b @df,4 b 1f u @d4,3 -27 @d4,6 r n @3w,2 @5,1 a u @d4,2 7 -95os7 b @5,2 q @5,1 @f8,3 v @34,2 -1d @1c,2 @5,2 \
q @39,1 b v @1h,5 -95o6t r 1f v @13,2 -1z @13,2 @5,2 r @5,1 b v @18,5 -95ol3 r"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block101
