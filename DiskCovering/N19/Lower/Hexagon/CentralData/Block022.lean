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

/-! Deterministic central-range partition subtree with 2305 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block022
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (5 / 16), (117857142857 / 200000000000)], ![(1109 / 1280), (11 / 32), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨7050, "19 2 1x7stch5 36ujjmkg 0 8df 9vk 1 l 1s 2 y821pkh 1lf9rta8 0 gk7 jr4 1 15 3k 0 wxr 13i8 1 29 74 2 r83w6l5 19xtf1ts 0 d4z fsw 2 7l0rnr7l \
cre66i9s 0 1u25 270g 1 2b 74 0 6nt 7wg 0 1uff @9,2 4h e8 1 4j e8 0 1usp @9,2 4l e8 1 4n e8 2 3tnwwrm3 6dp3394w 2 7mk53lvz @x,1 2 1j7wiaih 2jvmu3nk 1 17 \
3k 1 2d 74 1 2f 74 1 4p e8 1 4r e8 1 4t e8 1 4v e8 0 gxh jr4 0 xob 13i8 0 1v5z 270g 2 7jhe7wj7 @1x,2 2p9 35s 0 y1l @c,2 1vwj 270g 0 1w9t @f,2 7rxy539b \
@1f,2 7qekp8kx @3,2 rrhlj4h @2o,1 2 ywa6e8n @36,1 2 1kanwzl5 @1o,1 2 3wctfiar @1x,2 1yk92pth @3o,2 1 2 3 4 5 6 7 8 9 -lp99v 18g @2,1 d a -lp9o4 c -lp9v9 \
d @b,3 -p @2,1 e @b,5 7 8 b @a,1 -q @n,4 d @c,1 c @b,3 -o @b,6 d 6 c 8 9 -lqnub -1g @2,1 @10,6 @b,3 -p @b,7 c 8 b @a,1 -q @2,1 @10,6 @b,3 @n,2 @b,6 5 d 7 \
8 e -nggtv -1j f @3,1 d @2,1 7 a -ngh84 6 -nghf9 d 8 e g @a,1 -p @c,2 @5,2 6 @h,7 7 8 h @u,2 -q @d,2 @5,2 @i,8 8 h @z,f d c 8 e i @c,1 -1g -nhveb 7 @5,2 \
6 @5,2 @j,4 e 8 e j @a,1 -q @c,2 @5,2 @h,5 7 @10,2 c 8 h @u,2 -r @z,d h @z,c 6 h @i,2 @12,2 4 5 k 6 7 l -lpa2e -3f -lpa9j c @5,2 2 @5,1 d @b,3 -1 @6,2 \
@5,2 1 @5,2 6 7 m -lnvw8 -s -lnw3d d m -lpago 1 @5,2 7 m b @c,1 0 @2,1 e b @a,1 -1 @2,1 e m b @i,1 -d @2,1 @b,6 k 6 @1i,3 -1t @1c,7 @b,3 0 @1n,8 c @1i,2 \
-s -lpant @1n,4 @5,2 c @1c,3 0 @2,1 d b @a,1 0 @h,3 @b,2 -c @1n,3 @9,1 -1 @2,1 e 5 k d 7 l -nghme -1x e -nghtj d @2,1 e @8,2 -d @8,2 @a,3 7 l h @a,1 -e \
@2,1 e h @a,1 0 @c,2 @b,3 -c @2,1 d @b,4 e d 7 m e -nf3g8 -17 @2,1 e e -nf3nd -1 @2,1 e m e -ngi0o -c @2,1 d @b,2 0 @b,2 7 m h @l,1 -e @n,2 h @n,5 h @l,1 \
-d @2,1 @b,6 k d c @29,2 -1u @2h,6 e @2i,2 @28,2 @b,2 -1 @b,2 c @2k,8 @c,3 @b,3 @n,3 @2v,5 d c @29,3 -16 @1m,2 e -ngi7t -1 @2,1 @2k,8 @9,1 0 @b,2 c @29,3 \
-e @c,2 h @c,4 @2k,7 @y,4 3 4 n 6 o @dg,3 -4s @ct,3 -lqo8k @d4,4 @dr,4 @b,4 -lqofp d o @dg,3 -r @n,8 @dr,6 @n,3 e 6 p @f2,5 @10,6 @1b,8 e @b,2 p @10,3 -s \
@c,7 @1b,b n d o 8 e q @bj,1 -1l @bl,2 @5,2 7 @bq,3 -nhvsk @f5,5 r @c7,3 8 @5,2 @c7,4 @h,2 -nhvzp e o 8 h @u,2 -s @z,4 @i,5 7 @cp,2 d @d9,4 @x,2 -14 @f,2 \
@12,4 8 @12,3 h @13,2 @2,1 d d p 8 e s @f,1 -1u @m,2 @5,2 @16,6 @j,2 8 e t @ec,4 @5,2 @13,6 @12,2 p 8 h @u,2 -t @d,2 @z,8 @1l,2 d @l,2 8 h @x,2 @25,3 \
@12,4 @1j,5 e 4 n k 6 o @d8,2 -33 @dd,7 @b,3 @fb,2 e @do,6 o @do,8 9 @6,2 @d4,2 o @dg,3 -e @dr,6 @fe,8 @dr,4 k 6 p l -lqomu -1u @1f,3 @5,1 1 -lqotz d \
@b,3 @1q,4 @b,2 b @c,2 @2,1 e 6 p @1o,2 -16 @1o,4 @1w,3 -c @8,2 e @8,2 p @1w,5 @1l,6 @fn,5 @27,6 n k d o @cy,3 -1z @cy,4 @f6,4 @b,2 @f6,2 @d9,6 o @d9,5 \
@fi,6 @d9,c o @d9,m o @d9,j @b,3 k d p l e -nhw6u -1w @2,1 @2n,5 e l @8,1 -d e -nhwdz @2,2 @k,3 h @a,1 -e @2,1 @2k,8 @l,2 @v,2 h @l,1 0 @p,2 d p @29,3 \
-17 @2k,4 @1x,4 @b,2 @1x,3 @b,4 @n,3 @2k,4 @29,5 d @b,3 @37,2 @ft,6 2 3 u 5 v 7 8 w @r8,2 -52 x -nggtu 7 -ngh0z e f @6,2 -7 @6,1 d @5,2 -6 @5,2 a w @p7,1 \
-7 @2,1 e w @ci,1 -1 @ck,3 w g @j,2 -14 @u,2 @t,4 e @b,3 @z,g 0 @t9,4 y @1o,3 -15 @10,7 @1z,c y @10,4 y @10,3 e 8 y @1o,3 @z,8 @1z,a e @z,3 -8 @z,7 v c 8 \
w i @l,2 -1w @11,3 -nhvea @11,3 @b,3 @11,4 @b,1 @11,4 @30,2 @11,3 @30,4 e 8 w j @j,2 @3z,2 @o,4 -nhvlf d @b,3 @15,3 @5,3 @b,1 @z,4 @2z,2 d @z,5 c 8 y \
@1o,3 -16 @1z,c @b,6 @3z,5 d @3z,7 @1z,n @4y,9 d 5 z 7 8 10 @5p,3 -1y @60,9 -p7odu -7 -p7okz e @5,5 a 10 @12,2 -p7os4 e 10 @7z,2 -p7oz9 e 8 10 @60,d @z,h \
0 @z,2 7 8 11 @1o,3 -16 @p,7 @b,3 -8 @b,4 -6 @5,1 d a 11 @y,1 @10,3 11 @y,1 @10,3 8 11 @1o,3 -15 @z,7 @1z,c @z,4 d @z,5 z c 8 10 @7z,5 @7o,5 d i @11,6 \
-p92ya @30,e 8 10 @5p,3 @3z,4 @5p,4 j @u,2 @2z,4 @z,2 -p935f @z,c c 8 11 @1o,3 @3z,4 @1o,4 @1z,c @3z,c @1o,3 @z,6 @1o,2 @b,3 @z,6 @1z,3 @z,a u 5 k v 7 l \
w @k7,1 -3i @kk,2 w @i0,5 @b,2 @kk,3 @b,2 @l7,3 7 l y @yg,4 y @n,5 @b,2 @n,2 d @b,5 v 7 m w @110,4 w @10p,4 m w @in,4 @b,2 @10d,3 7 m y @110,4 y @n,5 y \
@n,4 @b,2 @n,3 k v c @2c,3 -1w @2c,4 @2n,8 @2y,6 c @2n,e @b,8 v c @2c,3 @la,3 w @la,5 @2n,6 @kn,4 c @2c,3 @la,3 y @n,5 @2n,6 @n,3 f 5 k z 7 l 10 @qi,2 \
-p7p6e e 10 @1q,2 -p7pdj e @b,3 -e @b,7 7 l 11 @a,1 @c,3 11 @a,1 @n,4 @b,a z 7 m 10 @5b,2 -p6b08 e 10 @4o,2 -p6b7d e m 10 @21,2 -p7pko @b,6 7 m 11 @l,1 \
-e @n,2 11 @a,1 @n,4 11 @l,1 -e @n,2 @b,5 k z c @2c,3 -1x @2n,i c @2n,n c @2c,3 -17 @2c,3 @4o,2 -p7prt @2n,8 @b,4 c @2c,7 @a,1 @n,4 @b,4 f @b,2 -1 @2,1 f \
3 u n v o 8 w q @dl,2 -50 @jl,2 @jq,5 @b,3 @dw,3 @lp,7 -nhvsk -7 @2,1 @po,6 8 w r @kp,3 @j,2 -nhveb -7 @8,3 6 @w,4 @17,3 @w,7 -nhvzp 0 @14o,4 y @1l,3 -16 \
@1w,6 e @b,3 -8 @1w,8 y @10,4 @ml,7 @1o,3 -15 @o,7 @b,3 @6,2 @1a,6 @z,5 d y @1z,4 v p 8 w @14e,2 -1w @15i,3 @q,2 7 @1u,8 @u,2 @2r,2 @14p,4 w @14p,6 @3k,7 \
@q,8 @170,2 e p 8 y @1c,3 -17 @m,7 @b,3 @5d,9 @3h,6 @2i,4 8 y @1l,3 @3h,8 @b,3 @4g,5 @3h,b 1 @z,2 n z o 8 10 @57,3 -20 @12,7 q @j0,5 @l4,7 @12,2 -p93ck \
@m3,8 @57,3 @6h,2 @5i,8 @z,g @30,2 -p93jp e o 8 11 @1o,3 -17 @p,6 f @b,3 -8 @b,7 a 11 @y,1 @10,3 @m3,7 @1o,3 -16 @1o,7 @b,3 @z,2 f @m3,7 @z,5 @1x,1 @1z,3 \
z p 8 10 @5p,3 -1x @60,9 @20,a @30,a 8 10 @5p,3 @3z,8 t @3z,l p 8 11 @1o,3 @3z,8 @1z,a @30,4 -6 @30,7 8 11 @1o,3 @z,2 @3o,6 @b,3 @3z,i f u n k v o @n4,3 \
-3k @nf,i o @nf,n o @nf,j @1b9,5 @n4,2 -f @nf,f @b,3 k v p l w -nhw6u -1x @1ae,2 @2n,7 @1ap,4 w @1ap,4 p l y @a,1 -f @c,2 @2n,7 @n,4 y @n,4 v p @q2,m p \
@q2,j @b,3 n k z o @n4,3 -20 @nf,i o @nf,g f @nf,6 o @nf,e @n3,3 @b,4 f o @n4,3 -f @nf,6 f @nq,b k z p l 10 @4b,1 -1y -p93qu @2n,8 @4o,2 @b,3 @4o,2 @b,2 \
p l 11 @a,1 -f @c,2 @2c,4 f @b,3 -e @b,6 e z p @2n,a f @2n,a e p @q2,j @b,3 1 2 12 @2bk,4 13 9 f 14 -lnwai -8c -lnwhn d @5,2 -5 @5,1 c @b,3 -6 @b,4 @5,3 \
15 9 -lnwos -8 @2,1 e 9 -lnwvx -1 @2,1 e 13 9 g @j,2 -12 @o,7 @b,3 @6,2 c @1a,4 @z,4 -9 @z,7 7 13 b @1o,3 -13 @10,7 @1z,c b @1z,3 d b @1z,5 b @1z,8 @1o,3 \
@b,3 -7 @z,c e @z,5 6 c 13 9 i @l,2 -1u @11,7 @b,3 @11,9 @3z,c j @20,6 -lpauy @o,3 @b,3 @2z,4 @b,4 @z,b c 13 b @1o,3 -14 @1o,7 @b,3 @3z,d @30,6 13 b \
@1o,3 @4y,4 @1o,1 @2y,3 @b,3 @2y,4 @1z,3 e @4y,8 0 @z,2 5 d 7 13 e f 14 -nf3ui -1y -nf41n d @5,2 -5 @5,2 @b,3 -7 @b,4 -6 @5,1 e 15 e -nf48s -9 @2,1 e e \
-nf4fx -1 @2,1 f 13 e g @j,2 -13 @o,6 @60,3 @6,4 @5,5 @z,3 -8 @z,6 @7z,3 h @1o,3 -14 @1o,7 @1z,c h @10,4 h @10,4 13 h @1z,n @z,9 f d c 13 e i @l,2 -1w \
@1k,2 @q,5 @b,3 @20,2 @b,6 @30,b 13 e j @20,6 -ngiey @2o,3 @b,3 @2z,4 @b,4 @4y,5 f @z,5 c 13 h @1o,3 -15 @1z,j @3z,c @1z,n @z,a 4 5 16 6 7 17 9 -lnx32 \
-3m @2,1 e 9 -lmipr -1 @2,1 e @b,3 -c @b,3 -lnxa7 -1 @2,1 e 7 17 b @a,1 -e @c,2 b @n,5 @b,2 @n,3 b @n,4 6 7 18 9 -lmiww -18 @2,1 e 9 -lmj41 -1 @2,1 e \
@b,3 -c @b,4 -2 @2,1 f 7 18 b @a,1 -e @c,2 b @n,5 @b,2 @n,3 @b,5 16 6 c @2c,3 -1u @2c,7 @2n,b c @2n,7 @n,5 @2n,b c 18 9 -lnxhc -19 @2,1 f @2c,5 @b,3 -d \
@b,3 -lnxoh -2 @2,1 f c 18 b @a,1 -e @2,1 @2n,8 @9,1 -c @b,3 @l,1 -1 @2,1 e 5 16 d 7 17 e -nf4n2 -1y @2,1 f e -ndq9r -1 @2,1 e @b,3 -d @2,1 e e -nf4u7 -1 \
@2,1 f 7 17 h @a,1 -e @c,2 h @n,5 @b,2 -c @b,3 @n,3 e d 7 18 e -ndqgw -18 @2,1 e e -ndqo1 -1 @2,1 e @b,3 -d @2,1 f @b,2 -2 @2,1 @5b,3 h @a,1 -e @c,2 h \
@c,4 @b,3 @n,3 @b,5 16 d c @2c,3 -1w @2c,6 @2n,4 @20,3 @b,5 c @2n,5 f @2c,5 @b,3 @3a,2 @b,6 d c 18 e -nf51c -19 @2,1 @2c,3 @2n,5 @9,1 -d @b,3 -nf58h @b,3 \
c @2n,d @n,4 @b,2 @n,3 12 @2n5,4 13 9 q @ja,2 -4w @jf,5 -lpb23 d @b,3 @jq,5 -5 @b,2 @lp,5 d @lp,2 @jq,2 d 13 9 r @j,2 -12 @j,2 @o,5 @b,3 -7 @b,4 @1a,3 15 \
9 -lpb98 -8 @2,1 @mo,6 o 13 b @1o,3 @mo,4 @p,3 e @1z,8 @10,4 @mo,c @1z,8 @o,3 @b,3 @6,3 @z,7 @1z,4 @qn,6 p 13 9 s @l,2 -1u @q,6 e @b,3 @30,f -lpbgd -1 \
@2,1 @qn,3 t @20,a @b,3 @20,9 @z,a p 13 b @1o,3 -15 @1u,2 @p,5 @1z,5 @b,6 @30,7 @1z,5 b @1o,3 -13 @o,7 @b,3 @z,j n d o 13 @5p,3 @ja,1 @qn,4 @jf,2 -ngim3 \
@7z,3 @jl,3 @b,6 @mo,8 0 @mo,4 r @j,2 -14 @j,1 e @o,5 @b,3 -7 @b,7 15 e -ngit8 -8 @2,1 @rm,6 o 13 h @1o,3 @mo,2 @le,5 @1z,a @lp,5 @no,3 @mo,7 @1z,n h \
@1z,3 @z,6 d p 13 @7o,3 @l,1 -1w @q,7 @b,3 @30,f -ngj0d 0 @2,1 @3z,3 t @20,a @b,3 @z,5 @5,3 @z,b p 13 h @1o,3 -16 @1z,j @30,a 13 h @1z,j @z,a @1x,1 -1 \
@1z,2 4 n 16 6 o @np,3 -3n @np,6 f @b,3 -d @b,7 o @o0,n o @o0,7 @np,4 @b,3 @nd,3 @b,2 @nd,3 o @o0,7 @c,2 q @d,2 @2,1 8 @e,3 -k @o3,6 f 16 6 p @2f,3 -1w \
@2f,4 0 @qq,4 -lpbni -c @2,1 @qq,6 p @2q,d @n,4 @2q,6 p @2f,3 -18 @2f,7 @2q,b p @2q,4 s @d,2 @2,1 8 @2f,2 -9 s @2g,2 @2,1 @tu,3 @2t,3 f @2t,3 t @37,4 n \
16 d o @o1,3 -27 @oc,h @5n,3 @o1,2 -f @oc,j o @oc,7 q @o2,2 @2,1 7 @5,2 7 @2,1 8 @h,3 -k @2,1 e e r @h,3 8 @5,2 6 @5,2 o @od,3 -m @od,3 @h,3 e @b,3 -c \
@t,2 h @t,5 @19,2 16 d p @2r,3 -1x @2r,3 s @25,3 8 @2,1 @uf,3 -ngj7i @u4,5 0 @2i,2 p @u4,7 @3h,4 @35,5 e h t @11,6 d p 18 e s @39,3 7 @5,2 7 @2,1 8 e s \
@20,1 -9 @24,2 @5,2 @3e,5 t @g,1 -l @i,2 @5,2 @n,2 7 e t @g,1 -8 @k,2 @5,2 @n,3 p @3k,5 e h @10,2 @39,5 18 h @x,2 @sc,2 8 @z,2 h @u,2 @h,5 2 12 @2zt,4 13 \
w @18w,3 -56 @197,c @158,3 @5,3 15 w @kj,4 w @el,5 w @197,l @z,4 @jj,3 @z,5 7 13 y @1o,3 @177,8 @1z,8 @177,4 y @1z,3 f y @1z,5 y @1o,3 @1c5,8 @b,3 @2y,9 \
@z,4 e @z,2 @nh,3 v c 13 w @18w,3 -1x @197,j @3z,7 @oi,4 w @18w,3 @20,8 @197,5 @4y,e @z,3 c 13 y @1o,3 -16 @1o,6 @1dg,4 @1f5,9 @30,7 @1h4,4 y @1o,3 @4y,8 \
@1z,8 @z,e 5 z 7 13 10 @5p,3 -1z @7z,9 -p6bei -7 -p6bln e @5,5 15 10 @12,2 -p6bss f 10 @12,2 -p6bzx e @z,2 @5p,3 @21,8 g @u,2 -6 @u,1 d @5,4 @z,6 e @z,2 \
0 @z,2 7 13 11 @1o,3 -16 @1o,4 @p,3 @1z,c 11 @y,1 @1z,3 11 @y,1 @1z,2 f @z,2 @1o,3 @z,5 @o,3 @b,3 @z,5 @1z,4 @z,4 e @z,2 @1z,3 z c 13 10 @5p,3 @wh,2 \
@6p,6 i @11,b @30,7 @20,4 10 @60,8 @z,3 j @4y,k f c 13 11 @1o,3 @30,8 @1z,c @30,a @z,2 @1o,3 @z,2 @4s,6 @1z,a f @z,b u 5 16 v 7 17 w @iq,1 -3p @lx,2 w \
@1d7,5 @b,2 @m8,3 @b,5 7 17 y @jq,2 -ndq2m f y @n,5 @b,2 @n,3 @b,5 v 7 18 w -ndqgw -19 @1ak,2 w @1b7,5 @b,2 @1d7,3 @b,5 7 18 y @1b7,4 y @c,3 f @b,b 16 v \
c @2c,3 @1gh,3 w @ov,5 @2n,6 @1du,6 @2n,3 @2c,3 @n,5 @2n,6 @b,4 v c @2n,d @1d7,4 @b,4 f c @2c,3 -f @2n,9 @n,3 e @b,5 5 16 z 7 17 10 @4m,1 -20 -p4xmm f 10 \
@4d,2 -p4xtr f @b,2 @2c,2 -p6c72 @b,6 7 17 11 @l,1 -e @2,1 e 11 @a,1 0 @2,1 e @b,2 @l,1 -d @2,1 @b,6 z 7 18 10 @2o,2 -p4y0w f 10 @1fv,2 -p4y81 f @b,3 -d \
@b,4 -1 @b,1 @5b,3 11 @a,1 -e @c,2 11 @a,1 @c,2 f @b,3 @n,2 e @b,4 g 16 z c @2c,3 -20 @2c,3 @4d,2 -p6ce7 @2n,8 @b,4 c @2c,3 @c,2 e 11 @a,1 0 @n,3 @b,4 f \
@b,2 @n,3 z c @2c,3 -1a @2c,6 @2n,3 @4m,1 -e -p6clc @b,6 c @2n,d @l,1 @n,3 @b,5 12 @2zw,4 13 w @18w,3 -54 @18w,7 @b,3 @1uw,9 @mo,c @18w,3 -15 @14x,6 \
@1bh,4 @158,2 @1c5,5 @z,c o 13 y @1o,3 @mo,4 @1t,3 @1z,6 @1b,4 @mo,f @1z,8 @171,3 @1b6,8 @196,4 @z,2 -7 @z,7 v p 13 w @18w,3 -1y @30,7 @b,3 -8 @b,7 15 w \
@1a7,4 @3z,7 @18w,3 @3z,8 @b,3 @z,f @1b6,6 y @1b6,8 @2p,3 @1b6,8 @5,2 f 15 y @10,4 @tn,5 13 y @1z,8 @t,3 @1d5,a @z,8 @1z,4 n z o 13 10 @5p,3 -21 @5p,7 q \
14 -p7pyy @jq,4 @5,4 @lp,b @z,2 @5p,3 @1e6,7 @60,3 @u,2 -p7q63 @z,4 @5,2 @z,8 @kp,3 o 13 11 @1o,3 -17 @1o,4 @md,3 @1z,c @lp,2 -7 @mo,9 @1o,3 -16 @1o,4 -6 \
@5,2 @1z,a @mo,b f z p 13 10 @5p,3 -20 @7z,9 @30,b @4z,1 -7 -p7qd8 @tn,6 @z,2 @5p,3 @3z,2 f @60,7 @20,a @z,2 -8 @z,3 @60,2 -p7qkd f p 13 11 @1o,3 -18 \
@30,7 @1z,a @30,3 @y,1 @10,3 @30,5 @z,2 @1o,3 -17 @j,2 @t,5 @1z,c @z,4 f 11 @1x,1 -1 @1z,2 u n 16 v o @np,3 -3q @o0,h f o @np,3 @1di,3 @np,4 f @ob,a f v \
o @np,3 -1a @np,3 @18h,3 f @o0,5 e @b,5 o @np,3 -e @n,2 y @1d6,5 @o0,4 @b,5 @qn,3 p @2c,3 -1z @2c,7 @2n,5 e @b,5 p @2n,e @n,3 @b,2 @1dn,2 f v p @2n,e \
@2b,3 @b,5 p @2c,3 -f @2c,7 @2n,b n 16 z o @np,3 -22 @o0,a @q0,3 @b,2 @no,2 e o @np,b @o0,c o @np,3 -1a @np,3 @1q,2 -p6csh @o0,4 -d @b,7 o @np,3 -f @np,3 \
@a,1 @c,2 g @o0,7 @b,3 f 16 z p @qn,m p @2c,3 -f @2c,4 @qn,f p @2n,m p @2n,m"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block022
