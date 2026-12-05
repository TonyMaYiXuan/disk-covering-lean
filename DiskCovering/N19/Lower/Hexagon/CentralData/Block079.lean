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

/-! Deterministic central-range partition subtree with 1941 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block079
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (3 / 8), (334821428571 / 500000000000)], ![(5067 / 6400), (13 / 32), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5958, "19 2 1qr8d615 2jvmu3nk 0 1iz 1z4 1 p 1s 2 8mpey4sx cre66i9s 0 f33 jr4 1 1d 3k 0 tzj 13i8 1 2p 74 2 8l61ia4j @f,2 1nsf 270g 1 5d e8 2 uzrtmch \
19xtf1ts 1 5f e8 2 253l7373 36ujjmkg 0 c15 fsw 1 2r 74 1 5h e8 1 5j e8 0 uct 13i8 0 1oiz 270g 0 1ow9 270g 2 8o8sdzhb @13,1 2 12xmyi9n 1lf9rta8 2 4ci8jyer \
6dp3394w 1 1f 3k 1 2t 74 1 5l e8 1 5n e8 1 2v 74 1 5p e8 1 5r e8 0 fgd jr4 0 uq3 @16,2 1p9j @16,2 1pmt @3,2 v3d @9,2 cef fsw 0 1qdd @1f,2 13lv36xt @1c,2 \
vj5iyvt @2c,1 2 8s37zm69 @1l,2 8qjujrhv @3,2 4f752p3f @1l,1 2 8tmlfgun @6,2 1rtzrv3t @3o,2 1 2 3 4 5 6 7 8 9 a -ej2ar 1iu @2,1 @5,3 6 @5,2 b 9 -ej2p0 -2 \
@2,1 g 9 -ej2w5 -5 @2,1 g 8 9 c @g,1 -v @i,2 @5,2 6 d -ej2aq 9 -ej2hv b @q,3 -d @2,1 f @q,2 -4 @q,2 7 8 e a -ga9ur -10 @2,1 8 @5,2 7 d -ga9uq 9 -gaa1v b \
b e -gaa90 -d @2,1 f e -gaag5 -4 @2,1 g 8 e c @j,2 -w @j,1 @5,3 -3 @5,2 @6,3 -5 @u,2 @5,2 -2 @z,d 6 f 8 9 g @2d,1 -1q @2i,2 g @2g,2 6 @2g,2 @5,2 -2 @2l,d \
8 9 h d -ekgv6 -v @o,3 @5,1 @o,3 @b,3 -5 @b,7 @z,b f 8 e g @2e,2 -11 @2j,7 @b,3 @2u,2 @35,6 @3t,d h @3t,6 -gbof6 @o,3 @b,3 -6 @b,4 @3t,e 5 i 7 8 j a @r,2 \
-21 @1q,6 b @b,3 -4 @2c,4 @21,4 j @12,4 j @21,5 j @5u,5 @30,6 @5u,5 @30,7 @z,a 7 8 k @1o,3 @40,2 @p,6 @b,3 @6u,9 k @10,3 g k @10,3 f 8 k @7t,n @z,9 g i f \
8 j @5p,3 -1s @60,j @30,4 g @30,2 -5 @3z,4 @60,i @20,5 @z,7 @2z,3 f 8 k @7z,5 @1o,6 @1z,5 @30,h 8 k @1o,3 -x @z,7 @b,3 @2y,9 @z,4 f @z,5 4 5 l 6 7 m 9 \
-ej33a -49 @2,1 g 9 -ej3af -5 -ehopz g @b,3 -9 @b,5 @2,1 g 7 m e -gaana -e @2,1 g e -g8w9z -5 @2,1 g @b,3 -9 @b,3 -gaauf -4 @2,1 f 6 7 n 9 -ehox4 -1i \
@2,1 g -ehp49 -5 n 9 -ej3hk 7 @8,2 9 @9,2 @2,1 g 7 n e -g8wh4 -d @2,1 f -g8wo9 -4 @8,3 7 @8,2 e @9,2 @2,1 g l 6 f @26,3 -1r @26,7 @b,3 -8 @2,1 f @b,2 -4 \
@2,1 f f @2h,7 @26,4 @b,3 -8 @2,1 f @b,4 g 6 f @29,3 -1i @2,1 f 9 -ej3op -4 @29,1 @b,4 -8 @2,1 g @b,2 -5 @2,1 g f n e -gab1k -e @2,1 g @2c,2 -5 @2c,2 \
@b,3 -9 @b,3 -gab8p -4 @2,1 g 5 l i 7 m j @1o,1 -22 -g8w2u g j @4g,1 -4 @4i,3 @b,2 @4i,2 f j @21,2 @b,2 7 m k @l,1 -e @n,2 k @55,5 k @55,4 @b,2 @n,3 i 7 \
n j @4b,1 -1j @2,1 g j @21,5 @b,2 -9 @b,4 @4o,3 7 n k @a,1 -e @c,2 @m,2 @8,3 @58,2 g k @58,5 i f @29,3 -1s @1m,2 @29,2 -5 @4a,2 @2k,5 @b,3 @4l,3 f @29,3 \
@58,3 k @n,5 @2k,6 @n,4 i f n j @48,1 @2k,a @4l,4 j @4l,2 @b,2 f @2k,6 @2c,2 @n,2 h n k @l,1 -a @2,1 h @b,4 g 3 4 o 6 p 8 9 q @l0,2 -4s -ekh2b @l5,4 @5,2 \
@b,3 -5 @b,7 b 9 -ekh9g @lg,2 @pq,8 r @mf,3 @o,7 @b,3 @z,7 c @z,3 -e @2,1 g 9 -ekhgl -4 @2,1 f p 8 e q @fb,2 -11 -gbomb @fg,4 @5,2 @b,3 @eg,4 @lg,2 @b,1 \
@lg,6 g @lg,4 f 8 e r @j,2 -w @z,7 @b,3 -5 @u,2 @z,4 c b e -gbotg -e @2,1 @z,5 g 6 s 8 9 t @2k,2 -1r @30,7 @b,3 @30,2 c @5,2 -3 @30,5 -d @2,1 f @30,4 g 8 \
9 u @j,2 -w @o,7 @b,3 -6 @b,4 @4y,7 @3z,7 s 8 e t @3z,4 @3o,6 @b,3 @30,2 @3b,6 @30,3 -d @30,3 -gbp0l -5 @2,1 g 8 e u @3z,a @b,3 -6 @b,4 @3z,a @x,1 -4 \
@z,2 o i p 8 j @5p,3 -23 @lg,5 @60,b @mf,5 -e @lg,6 g 8 j @5p,3 -x @60,c @30,7 j @30,4 @ne,5 p 8 k @1o,3 -12 @nf,7 q @lg,6 @b,4 @mf,d @1z,5 @7o,6 @b,3 \
@ue,6 @1z,3 @z,2 @2y,3 @qe,6 s 8 j @5p,3 -1s @11,7 @b,3 @51,7 b @30,7 @51,4 8 j @5p,3 @3z,8 @b,3 @3z,f @z,4 s 8 k @1o,3 -13 @p,7 @7z,c k @10,4 @3z,7 \
@1z,e @2y,2 d @z,c @1z,4 4 o l 6 p @nm,3 -4b @nm,6 @qe,9 @nx,3 p @nx,8 @ip,4 @nx,b p @nm,3 -1j @nm,4 -4 @2,1 @nx,c p @nx,7 @j1,1 -5 @nm,2 @b,3 -8 @2,1 f \
@nx,5 l 6 s m 9 -ekhnq -1r @2,1 @2n,8 @9,1 -9 @2,1 g 9 -ekhuv -4 @2,1 g s @2c,3 -f @qk,6 g m e -gbp7q -9 @2,1 @2y,6 6 s @qk,9 @2c,2 @b,3 -9 @2y,6 g s \
@2c,3 -f @q9,7 @qk,b o l i p @np,3 -23 @o0,i p @np,3 @2o,2 h @o0,h p @o0,4 @np,4 @4o,2 h @o0,8 @4z,3 p @np,3 @5b,3 k @2o,5 @b,2 @n,3 @b,5 l i s @2c,3 -1t \
@2c,7 m j @4o,4 @2y,4 h s @2n,5 @2c,6 @2n,c s @2c,3 -1k @pp,2 @2c,5 @2n,5 @b,6 s @2n,m 2 3 v 5 w 7 8 x @16t,3 -5h @174,c @b,6 b x @126,4 x @cr,2 -g8vvp g \
8 x @j,3 @135,8 @193,c @z,4 g @z,2 @ip,3 7 8 y a d -i1heq -11 -i1hlv c @5,2 -3 @5,2 @b,3 -5 @b,7 b y -i1ht0 -e @2,1 g y -i03fp -4 @2,1 g 8 y @j,3 -x @o,7 \
@6,3 @z,b -d @z,3 -i1i05 -4 @2,1 g w f 8 x @16t,3 -1u @174,c @30,e @gq,4 x @16t,3 -y @18s,6 @193,9 @z,2 d @z,3 @kp,3 @z,5 f 8 y g @2k,2 -12 @2p,7 @b,3 \
@30,j 8 y h @j,2 -y @o,6 d @b,3 -6 @b,7 @4y,5 h @z,2 -5 @2,1 h 5 z 7 8 10 @5p,3 -23 @60,j 10 @21,4 10 @60,5 10 @j,3 @21,7 @60,d @z,6 @30,4 7 8 11 @1o,3 \
@40,8 @1z,4 -i031f @10,7 11 -i038k -d @2,1 g 11 @1z,3 h 8 11 @j,3 -z @1z,h d b 11 @40,4 @z,4 g z f 8 10 @5p,3 -1v @60,h d @30,3 @11,3 @30,2 @51,3 8 10 \
@5p,3 @20,2 d @z,5 @60,5 @b,6 @3z,a h f 8 11 @1o,3 -14 @p,4 -4 @5,2 @7z,c @30,2 @10,3 11 @10,4 8 11 @1z,5 @o,6 @b,3 @z,2 @1a,6 @z,b v 5 l w 7 m x -g8w2u \
-4e @1ba,2 x @1ba,3 h m x @i1,1 -a @b,4 @1bx,5 y -i03mu -e @2,1 g y -i03tz -4 @2,1 g @b,3 -a @2,1 h @b,2 -5 @2,1 h w 7 n x -g8wh4 -1k @1ba,3 -4 @8,3 \
@1ba,3 x @18y,4 7 n -i0414 -e -i0489 b n y @6,1 7 @2,1 h @8,1 -5 l w f @20,3 -1d @k3,2 x @kq,2 @2b,6 @b,4 @1bo,5 y -i1i7a -e @2,1 @2b,8 @9,1 -9 @b,3 \
-i1ief -4 @2,1 g w f @2b,6 @23,2 @1bd,3 n x @ke,2 @b,7 f @29,3 -e @2,1 g @29,1 -4 @2h,5 g y @9,2 @2,1 g 5 l z 7 m 10 @3w,1 -23 @49,2 @1x,2 @8,3 6 @8,4 7 \
m @6,1 2 @6,1 d @5,2 6 @5,1 c z @3u,3 -14 @12,1 c @5,2 7 @5,2 @b,3 3 @b,4 6 @5,1 d l z f m 10 @32,1 -1f @19,2 10 @3f,5 @b,2 -a @2,1 h 10 @3f,2 @b,2 f m \
11 @6d,4 @24,3 11 @i,1 6 @k,2 @8,2 z f @1t,6 10 @5n,6 @e,3 2 @1r,2 @1w,5 3 v o w p 8 x @14q,3 -4l @151,e @kc,h @14q,3 @kc,4 @10r,3 d @151,8 @kc,d h p 8 y \
q @ay,2 -13 @be,7 @b,3 @kc,l r d -i2vz6 @ib,4 @5,1 @f0,3 r @ec,6 @b,3 @ob,d s 8 x @14q,3 -1u @151,j x @142,4 @3z,7 @14q,3 -y @14q,7 @151,c @z,6 @170,6 y \
t @2k,2 -13 -i2w6b @30,4 @5,2 @b,3 @3z,4 @b,3 @nc,9 @3z,5 u @j,2 -z @j,2 @z,5 @b,3 -5 @1a,6 @z,3 -i2wdg -e @2,1 @z,6 o z p 8 10 @5p,3 -25 @60,h @kc,9 \
@21,4 10 @5p,3 @kc,4 @5p,4 @b,3 @30,6 @z,d p 8 11 @1o,3 @kc,5 @1z,f @nc,6 @kc,6 @1o,3 -10 @k1,7 @7z,7 @z,f z s 8 10 @5p,3 -1x @30,4 -4 @4q,2 @b,3 @90,7 \
@3z,e @60,8 @z,3 @b,3 -6 @6b,6 @z,3 @60,4 @z,5 s 8 11 @1o,3 @3z,4 @10,2 @5,2 @1z,c @3z,c @1o,3 -10 @1z,b @z,5 @1z,3 @z,a v o l w p @lp,3 -4g @lp,7 @m0,5 \
h @mb,3 @171,2 p @lp,3 -f @hq,2 @lp,2 -5 @2,1 h @b,3 @il,3 @b,5 w p @lp,3 @171,2 g x @1xd,4 @m0,4 @b,5 @19o,4 y -i1ilk -e @2,1 @ls,6 @b,3 -9 @b,3 -i1isp \
-4 @2,1 h l w s @2c,3 -1w @2c,7 @2n,8 @2y,3 s @2n,j @on,4 s @2n,9 @191,3 @2n,9 h s @2c,3 -f @2c,7 @b,3 -a @2,1 h @b,2 -5 @b,2 o l z p @my,3 -26 @my,4 \
@21,4 @n9,8 @21,2 p @n1,3 @2o,3 @b,2 @8,3 7 @r8,2 11 @k,3 h z p n 10 @1l,1 -1l @n7,4 @8,3 7 @1v,2 10 @1v,2 @b,1 h p @nd,2 -f @ni,3 @g,2 @o1,2 l z s @1u,3 \
-1g @1u,6 @25,4 -b @b,7 s @25,6 @1x,2 @2s,4 @b,2 @2s,3 @28,6 s @20,3 -1m @20,4 @46,4 @b,2 @46,3 @2b,3 @b,2 s @26,2 -f @6,1 @2b,4 @5,1 c 1 2 12 @2u8,4 13 \
9 -ehpbf -9q a @3,1 g @2,1 9 14 -ehppo -3 -ehpwt b 13 9 c @a,1 -f @2,1 a @5,2 6 @h,7 7 13 e a -g8wvf -j @2,1 9 @5,2 7 @5,2 14 -g8x9o -3 -g8xgt b 13 e c \
@a,1 -f @c,2 @5,2 @h,8 6 f 13 9 @1s,2 -1a @1d,2 @5,2 7 @1i,3 9 @1j,2 @2,1 g @1l,1 -5 13 9 h @22,4 @5,2 6 15 -ehpbe 9 -ehpij c @n,3 -e @n,2 9 @o,2 @2,1 g \
f 13 e g @1n,1 -11 @2,1 a @5,2 6 @5,2 14 e @1v,2 @2,1 g @1x,1 -5 13 e h @2e,2 15 -g8wve 9 -g8x2j c @8,2 -5 @2h,3 @n,2 -2 @n,2 e @o,2 @2,1 @2rt,4 13 j \
@3j,2 -21 @3o,d j @3o,c -2 @h,2 7 13 k @u,2 -k @d,2 @h,2 @f,2 7 -g7iwd b 13 k @r,2 -g @2l,2 @4k,9 c i f 13 j @34,2 -1c @e,2 @5,2 @j,8 13 j @2y,2 @10,3 \
@5,2 @3q,4 j @3q,3 h @32,2 f 13 k @x,2 -l @12,6 a @12,6 k @12,4 9 @5,2 @2y,7 c 4 5 16 6 7 17 -ehq3y -3z -egbqn b @5,2 7 -ehqb3 b 7 17 -g7j3i 3 -g7jan b \
17 -g8xny 8 @5,2 6 7 18 -egbxs -15 -egc4x b @5,2 8 @5,2 7 18 -g7jhs 3 -g7jox b @5,2 8 @5,2 16 6 f @16,2 -1b @16,2 17 9 @6,1 8 @2,1 g @8,1 -5 f @19,2 2 \
-g8xv3 @1e,4 @5,2 6 f 18 -ehqi8 -14 @1e,3 @5,1 8 -ehqpd b f @1e,6 -g8y28 @1e,3 5 16 i @2f,3 -1m @2a,1 c @11,2 7 @2f,2 @2q,5 c @5,2 @b,2 c i @2f,3 -15 \
@2f,7 @2q,c i @2c,3 -1c @2c,7 @b,3 @1b,4 @1m,2 @b,1 c i @2c,3 @1b,4 @2c,4 @2n,5 c @5,2 7 @5,2 12 @2it,4 13 9 q -ej3vv -4f 15 -ej3vu @be,2 b q @6,2 -4 \
@6,2 @5,2 -2 @5,2 @bp,a h 13 9 r @j,2 -v -ej42z @o,4 @5,2 @b,3 -5 @6,1 c @b,5 14 9 -ej4a4 @z,8 p 13 e q @c2,2 -11 @c2,1 b 15 -gabfu -2 @c7,2 @b,3 -5 @b,7 \
@cd,3 -f @9a,2 @cd,5 13 e r @j,2 -v @o,5 -gabmz @1z,3 @6,1 -4 @b,6 @z,c 6 s 13 9 t @2k,2 -1s @2p,7 @b,3 @30,c @2,1 g 9 -ej4h9 @3z,5 u @j,2 -w @o,7 @b,3 \
@z,g -4 @2,1 g s 13 e t @2k,2 -12 @2k,2 @2p,5 @b,3 -5 @36,2 @30,7 -gabu4 -e @2,1 @gc,6 13 e u @j,2 -w @z,7 @b,3 @z,f -gac19 -5 @2,1 h o i p 13 j @5p,3 \
-24 @5k,2 @5,2 -3 @60,3 @i7,2 @8,2 a @53,2 @f7,3 -e @ia,2 j @1w,1 -4 @1y,3 j @5m,3 -w @6l,7 @b,3 @6w,2 @29,4 @z,7 h @z,2 @2x,3 p 13 k @1l,2 @kk,2 9 @5,2 \
@fs,4 k @jx,3 @gu,3 13 k r @23,2 -g @1k,8 @2g,3 @8,1 @2g,2 c @t,3 @7e,3 k @1h,3 h i s 13 j @54,3 -1u @4g,4 -3 @5f,7 @4r,6 14 j @4e,1 @11,3 @2i,4 h 13 j \
@54,3 -x @o,6 @7e,3 @z,c @5f,3 j @5f,2 @z,2 s 13 k @7e,4 @46,4 @1z,7 @4h,5 @10,3 @30,a 13 k @1z,a @7e,4 -6 @6,1 d @1a,5 14 k @1z,3 @z,6 4 o 16 6 p @ja,3 \
-4i @ja,2 9 @jb,2 @2,1 g @b,3 -8 @b,7 p 17 e @gx,1 -e @2,1 h @gz,1 -5 @8,3 7 @8,2 e @9,2 @2,1 g 6 p @js,2 -1l @js,2 18 9 @jy,2 @2,1 h 9 @9,1 -6 @2,1 h p \
@hm,2 -e -g8y9d @hr,4 @5,1 c 16 6 s @1r,3 -1c @1r,6 h 17 9 -ej4oe -9 @b,7 s @22,5 g @1u,4 h @b,3 -9 @b,7 6 s @20,3 -1m @20,4 -5 @2,1 g @b,3 -8 @2,1 g \
@b,4 h s 18 e @2c,2 @2,1 g @29,1 -5 @8,3 8 @2,1 h e @9,2 @2,1 g o 16 i p @kw,2 -24 @kw,2 17 j @3x,4 @1r,2 @e,3 @o2,2 @lf,3 @lq,2 c i @3o,3 -16 @3j,2 \
@3o,4 b @b,3 @o2,6 @3z,3 i s @19,3 -1d @31,2 j @3c,5 @b,2 @3c,2 h @b,5 s 17 k @a,1 -f @61,5 @8,2 8 @8,4 i s @1t,a @b,3 3 @b,6 c 2 12 @2fe,4 13 x @cl,1 \
-54 @2,1 h @t3,2 6 @vm,1 c 13 x @vm,4 @wi,5 @u1,6 7 13 y -i04ff -l @2,1 h 14 -hyq98 7 -hyqgd b @b,3 -g @2,1 g 14 -i04to 8 @b,2 w f 13 x @v2,2 -1d @v7,d x \
@v2,2 -h @w9,4 @h,8 f 13 y g @1o,3 9 @2,1 7 @1f,3 -i050t @1q,3 h @1r,3 9 @5,2 7 @2,1 a @h,2 -2 @h,1 c 5 z 7 13 10 @c,1 -1o @2l,6 c @b,3 -h @b,3 @p,1 @b,3 \
7 13 11 @38,4 -hyq99 @8,4 -5 @v,6 d z f @x,3 -1g @x,5 @1m,2 @18,8 @2e,2 @2t,3 @10,2 -m @c,5 @1v,3 @b,2 -i @n,7 v 5 16 w @vm,3 -43 @yc,3 @vm,4 7 17 -hyqni \
3 -hyqun c @5,2 7 @5,2 w 7 -g7jht -15 @u8,2 j @vu,3 -hyr1t 3 @2,1 k 16 w @vd,3 -12 @ze,5 @9y,2 f @x,2 2 @12,3 -i057y 8 @12,3 @vd,3 -16 @vd,7 f @15,2 18 \
-hyr1s k -hyr8x c 5 16 z 7 -hyqnj -1o @2,1 j @5,2 f @2,1 k z @1r,2 -u @2,1 j @5,2 g @5,2 16 z @1l,3 -13 @2n,7 @r,2 3 @t,3 @1f,2 @t,3 @5,2 @t,3 12 @20w,4 \
13 x @n5,2 -4c @7q,2 @na,4 @8c,8 @mw,2 @9z,3 @5,2 @h,4 x @17o,4 @pd,2 p 13 y q @5n,3 9 @5,2 8 @5,2 @81,5 13 y r @6g,3 a @5,2 @8i,5 -3 @h,1 d w s 13 x \
@lk,3 -1f @lv,5 @5,1 d t -gabfv -5 @2,1 9 @1r,5 @pi,4 x @lb,3 -h @lm,8 @q,3 @2h,7 x @rv,3 @nf,3 y t @1w,1 -14 -i1izv a @5,2 7 @5,2 @2k,7 u @a,1 -h @c,2 \
@5,2 @h,8 o z p 13 10 @3g,2 -1q @2z,2 @c0,6 @9x,3 @3i,4 @ce,2 8 @e,5 p @9p,3 -n @2,1 i @an,4 d @a0,a d z s 13 10 @2d,2 -1h @1h,2 @2i,3 @d3,6 d @h,2 @2d,2 \
-i @2i,3 @2z,8 d s @1n,5 @1c,6 @b,2 @l,1 -j @2,1 @1y,3 @b,3 v o 16 w @kj,3 -47 @kj,6 b p @ag,2 3 -i05f3 @al,4 @5,2 w p @al,6 @iq,1 @al,3 p @aj,2 3 @aj,2 \
18 -i05m8 8 @5,2 16 w s @16,2 -1f @lu,7 s @16,2 2 @16,1 d @5,2 7 @5,2 w @k1,3 -17 @k1,7 s @16,2 3 -i05td @1b,4 @5,2 o 16 z @2c,3 -1p @cx,4 @11,3 p -i057z \
2 @2,1 k z p @bc,3 k @5,2 @be,2 k 16 z @1u,3 -14 @1u,7 @25,b z s -i05m9 -17 @1r,2 k @1r,1 d @8,2 3 @2,1 k"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block079
