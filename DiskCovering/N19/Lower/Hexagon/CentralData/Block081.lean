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

/-! Deterministic central-range partition subtree with 2193 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block081
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (13 / 32), (334821428571 / 500000000000)], ![(5067 / 6400), (7 / 16), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6714, "19 2 1qr8d615 2jvmu3nk 0 1iz 1z4 1 r 1s 2 8mpey4sx cre66i9s 0 f33 jr4 1 1h 3k 0 tzj 13i8 1 2x 74 2 8l61ia4j @f,2 1nsf 270g 1 5t e8 2 253l7373 \
36ujjmkg 2 uzrtmch 19xtf1ts 1 5v e8 0 c15 fsw 1 2z 74 1 5x e8 1 5z e8 0 uct 13i8 0 1oiz 270g 0 1ow9 270g 2 8o8sdzhb @13,1 2 12xmyi9n 1lf9rta8 2 4ci8jyer \
6dp3394w 1 1j 3k 1 31 74 1 61 e8 1 63 e8 1 33 74 1 65 e8 1 67 e8 0 fgd jr4 0 uq3 @16,2 1p9j @16,2 1pmt @3,2 v3d @9,2 cef fsw 0 1qdd @1f,2 13lv36xt @1c,2 \
vj5iyvt @29,1 2 8qjujrhv @1l,2 8s37zm69 @3,2 4f752p3f @1l,1 2 8tmlfgun @6,2 1rtzrv3t @3o,2 1 2 3 4 5 6 7 8 9 a b -ekgv6 1mu -ekh2b c @5,2 -2 @5,1 b @b,3 \
-5 @b,4 -3 @5,2 c 9 -ekh9g -d @2,1 f 9 -ekhgl -4 @2,1 g 8 9 d @j,2 -w @o,3 -elvfm @o,3 @b,3 -6 @b,4 @1a,2 @z,4 -e @2,1 g @z,5 7 8 e a b -gbof6 -13 -gbomb \
c @5,2 -2 @5,2 @b,3 -6 @b,4 -3 @5,2 c e -gbotg -d @2,1 g e -gbp0l -4 @2,1 g 8 e d @j,2 -x @o,7 @b,3 -5 @z,i 6 f 8 9 g @2k,2 -1s @3u,2 @2p,3 -elvmr c @b,3 \
@30,5 -3 @b,2 @3z,5 @30,6 8 9 h @j,2 -x @j,2 @z,5 @b,3 -6 @b,4 @z,5 -elvtw -d @2,1 @z,6 f 8 e g b -gd2zm @3z,4 @5,1 @2p,3 @b,3 @3z,4 @5,1 @4a,3 @30,5 f \
@30,2 -3 @3z,4 h @j,2 -x -gd36r @z,4 @5,2 @b,3 -6 @b,4 -2 @5,2 c e -gd3dw @3z,8 5 i 7 8 j @5p,3 -25 @4q,7 @60,8 @21,4 j @51,4 j @60,5 j @5p,3 -y @o,7 \
@b,3 @z,b -e @z,6 h 7 8 k @1o,3 -14 @7z,h d c k @1z,4 k @1z,5 k @1z,8 @o,3 @1z,8 @z,6 @1z,2 h @z,5 i f 8 j g @l,2 -1u @5p,7 @b,3 @60,5 @11,4 @30,7 @60,4 \
j @5p,3 @20,4 @5p,4 @60,4 @z,5 @b,1 @z,4 @4y,8 f 8 k @1o,3 @3z,5 @1o,3 @1z,7 @3z,h @1z,8 @o,3 @1z,8 @5y,4 @z,a 4 5 l 6 7 m 9 -ekhnq -4d @2,1 g 9 -ekhuv \
-4 @2,1 f @b,3 -8 @b,4 -5 @2,1 g 7 m e -gbp7q -e @2,1 g e -gbpev -5 @2,1 g @b,3 -8 @2,1 f @b,2 -4 @b,2 6 7 n 9 -eki20 -1j @2,1 g 9 -ej3op -4 @2,1 g @b,3 \
-9 @b,3 -eki95 -4 @2,1 g 7 n e -gab1k -f @2,1 g e -gab8p -4 @2,1 g n e -gbpm0 -9 @2,1 @b,6 l 6 @2c,4 -1s @2n,f @b,2 g f @2c,3 -f @2n,6 h @b,3 -9 @b,4 \
@2n,4 f @2c,3 -1k @2c,7 @b,3 -8 @b,4 -5 @2,1 h f @2c,3 -g @2,1 h e -gbpt5 -5 @2,1 h @2n,7 @9,1 -4 @2,1 g 5 l i 7 m j @1o,1 -25 @1q,2 j @21,5 @b,2 @21,3 \
@b,2 @21,3 7 m k @2o,4 k -gaauf -4 @2,1 g @b,3 @n,3 k @n,3 h i 7 n j @4m,1 -1l @2,1 h j @4b,1 -5 @2,1 h n j @21,4 @b,2 @4o,3 7 n k @5b,4 k @c,3 h @b,3 -a \
@y,2 @b,4 g l i f @2c,3 -1u @2c,7 @2n,a h f @2c,3 -g @2,1 h @2c,2 @3a,4 @2n,b f @2c,3 -1l @2c,3 @4d,3 @2n,4 -a @4z,2 @b,4 g f n k @a,1 -f @n,2 @2n,7 @n,4 \
k @y,4 3 4 o 6 p 8 9 q @l9,2 -50 @lp,7 @b,3 @lp,f -elw11 -4 @2,1 g 8 9 r @mo,a @b,3 @z,7 d @z,3 -e @z,7 p 8 e q @da,2 -14 @f9,2 @lp,5 @b,3 @lp,c @2,1 g e \
-gd3l1 @qn,5 r @mo,a @b,3 @z,2 @1a,6 @z,9 @2,1 g 6 s 8 9 t @2k,2 -1t @30,7 @b,3 @30,5 @b,3 @3z,5 f @30,2 -3 @3z,4 u @j,2 -y @3j,2 @4n,5 @b,3 @z,2 @b,6 \
@4y,b s 8 e t @3z,4 @jd,6 @b,3 @3z,5 @jo,4 @30,2 -e @30,4 -3 @30,2 8 e u @io,3 @4n,7 @b,3 @4y,h @z,2 o i p 8 j @5p,3 -27 @r,7 @60,c j @12,4 @qn,7 @5p,3 \
@21,2 @5p,6 @60,c @z,6 @30,4 p 8 k @1o,3 -15 @7z,c @10,7 k @to,4 @lp,2 @on,4 k @1o,3 -z @o,6 d @b,3 -7 @b,7 @z,4 @1z,2 k @8y,3 h i s 8 j @5p,3 -1v @60,j \
@30,7 @51,3 8 j @60,5 @2o,6 @60,5 @20,7 @z,2 @6z,3 @3z,5 s 8 k @1o,3 @3z,2 @1z,b @30,9 @10,2 h @30,3 @1z,3 k @1o,3 @3z,8 @7z,8 @3z,b @1z,3 4 o l 6 p \
@np,3 -4g @np,7 m 9 -elw86 -9 @2,1 @b,6 p @o0,8 @jc,4 e -gd3s6 @ip,2 h @o0,6 p @o0,e @qn,2 h @o0,5 p @o0,l h l 6 s @2c,3 -1u @2c,3 -elwfb -4 @2,1 @2n,8 \
@9,1 -3 @b,2 s @2c,3 -g @2,1 g e -gd3zb @l1,3 @2n,4 @b,5 @2,1 h 6 s @2c,3 -1l @2n,9 -elwmg -8 @2,1 @b,6 s @2c,3 @lc,3 @qc,5 n e -gd46g @2n,2 @2y,3 @b,3 o \
l i p @np,3 -28 @4d,2 @o0,g p @o0,8 @n,4 @o0,b p @o0,e @qn,4 @b,4 p @np,3 @5b,3 @np,4 g @b,3 @2o,3 @b,5 l i s m j @4b,1 -1v @4d,2 @2c,5 @b,3 -a @2,1 h j \
@4o,4 s @2n,5 @2c,6 m k @n,4 @2n,6 s @2n,m s @2n,a @qn,c 2 3 v 5 w 7 8 x @172,3 -5t @133,7 @17d,5 @16j,3 @1ed,4 x @12f,4 x @ip,5 x @17d,g @z,g h 7 8 y a \
b -i2vz6 -15 -i2w6b d @5,2 -3 @5,1 c @b,3 -5 @6,2 @b,4 d c y -i2wdg -e @2,1 h y -i2wkl -4 @2,1 g 8 y @u,3 -z @z,7 @6,3 @z,b -d @2,1 g @z,4 h w f 8 x \
@172,3 -1w @17d,c @30,e @kp,4 x h @j,2 -z @o,3 @1gb,4 @b,3 @z,4 @1ab,5 @z,2 @1bc,3 @4y,5 f 8 y g @3z,9 d @b,3 -6 @b,4 -4 @30,a -3 @3z,4 h @3z,4 @3o,6 \
@b,3 @z,5 @4y,d h 5 z 7 8 10 @5p,3 -28 @1q,7 @b,3 @12,9 10 @12,4 10 @12,4 8 10 @j,3 -10 @60,a @z,b @30,3 @z,5 7 8 11 @7z,8 @1z,f 11 @10,4 11 -i1i05 -3 \
@2,1 h 8 11 @j,3 -11 @o,7 @1z,8 @1a,2 e @z,3 @2y,3 11 @1z,4 z f 8 10 @5p,3 -1y @60,j @30,4 @3z,8 @5p,3 @3z,5 @o,3 @60,c @3z,7 @6z,2 h f 8 11 @1o,3 -17 \
@1z,f @3z,8 @30,6 8 11 @1o,3 @3z,8 @1z,8 @3z,b @1z,3 v 5 l w 7 m x @i1,1 -4k @kq,2 x @1bd,5 @b,2 @kq,3 x @i3,4 7 m y -i1i7a -g @2,1 h y -i1ief -4 @2,1 h \
m y -i2wrq -a @2,1 g @b,5 w 7 n x @1c0,4 x @1c0,5 @b,2 @1bd,3 @b,2 @191,3 7 n y -i1ilk -g @2,1 h y -i1isp -4 @2,1 h @b,3 -a @b,7 l w f @2c,3 -1x @2n,3 \
@nd,5 @2n,a f @2c,3 -g @2,1 h y -i2wyv -4 @2,1 @2n,6 @b,6 w f n x @kd,1 -1m @2c,6 g @b,3 @nd,3 x @sz,2 @2n,2 f @2c,3 -f @2c,4 -5 @2n,4 -i2x60 -a @2,1 i \
@b,5 5 l z 7 m 10 @4m,1 -28 @4o,2 10 @4b,1 -5 @4o,3 10 @21,2 @b,4 @4o,3 7 m 11 @a,1 -f @c,2 11 @n,3 i @b,3 -b @b,4 @n,3 z 7 n 10 @1z,1 -1m @21,2 10 @4o,5 \
@b,2 @4o,3 @b,5 7 n @5a,2 @6,1 d @5,2 7 @5,2 l z f @20,3 -1h @41,2 10 @41,2 @2b,6 @b,5 @4c,2 f m 11 @4z,4 @20,5 @b,3 @n,3 @m,2 z f @1x,3 -15 @28,9 @49,2 \
@b,7 f @28,a 3 v o w p 8 x @16b,3 -4s @kn,5 @11d,2 @16m,4 @1ua,8 @ox,a 8 x @16m,8 -4 @16m,5 @13m,9 x @13m,4 @z,5 p 8 y q b -i4ajm -16 @co,3 @5,1 @cz,3 \
@b,3 -7 @b,7 @lx,a h 8 y r @j,2 -11 -i4aqr e @5,2 -4 @5,1 d @b,3 -6 @6,2 @z,3 @5,2 @mw,b w s 8 x @16b,3 -1x @2p,7 @16m,8 @3b,2 e @30,7 @16m,3 h 8 x \
@16b,3 -10 @16m,a @1al,9 @z,2 @16m,2 @z,6 s 8 y t @2k,2 -17 @2p,7 @b,3 @30,a -i4axw -e @2,1 @ox,6 8 y u @j,2 -10 @o,7 @b,3 @z,f -i4b51 -3 @2,1 h o z p 8 \
10 q @ij,2 -2b @60,9 @iz,5 @5c,2 @iz,3 @pw,c @5p,3 @lx,4 @60,3 e @b,3 @6z,2 @6b,4 @z,d p 8 11 @1o,3 @lx,2 e @kn,5 @b,3 @10,4 @ox,e i 8 11 @1o,3 -12 @1o,7 \
r @z,6 @1z,5 @lx,a z s 8 10 @5p,3 -20 @90,6 e @b,3 -7 @b,7 c 10 @51,4 @30,4 i 8 10 @5p,3 -12 @o,7 @b,3 @z,3 -i4ajn -4 @w,3 0 @w,3 @5x,4 s 8 11 @1l,3 -18 \
@1w,8 @s,1 -7 @2,1 a @2r,3 0 @2r,2 @2q,2 8 11 u @d,1 -l @f,2 @5,2 7 @k,3 @1d,2 @h,1 e v o l w p @m4,3 -45 @mf,6 h @b,3 -a @b,7 p @mf,n p @mf,4 @17h,2 \
@m4,2 @175,4 @mf,8 @1af,4 @m4,2 -g @m4,3 -i2xd5 -5 @2,1 i @mf,5 h @b,2 -4 @2,1 h l w s @2c,3 -1y @2n,9 @19s,4 @b,5 s @2n,n s @2n,5 @2c,3 @2n,6 @19s,3 \
@b,5 s @2n,5 @2c,6 @p2,7 @b,4 o l z p @mg,3 -2b @mg,7 @mr,b p @mr,6 @b,2 m @5,1 7 @5,1 d z p @ma,3 -15 @1s,2 @ml,9 @b,2 @1r,2 p n @6,1 2 @mi,3 @5,1 7 \
@b,1 d l z s @1o,3 -1i @1z,d @8,1 -3 s @1o,2 0 @6,1 e @1t,4 e z s @14,2 -17 @14,1 e @19,4 e @b,3 1 @1f,2 @b,5 1 2 12 @2vb,4 13 9 a 14 -ej3vu -a4 -ej42z c \
@5,2 -2 @5,1 b @b,3 -5 @b,6 c 15 9 -ej4a4 -f @2,1 h 9 -ej4h9 -5 @2,1 g 13 9 d @j,2 -w @o,7 @b,3 @z,2 b @z,8 -e @2,1 g @z,4 h 7 13 e a 14 -gabfu -12 \
-gabmz b @5,2 -2 @5,1 c @b,3 -5 @6,2 @b,4 b 15 e -gabu4 -e @2,1 g e -gac19 -4 @2,1 g 13 e d @j,2 -w @o,7 @b,3 @z,7 c @z,3 -f @2,1 h @z,2 -5 @2,1 h 6 f 13 \
9 g @2k,2 -1t @2p,3 -ekiga @2p,3 @b,3 @3z,l h @u,2 @3z,4 @z,2 -ekinf c @b,3 -6 @b,5 @3z,a -4 @z,2 f 13 e g @2k,2 -13 @2p,7 @b,3 @30,5 -3 @30,5 @3z,2 \
@30,6 13 e h 14 -gbq0a -x @o,3 @5,1 @z,3 h @u,2 -6 @b,7 @4y,b 5 i 7 13 j @5p,3 -26 @21,7 @60,8 @21,4 j @21,4 j @21,5 j @5p,3 @21,4 @o,4 @60,c @z,4 g @z,2 \
@21,3 7 13 k @1o,3 @40,8 @7z,a c 15 k @70,4 k @7z,5 k @1z,8 @o,3 @b,3 @40,2 @5,3 @2a,2 d @z,8 @2y,3 i f 13 j @5p,3 -1v @60,f @30,6 @11,3 @3z,7 @5p,3 \
@60,d @20,7 @z,a f 13 k @1o,3 -14 @p,7 @b,3 @10,7 @3z,4 @5y,3 @30,5 13 k @1o,3 -y @z,7 @7z,7 @4y,7 @z,8 4 5 16 6 7 17 9 -ej4oe -4l @2,1 h 9 -ej4vj -5 \
-ehqb3 g @b,3 -8 @2,1 g @b,3 @2,1 h 7 17 e -gac8e -f @2,1 h e -g8xv3 -5 @2,1 h @b,3 -9 @b,3 -gacfj -5 @2,1 h 6 7 18 9 -ehqi8 -1n @2,1 h 9 -ehqpd -5 @2,1 \
h 18 9 -ej52o -9 @b,6 g 7 18 e -g8y28 -e @2,1 h e -g8y9d -6 @2,1 h @b,3 -8 @2,1 g @b,2 -5 @b,2 16 6 f @2c,3 -1t @2c,7 @b,3 -9 @2y,5 @b,2 f @2n,7 @2c,4 \
@2n,c f @2c,3 -1n @2,1 h 9 -ej59t @2c,3 @b,3 -8 @b,5 @2,1 h f 18 e -gacmo -f @2,1 @2c,6 @b,3 -8 @2,1 h e -gactt -5 @2,1 h 5 16 i 7 17 j @1o,1 -27 -g8xny \
h j @4o,5 @b,2 @21,2 g j @1z,1 -4 @b,1 g 7 17 k @l,1 -e @n,2 @m,2 17 k @i,1 7 @2,1 i k @v,4 i 7 18 j @48,1 -1n @4l,2 @4k,2 @8,3 8 @2,1 i j @4t,3 @k,3 \
@9,1 -f @6,1 c @5,2 8 @5,2 16 i f @1u,3 -1f @3v,2 @1u,2 @3v,2 i @b,3 -a @b,4 -4 @46,2 f @1x,3 -g @1x,3 @4t,5 @b,2 @4t,3 @b,5 i f @28,6 @20,2 @46,4 j \
@44,1 -9 @46,2 @b,5 f @2b,6 k @f,1 8 @2,1 i @g,2 12 @2uk,4 13 9 q @ki,2 -4m @kt,2 @ky,4 b @b,3 -5 @b,6 @ky,3 -ekiuk -f @2,1 @lx,5 h 13 9 r @j,2 -x @o,7 \
@b,3 @z,f -ekj1p -5 @2,1 h p 13 e q @et,2 -14 -gbq7f d @5,2 -3 @5,1 c @b,3 @fx,4 @f9,2 @b,2 @pw,d r @lx,3 @j,2 @o,5 @b,3 -5 @b,7 15 e -gbqek -e @2,1 @z,5 \
h 6 s 13 9 t @2k,2 -1v @2p,7 @b,3 @30,j 13 9 u @3z,a @b,3 @z,b -e @2,1 g @z,2 -4 @2,1 g s 13 e t @3z,4 @2p,5 d @b,3 -6 @30,c h e -gbqlp -5 @2,1 @pw,3 u \
@j,2 -y @4y,6 d @b,3 @z,7 d @z,3 -f @z,7 o i p 13 j @5p,3 -28 @5p,7 @b,3 @jy,4 @1d,2 @ky,d 13 j @5p,3 @21,5 @60,6 @21,2 @2c,6 15 j @21,2 @z,4 @60,3 p 13 \
k q @ki,2 -15 @1o,7 @b,3 @1z,9 @ox,9 i 13 k @1o,3 -z @o,5 @1o,2 @1z,4 @b,7 @qv,a h i s 13 j @5p,3 -1w @5p,7 @60,5 @3b,6 @30,3 @60,3 j @51,2 @3z,4 @60,5 \
@5p,6 @60,c @3z,3 @z,4 -4 @60,2 s 13 k @1o,3 -16 @4o,7 @1z,c k @1z,4 @3z,7 @1o,3 -z @1z,c @3z,8 @1z,3 i k @7z,4 4 o 16 6 p @my,3 -4o @my,7 @n9,b p @n9,n \
p @n9,9 @my,2 @pw,4 @b,7 p @n9,5 @my,6 @b,3 @j3,3 @b,4 i 16 6 s 17 9 -ekj8u -1w @2,1 @2c,3 -4 @2,1 @sj,3 @9,1 -8 @b,3 -ekjfz -5 @2,1 h s @2c,3 @l3,2 \
@2c,3 @lf,3 17 e -gbqsu -9 @2,1 @2n,7 s @2n,m s @2n,g i @b,5 o 16 i p @ng,3 -29 @nr,6 @pw,6 @o2,6 p @nr,5 @ng,5 i @b,3 @oe,2 @o2,6 i p @ng,3 -1o @ng,3 \
@4d,4 @nr,7 @21,4 p 18 @2n,2 @6,1 c @5,2 9 @5,2 16 i s @20,3 -1g @1d,2 @2b,7 @4c,2 @q2,7 s @q2,j @n,3 i s @20,3 -1p @41,2 @20,5 @2b,5 @b,6 s @26,2 -g \
@6,1 d @5,2 8 @5,2 2 12 @2tw,4 13 x @15n,3 -5f @16y,6 d @b,3 @12z,9 x @f3,4 x -g8xgt -5 @2,1 i 13 x @j,3 @g2,4 @o,4 @15y,c @z,6 @d2,4 7 13 y a -i1izv -15 \
@2,1 a @5,2 7 @5,2 15 -i1je4 -2 -i050t d 13 y d @a,1 -i @c,2 @5,2 @h,6 -i1jl9 d w f 13 x @14n,3 -1g @14n,7 @16x,5 @20,h 13 x @14n,3 @2z,8 @16x,c @z,7 \
@j1,3 f 13 y g @2z,4 @5,2 @2i,8 13 y h @2z,4 @5,2 @h,5 -1 @h,1 c 5 z 7 13 10 @3v,2 -1r @40,d 10 @3v,2 -j @40,4 8 @h,7 7 13 11 @a,1 -o @2,1 i 15 -i04to 8 \
@t,3 @b,2 @s,2 i @n,2 @b,3 z f 13 10 @2j,2 -1i @2,1 b @2o,b 10 @2o,e d f @1c,3 -p @1c,4 9 @t,3 @1n,4 h @b,5 v 5 16 w 7 17 -g8xny -49 -g8xv3 c 17 x @6,1 8 \
@13f,4 7 17 -i057y 2 -i05f3 d @5,2 7 @5,2 w @12v,3 -17 @12v,6 d 7 18 -i05m8 2 -i05td d @5,2 8 @5,1 c 16 w f 17 x @d4,3 h @cg,2 @8,3 8 @cp,2 @8,2 f 17 \
-i1jse @1h,2 c @5,2 8 -i1jzj d w @121,3 @1h,8 f @1h,9 d 5 16 z @2i,3 -1t @2i,4 8 @16,2 @b,3 3 @2t,7 z @2i,3 -17 @2d,2 @11,5 7 -i05m9 3 @2,1 k 16 z f @p,2 \
-15 @u,3 @26,2 @5,2 @b,3 @3y,4 @b,4 z @26,3 -18 @26,7 f @13,1 2 @2,1 l 12 @2ik,4 13 x @ub,3 -4j @ab,7 @um,7 @am,9 i @bl,4 h 13 x @um,9 @5,2 @um,6 -gbq0b \
-2 @w,3 -2 @bi,7 p 13 y q @7j,1 -16 @88,2 @5,2 @a0,6 @bi,4 r @8u,2 -i2xkb a @5,2 7 @5,2 @8u,5 w s 13 x @t8,3 -1h @sk,2 @1m,2 t @3,1 7 @2,1 a 15 x @s9,1 \
@1r,2 @2n,5 @e8,3 u @g,1 -10 @i,2 @5,2 @n,2 b @n,4 @sy,2 @n,5 s 13 y t @1q,1 -17 @1s,2 @5,2 8 @1x,4 @2e,5 u @a,1 @2e,3 @5,2 @2e,2 b 15 -i2xyk @h,3 o z p \
13 10 @3a,2 -1u @3a,2 @3e,2 @cp,3 @c6,4 @3c,3 @e,3 7 @bg,5 p @c3,g @b,6 z s 13 10 @2d,2 -1j @1w,2 @20,2 @r,6 10 @9,1 -j @2,1 @r,6 s 13 11 @a,1 @1e,a @n,8 \
e v o 16 w p 17 @bs,1 -4d @bs,1 c @5,2 8 @5,1 d p @bx,3 @bs,2 @bx,6 @q7,3 -18 @bs,2 @nw,5 p 18 -i1k6o @bx,4 @5,1 8 -i1kdt d 16 w s @16,2 -1i @16,2 @1b,5 \
s @1b,b @p7,3 -18 @p7,7 s @1b,3 @16,2 @1b,5 o 16 z @2c,3 -1u @11,4 7 @5,1 e @2n,6 -i1jsf 8 z p @bv,2 -v @29,5 @5,2 p @c0,3 m 16 z @23,3 -16 @23,7 s @x,1 \
2 @2,1 m z @1x,3 -w @1s,1 e -i1k6p 8 s @3,1 f @2,1 m"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block081
