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

/-! Deterministic central-range partition subtree with 3688 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block084
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (7 / 16), (642857142857 / 1000000000000)], ![(5067 / 6400), (1 / 2), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11265, String.intercalate " " [
  "1v 1 f w 2 49tc17q3 6dp3394w 0 1iz 1z4 1 t 1s 2 8dh6b0qn cre66i9s 0 f33 jr4 1 1l 3k 2 22llutuh 36ujjmkg 0 tzj 13i8 1 35 74 2 44fizqcr @r,1 2 1niy52t5 \
2jvmu3nk 2 8bxsv629 @o,2 1nsf 270g 2 11l6p4xb 1lf9rta8 0 c15 fsw 1 37 74 0 uct 13i8 0 1oiz 270g 0 1ow9 270g 1 69 e8 2 uge49t5 19xtf1ts 2 23r4xpur @19,1 2 \
8fs8gsr7 @x,1 1 6b e8 2 8e8v0y2t @6,2 6d e8 2 129ettlh @13,1 2 8hblwnfl @9,1 2 8iuzci3z @c,2 1n 3k 1 39 74 1 3b 74 0 fgd jr4 0 uq3 @1f,2 1p9j @1f,2 1pmt \
@3,2 v3d @9,2 cef fsw 0 1qdd @1o,2 6f e8 2 1qr8d615 @2i,2 8mpey4sx @16,2 8l61ia4j @3,2 253l7373 @1u,2 uzrtmch @20,2 8o8sdzhb @9,2 12xmyi9n @1o,2 4ci8jyer \
@36,1 1 6h e8 1 6j e8 2 13lv36xt @c,2 vj5iyvt @l,2 8qjujrhv @l,2 8s37zm69 @3,2 4f752p3f @3r,2 8tmlfgun @6,2 1rtzrv3t @1c,1 1 6l e8 1 6n e8 1 v 1s 1 1p 3k \
1 3d 74 1 3f 74 1 1r 3k 1 3h 74 1 3j 74 0 1 2 3 4 5 6 7 8 9 a -epzyr 1lk -eq0d1 p @5,2 -7 @5,2 9 a -gh7ir -e b -gh7x0 p -gftjp c @8,2 -j @8,3 -gh845 d 8 \
9 c d -eom6v -10 @2,1 f e -eoml4 a -eoms9 d c d -eq0rb -j @b,6 c 9 c f -gftqv -q @2,1 f e -gfu54 a -gfuc9 d @b,3 -k @b,4 b @b,1 c 7 8 g @20,2 -2r @25,6 q \
g @1x,2 -f -gh7x1 p @5,2 -7 @5,1 q 8 g c @1n,1 -n @1l,2 p @1w,3 @1v,2 e -eq15k @8,3 g c f -gh8bb -r @2,1 @1t,8 @9,1 -j @b,7 6 7 h 9 a i @1f,1 -37 @2,1 e \
@3j,2 b @3r,1 d @1p,2 -k @8,2 q @3r,1 c 9 a j @a,1 -r @2,1 f b -gftck @k,4 @b,2 -l @b,3 @v,4 h 9 c i @3e,1 -z @3r,8 @b,2 @3r,7 d 9 c j @a,1 -r k @d,2 \
@2,1 9 @f,2 2 @q,3 @e,2 -l @2,1 g @11,4 e 7 h @46,3 -2v @2c,4 @2k,4 @49,2 g @26,3 -f @26,5 @h,4 -l @8,2 r @8,2 h g c i @3z,1 -10 @23,7 @b,3 -k @4c,4 @b,3 \
g @20,3 -s @n,6 e c j @l,1 -l @n,4 c @n,2 l 5 6 8 9 m d -eomzf -3s @2,1 f n -eondo a -en90d c @b,3 -i @b,5 -eonkt c 9 m f k -gfujf -q @2,1 a @5,2 5 @5,2 \
n -gegd8 0 f -gegkd d @2,1 f m f @c,1 -y @2,1 f n -gfuxo a @d,2 8 g @19,3 -1d @19,7 @1k,b g @10,3 @1j,2 @10,4 -gfv4t d @b,3 -j @b,4 b @b,2 6 h 9 m i \
@24,2 -1t @2,1 9 @5,2 6 @29,3 i @2a,2 @2,1 g i @1z,1 -3 @2,1 g m i o @g,1 -z @n,2 @5,2 @n,4 @17,1 0 @k,2 @2w,2 g 9 m j k -gefyz -16 @18,3 p -gefyy 6 \
-geg63 d @8,1 -3 n j @1b,4 j @1b,5 j @1b,b @n,2 1 @2,1 f @n,2 -2 @4a,2 h g m i @h,1 -1u q @32,2 @1x,4 1 @34,1 c @e,3 @3f,8 g m j @o,2 -r @1f,2 @5,2 @2q,5 \
1 @1c,2 @2q,3 m j @c,1 -10 @2,1 g @4m,4 e 5 6 r 8 9 s d -en97i -3w @2,1 g d -en9en -3 @2,1 f s @8,1 -9 @5,1 d 9 s f -gegri -1 @2,1 g f -gegyn -3 @2,1 g \
@b,3 -9 @2,1 f @b,5 8 9 t d -en9ls -1i @2,1 g d -en9sx -4 @2,1 g @b,3 -9 @b,4 -3 @b,2 9 t f -geh5s -h @2,1 g f -gehcx -3 @2,1 g @b,3 -9 @b,4 -4 @b,2 r 8 \
g s -eonry -1t @26,1 c @5,2 7 -eonz3 d g s @2a,2 @1u,1 d s -gfvby 6 @5,2 8 g t @1l,1 -12 @1l,2 c @1w,3 @1v,2 @5,1 d @1f,4 -1 @1q,8 @1p,2 @8,2 d @8,2 6 r \
h 9 s i @1e,1 -29 @3d,2 i @3o,5 @b,2 @3o,2 g @b,5 9 s j @a,1 -h @c,2 j @n,5 @b,2 @n,3 @b,5 h 9 t i @1o,1 -1j @1y,2 i @1y,5 @b,2 @3o,3 @b,2 @3o,3 9 t j \
@a,1 -g @c,2 j @n,2 -gd2sh g @b,3 @n,3 @b,3 @4b,3 h @2c,4 -1w @2c,7 @46,2 -9 @46,2 @26,4 @6s,3 @2h,6 @2g,2 @h,2 h @20,4 -13 @2b,8 @1n,2 @8,2 @49,3 @1x,4 \
@6j,2 h @1x,5 @b,3 -a @b,7 4 5 u 7 8 v a -erej7 -7w @n6,3 @5,1 @n6,3 v @n6,4 q a -gim37 -8 @n6,3 v @my,2 -m -eq15l p @5,2 -6 @5,2 v c @hn,1 -e e -gh8pk p \
@il,3 @ik,2 -gh8pl r 7 8 w @19,2 -2h -erexh q @1e,3 @5,2 w @19,2 -g -gimhh @1e,3 -7 @5,2 8 w @1e,9 q w @16,2 -f @16,1 q @5,2 -7 @5,2 u 7 h @2f,3 -2y \
@2f,4 @pl,3 @2q,5 r @2q,5 h v @ks,3 -m @k5,3 @2i,1 @l3,4 @2i,2 @8,2 q -gh8wp d v @kp,3 -s @kp,7 @l0,5 g @v,5 7 h @2x,3 -2w @1w,5 @2x,2 @b,3 @1w,6 @b,1 r \
h @2x,3 -n @43,2 @5,2 -8 @5,2 @38,4 @19,2 r @1w,2 @8,2 -l @e,2 l 5 u 8 v @kj,3 -3g @kj,6 d m d -eq1jv -j @2,1 @b,3 b @ku,2 v @kj,3 @gr,2 @g8,5 @ku,c 8 w \
m @x,1 -1f @x,2 q @18,3 @17,2 n -eq1y4 @8,3 w m f -gh93v -s @2,1 @15,7 @8,1 -j @8,2 q @8,2 u h v @iv,3 -1v @hz,7 @b,3 -k @1r,7 v @im,3 -s @n,4 @c,3 @b,3 \
@n,2 @b,6 h w m i @1n,1 -1g @1x,4 @o,4 @b,2 -k @b,7 w @1b,5 @1n,3 c @1b,4 @l,1 -l @n,4 @b,3 5 u r 8 v @hm,2 -3x @hm,1 @hr,6 v @dg,2 -1 -gfvj3 @hr,3 7 \
@5,2 8 v t -eoo68 -13 @hj,2 @5,2 7 -eoodd d v @d4,2 -1 @d3,2 t -gfvq8 7 @5,2 r 8 w @16,2 -1f @16,2 @1b,5 w @1b,b w @1b,3 @16,2 @1b,5 w @16,2 -1 -gfvxd \
@1b,4 @5,2 u r h @2c,3 -1v @11,4 6 @5,1 e @2n,4 @ke,4 @1c,3 h @2c,3 -13 @2c,7 @2n,5 e @5,2 @2n,4 h @2c,3 -1h @16,2 @10,5 @2n,a e h @2c,3 -14 @2c,6 e \
@2n,4 @1m,5 @b,2 3 4 x 6 7 y 9 a z @di,1 -8h @11a,8 @b,2 @11a,5 c @b,2 9 a 10 -i8f2r -s @2,1 f b -i70wk b -i713p e @b,3 -m @b,4 c @b,1 d y 9 c z @118,2 \
@zk,2 a @5,2 6 @11d,3 z @e3,1 1 @2,1 g z @dv,1 -2 @2,1 f c z @m,2 o @11x,3 a @em,2 1 @zm,2 9 c 10 k -i71av -s @2,1 9 @5,2 6 @2,1 a e 10 -i71p4 2 @2,1 f \
10 -i71w9 -2 @2,1 g c 10 o @g,1 -11 @n,2 @5,2 @n,4 @m,2 @k,2 d @k,2 7 y g @3c,3 -3d @12g,8 @3n,8 @b,2 g @3n,7 -i8fh0 @3c,3 @3n,5 g @b,3 -i8fo5 d y g \
@30,4 @12j,8 z @12j,9 @2l,3 q @38,4 @5,2 @2l,6 @2k,2 c 10 @9,1 -l @2,1 f @b,2 c @b,1 e 6 7 11 9 a 12 k -i70ib -3d @1x,1 9 @5,2 6 @5,2 @5p,2 3 @2d,3 12 \
@2d,5 @60,4 9 a 13 @o,2 -t @2,1 a @t,3 @2,1 @t,5 e a 13 @r,1 -n @t,6 e 11 9 c 12 @5m,2 @54,3 @5,2 7 @5,2 e 12 @5r,3 g 12 @5r,2 -i5nbt f c 12 @5r,7 @n,4 \
@36,3 e 9 c 13 @10,2 -t @3j,2 @6w,6 13 @15,4 13 @13,1 -3 @2,1 h c 13 @10,2 -13 @i,2 @6w,8 @15,2 7 11 g @3i,3 -31 @66,4 d @3t,7 @6h,4 @66,1 e g @3c,3 -t \
@n,6 @3n,6 @b,4 @n,2 11 g c 12 @61,2 @30,2 a @66,4 @30,6 c 12 @9,1 -m @2,1 g @66,5 g c 13 @3a,2 @q,2 f @2l,7 @e,3 @q,8 l x 6 y 9 m z @15z,3 -3w @15z,2 \
@5,2 -4 @5,2 @b,3 -7 @6,1 e @b,5 n z -gegd8 -c @16d,2 z @16d,5 z @168,2 @14f,2 @16d,3 7 @5,2 @n,3 @16d,2 @n,5 h 9 m 10 k p -i5niy -18 -i5nq3 e @5,2 -4 \
@5,1 d @b,3 -7 @6,2 @5,2 -3 @5,2 n 10 -i5nx8 -c @2,1 g 10 -i5o4d -3 @2,1 g m 10 o @j,2 -11 @z,2 -i723f -4 @8,3 6 @8,4 @t,3 1 @t,4 -2 @t,2 y g m z @17b,2 \
-1x @17b,2 @17g,6 @2i,9 @n,3 14 @g,1 -11 @i,2 @5,2 @183,6 @pq,2 @20,3 q @1n,1 -s @2,1 9 @5,2 7 @2,1 a @1u,8 @2n,2 h m 10 14 @g,1 -12 @i,2 @5,2 6 @n,3 \
-i72ho 2 @h,1 d 6 11 9 m 12 @3v,3 -1v @46,c @b,6 n 12 @46,4 12 @3d,4 m 12 @3y,3 -12 @o,2 -i5niz -4 o @3,1 6 @2,1 a @q,3 2 @q,4 @29,3 9 m 13 @1f,3 -19 \
@r,4 @8,3 @4x,3 @8,2 n 13 @u,4 13 @33,5 13 @1c,2 -12 @2,1 9 @5,2 7 @1h,3 @3p,2 @h,1 @ai,3 m 12 @44,2 -1i @3h,2 @5,2 @3m,4 @j,4 m 12 @3y,2 -m @43,4 @4q,4 \
@43,1 @h,3 g m 13 q @1b,1 -t @z,3 @1i,2 @z,8 13 @y,3 g @b,2 c @b,2 x 6 r y 9 s z -gegri -40 @16h,2 z @16h,3 h @b,3 -a @b,6 g 9 s 10 -i5obi -h @2,1 h 10 \
-i5oin -3 @2,1 g @b,3 -a @2,1 g @b,2 -2 @b,2 y 9 t z @r4,1 -1k @16f,2 z -gd2sh @18y,4 @b,2 @16q,3 z @19l,3 h 9 t 10 -i5ops -h -i4a5c h 10 -i4ach -4 @2,1 \
h @b,3 -a @2,1 h 10 -i5owx @b,3 r y g @2c,3 -1y @2,1 h @2c,5 @194,2 -a @5,1 e @26,4 -1 @26,4 @2h,2 h s @2g,2 @5,1 d y @20,4 @19l,3 @20,2 @18q,2 h @2b,b g \
@2b,4 @20,4 -3 @2,1 g t @2a,2 @5,1 e 6 r 11 9 s 12 @1f,1 -1w @46,2 12 @46,5 @b,2 @46,3 @b,2 @46,3 9 s 13 @4t,4 13 @n,2 -i49y7 @2c,3 -b @7,1 @lz,3 t 12 \
@3y,1 -14 @40,2 12 @3n,1 -3 @40,3 12 @1q,1 -b @20,2 @b,5 9 t 13 @l,1 @4n,3 @b,2 @29,2 6 @5,1 e r 11 g @1a,2 -1j @1a,2 @5,2 6 @5,2 @b,3 -1 @b,7 11 @34,3 \
-14 @34,2 @5,2 7 @5,2 @b,3 -1 @b,7 4 x u 7 y @1a1,3 -7w @1v2,5 @1va,7 e v @sg,3 -u @ln,6 d a @mk,2 @8,2 s @lv,2 y v @sd,3 -11 @1a7,8 @so,4 @1a7,5 e v c \
10 -i8fvb -t @2,1 @lb,3 b @lm,3 @b,2 -m @b,4 @lm,3 7 y @1aj,3 -30 @1cf,6 r w a -i9tn7 -g -i8fh1 s @5,2 -9 @5,2 y w @1o,3 -n @1o,4 c -gh8wp e @1am,2 -m \
@8,2 s @1au,2 w @1w,7 -i8g9k @1l,3 c @8,1 -n @8,2 t -i8ggp e u 7 11 v @q1,3 -3h @pe,7 @3r,2 -n @3r,5 v @py,3 @4b,7 @tw,8 @qw,3 f 11 v c 12 @1l,1 -12 \
@3g,7 @b,3 @3r,8 v @pp,3 -u @pp,4 @ze,2 @q0,3 @2j,2 @n,6 f 7 11 w @29,2 -34 @43,6 t @b,3 -h @6,2 @4e,5 11 w @1o,3 @11,4 @3m,1 @1c,4 @3u,7 w @1l,3 -v @2,1 \
h @1l,5 @k,2 -o -i8g9l t l x u y v m z @ne,1 -3k @1c8,6 e @b,3 -l @b,7 v m 10 @i0,1 @ii,2 g @iv,2 b -i72ot e @b,3 -l @b,7 y w @10,3 -1i @10,4 @1c8,2 e m \
z -gh93v -m @1cj,6 e w @1b,8 c @10,1 d @1b,8 @b,2 e u 11 v m 12 @c,1 -1y @e,7 @b,3 @kd,4 @b,4 v @kp,3 @1c,6 @l0,9 @b,1 d @n,2 11 w @10,3 -1k @2,1 h @1b,8 \
-n @b,7 w @10,3 -u @n,8 @b,2 @n,5 @1b,3 x u r y @1cv,3 -43 @jd,2 @1d6,7 @fa,5 -i72vy @fa,3 y @1cv,3 -14 @1cv,7 v @fa,a r y @1cv,3 -1j @1d6,6 e w @16,2 -2 \
-i7333 @1b,3 7 @5,2 y @1d6,4 @1b,3 @1d6,6 @1b,5 -i73a8 6 @5,2 u r 11 @2c,3 -1y @2c,6 f @2n,7 @hx,3 @bq,3 @11,2 -15 @2c,7 @2n,c 11 @2c,3 -1k @1b,4 @2c,3 \
@b,3 @3y,5 @b,3 11 @2c,3 @1b,2 f @k8,3 @5,2 @2n,7 @1b,3 f 15 2 3 16 @2co,4 17 d k 18 -ena02 -a1 -elvmr c @5,2 -3 @5,1 @b,3 -elvfm -6 @b,7 19 d -elvtw -e \
@2,1 g d -elw11 -3 @2,1 g 17 d o @j,2 -y -ena77 d -ena03 -3 @8,3 6 @r,2 @w,3 @d,1 c @w,3 -d @w,7 9 17 f k 18 -gd2zm -16 -gd36r d 18 -gehk2 -3 @5,2 @b,3 \
-7 @b,3 @5,1 @b,3 19 f -gd3dw -d @2,1 g f -gd3l1 -4 @2,1 g 17 f o @u,2 -y @z,5 -gehr7 @27,3 @6,1 @z,4 @1a,4 @z,3 -e @2,1 h @z,5 8 @2x,3 q @2s,1 -1u @2,1 \
a @5,2 6 @5,2 19 d -enaec -1 @2,1 @2o,3 -4 @2,1 h 17 d 14 @g,1 -y @i,2 @5,2 @n,a -enalh -4 @2,1 h @2c,3 q @1w,2 -16 @27,1 c -gehk3 -2 @8,3 6 @2f,2 @8,1 \
-3 19 f -gehyc -1 @2,1 @35,3 -3 @35,4 14 @g,1 -y @2,1 a @5,2 6 @5,2 @n,5 h f -gei5h -4 @2,1 h 6 h 9 17 i @4j,3 -2a @3f,1 c @4j,5 @b,3 -6 @b,4 -2 @5,2 19 \
i @4u,4 i @1p,5 i @4j,3 -z @4j,7 o @5t,6 @4u,5 @z,a 9 17 j @6t,7 @1z,7 @6t,9 j @10,4 j @1z,5 j @1o,3 @1z,f @z,f @5i,3 i @5a,3 -1w @5a,2 @7u,5 @b,3 @30,6 \
@b,2 @3z,d @5j,2 -z @5o,8 i @5m,1 0 @5o,2 @n,2 @8h,2 @1n,3 j @1c,3 -17 @1c,2 @6x,2 @75,4 @4k,8 @2l,4 h @2l,2 @x,3 17 j @1f,2 -10 @1k,8 j @1k,2 @n,7 5 6 \
1a 8 9 1b d -elw86 -4j @2,1 g d -elwfb -4 @2,1 h @b,3 -9 @b,7 9 1b f -gd3s6 -g @2,1 g f -gd3zb -4 @2,1 g @b,3 -9 @2,1 h @b,4 h 8 9 1c d -elwmg -1l @2,1 g \
d -elwtl -4 @2,1 g @b,3 -8 @b,6 h 9 1c f -gd46g -g @2,1 g f -gd4dl -4 -gbpt5 h @b,3 -9 @b,5 @2,1 h 1a 8 g @2c,3 -1v @2n,f -3 @2,1 g @2c,4 @2n,7 h @2n,5 \
@b,3 -3 @2y,2 8 @2c,4 @2n,7 h @b,3 -9 @2,1 h @b,5 g @2c,3 -h @2,1 h @2c,5 @b,3 -a @b,7 6 1a @4o,3 i @1o,1 -2b @4d,2 i @21,5 @b,2 -a @b,7 9 1b j @2o,4 j \
@n,5 @b,2 @5b,3 @b,5 @4o,3 i @1o,1 -1m @1q,2 i @4m,1 -5 @4o,3 @b,2 @4o,2 h i @21,4 9 1c j -gbpm0 -h @2,1 h j @l,1 @5b,4 j @n,4 @b,5 1a h g @2c,3 -1x \
@20,2 @2c,2 @4d,3 @b,3 @20,3 @2n,5 g @2c,3 -h @2c,7 @2n,c g @2n,5 g @2c,5 @2n,b g @2c,3 @5b,2 i j @n,5 @b,2 @5b,3 @b,4 i 16 @2ex,4 17 d 1d @jx,1 -58 \
@jz,2 @5,2 @k4,2 b @k4,8 -3 @2,1 @le,3 1e @g,1 -z @i,2 @5,2 @kr,4 @m,2 @h,1 d v 17 f 1d @cd,1 -q @cf,2 @5,2 @js,e 17 f 1e @er,4 @5,2 @n,4 @d6,2 @h,1 d 8 \
w 17 d -eookj -1f @1i,1 g @1i,2 9 @1i,2 @b,3 -i @2,1 @b,3 a @b,2 w 17 f @y,1 -r @2,1 g @10,2 a @10,2 17 f -gfw4j -j @2,1 h @b,5 u h v 17 i @2d,2 -1w \
@2i,4 7 @gm,5 @2i,3 i @o,1 -3 @2,1 @h9,3 @2d,2 @fp,2 b @2i,a v 17 j @10,2 @1v,2 @15,7 @i,2 j @j,2 @gr,4 @x,2 -11 @12,b e h w 17 i @b,1 -1h @2x,4 b @2x,3 \
i @2v,1 -k @b,1 @2x,5 e w 17 j @a,1 -s @c,7 @b,3 @n,2 @y,5 e 5 u 1a 8 v 1b d -enasm -46 @2,1 h @f9,7 @9,1 -9 @2,1 g d -enazr -3 @2,1 g v 1b f -geicm -h \
@2,1 @hl,6 @b,3 -9 @b,3 -geijr -4 @2,1 h 8 v @ey,3 -1m @f9,i v @f9,e @al,3 @hw,7 w 1b @29,1 -1x @26,1 d @5,2 8 @5,2 w 1b @1x,1 0 @1u,1 d @5,2 7 @5,1 e 8 \
w 1c -enb6w -16 @1l,2 @2,2 h @8,2 -9 -enbe1 d w 1c -geiqw 0 @19,1 d @5,2 8 -geiy1 d u 1a h v @dp,3 -1w @e0,6 h @1a,2 -a @5,1 e v @dj,3 -1 @dj,2 @g,2 \
@1o,3 @e,2 @30,3 @da,2 -16 @da,7 1c @2z,2 @1l,2 v @6,2 @1r,4 @5,1 8 @5,1 e 1a h @2u,3 -1i @2p,2 @2u,5 @b,3 -1 @b,7 h w @v,2 -16 @2r,5 @10,2 @b,3 -1 @6,2 \
@b,5 3 16 @25i,4 17 z @u2,3 -5p @ud,j z @qt,4 z @qt,5 z @u2,3 -10 @o,7 @ud,5 e @5,2 -4 @5,2 @z,3 @116,3 @z,5 9 17 10 k 18 -i4ajm -17 -i4aqr d @5,2 -3 \
@5,2 @b,3 -6 @b,7 19 10 -i4axw -e @2,1 h 10 -i4b51 -3 @2,1 h @z,2 o @j,2 -11 @o,7 @b,3 @z,3 -i4ajn -3 @w,3 0 @w,4 -4 @w,2 y g 17 z q @2h,2 -1y @um,6 @8,1 \
@um,2 e @um,2 @2u,b @w6,2 @3t,3 @uh,2 @dv,2 @um,3 @ef,4 @n,2 @um,3 @3h,5 g 17 10 q @27,2 -18 @27,1 e @27,1 -4 q @3,1 7 @2,1 a @2c,6 @37,2 @n,2 14 -i5p43 \
-l @2,1 b @5,2 6 @5,2 19 @j,2 @h,1 e 6 11 9 17 12 @4d,3 -1x @17,4 k @17,5 12 @17,3 i 12 @3j,4 @q,2 o @g,1 -11 @i,2 @5,2 @n,4 @1a,4 9 17 13 @10,2 -s @d,2 \
@15,4 @1s,6 @h,2 @u,2 -l @z,c 11 g 17 12 @37,2 -1j @e,2 @3c,6 @j,1 1 @j,1 d @h,2 14 @10,2 @34,2 @2,1 7 @e,2 a @x,2 g 17 13 @r,2 @1w,2 b @2,1 6 @f,2 b \
@1t,4 @41,2 @b,1 h @b,5 x 6 1a y 9 1b z @d6,1 -48 @d8,2 z @h4,5 @b,2 @r2,3 @b,5 9 1b 10 -i4bc6 -h @2,1 h 10 -i2wyv -3 @2,1 h @b,3 -a @b,3 -i4bjb -4 @2,1 \
i y 9 1c z @tn,1 -1o @2,1 i z @tp,5 z @r2,4 @b,4 i 9 1c 10 -i2x60 -h @2,1 h 10 -i2xd5 -4 @2,1 i 1c @8,1 -a @5,1 d 1a y g @26,3 -1i @26,6 i @b,3 @wt,3 \
@a,2 g 1b @20,1 0 @1x,1 e @5,2 7 @5,2 y g @1r,3 @g6,3 z @112,3 i @ep,2 -a @f0,2 g 1c -i4bqg 1 @1l,2 @5,2 8 -i4bxl d 6 1a 11 9 @12,2 -1w @3f,1 d @17,5 9 \
1b -i2wrq 1 @b,5 @5,1 e 11 9 @2m,2 -16 @11,3 @5,1 8 @5,2 @b,3 @1c,2 e @5,2 7 @5,2 1a 11 @2i,3 -1k @2i,7 @2t,8 8 @5,2 11 @2c,3 -17 @10,3 @5,1 7 @2c,1 e g \
@1b,6 @b,2 @5,2 16 @1v9,4 17 z @qz,2 -51 @qk,2 @ur,6 @qk,2 @cj,1 e 17 z @qw,2 @pl,2 a @d5,2 @py,5 v 17 10 1d @89,1 -s @2,1 a @5,2 7 @5,2 19 -i5pic @9i,4 \
10 @9,1 -k @2,1 h @b,2 b -i5pph d y w 17 z @14,1 -1i @qt,7 @b,3 -l @rf,4 @b,3 w @10,3 @1g,2 @10,5 e @b,3 @as,2 @b,6 u 11 v 17 12 @c,1 -1z @e,3 @ap,5 @b,2 \
@p,6 @b,2 v @b1,3 @1c,4 @n,3 f @b,3 -m @b,4 c @cz,3 w @10,3 -1l @10,4 c @20,3 @b,2 @o,2 i @20,5 w @10,3 -t @c,5 @1b,3 @8,1 -n -i5pid u x u 1a y v 1b \
@9m,1 -3x @9m,1 d @5,2 8 @5,2 v @9r,b @pg,3 @og,4 @pg,4 v @6t,2 0 @74,2 @79,5 1a y @pg,3 -1j @qs,2 @pr,7 -i5pwm @1b,4 @5,1 @1b,2 f y @pg,3 -18 @pg,3 \
@1b,4 w @1b,7 @aw,2 e u 1a 11 @2c,3 -20 @9a,7 @2n,a f 11 @2c,3 -18 @w,1 f @2c,5 @b,3 1 @6,2 -i4bqh 7 1a 11 w @s,2 -17 @s,2 @29,4 e w -i4bc7 0 @2,1 m 11 \
@23,3 -t @r,3 8 w @3,1 @5,2 n 2 3 1f @1uz,4 1g d k 1h -ekiga -a6 -ekinf d @5,2 -3 @5,2 @b,3 -6 @6,1 c @5,2 -2 @5,2 1i d -ekiuk -e @2,1 h d -ekj1p -5 @2,1 \
h 1g d o @j,2 -y @z,3 -elx0q @o,3 @b,3 @z,2 @b,3 @1a,3 @z,3 -f @z,4 -4 @z,2 9 1g f k 1h -gbq0a -16 -gbq7f d @5,2 -2 @5,1 c @b,3 -6 @b,4 -3 @5,2 1i f \
-gbqek -f @2,1 h f -gbqlp -4 @2,1 h 1g f o @j,2 -y @u,2 @z,4 @2a,3 @z,3 @b,6 @z,b 8 g 1g d q @2k,2 -1w @3o,3 @30,2 -elx7v @b,4 @3z,4 @b,4 @30,8 @3z,5 14 \
@j,2 -y @j,2 @o,4 c @b,3 -6 @b,7 1i d -elxf0 -e @2,1 @z,6 g 1g f q 1h -gd4kq @3z,4 @5,1 @3z,3 @b,3 @3z,4 @b,3 @30,9 -5 @2,1 i 1g f 14 @j,2 -z -gd4rv @o,3 \
-3 @5,2 @b,3 -6 @6,2 -gd4kr -2 1i f -gd4z0 -2 @w,7 6 @5x,3 i @5m,3 -2c @5m,7 @5x,c i @10,1 -e @12,2 i @12,3 h 1g i @5x,g @z,9 @2x,3 @z,2 @5x,3 9 1g j \
@7w,8 @1z,4 -gbq0b -6 @2,1 b 1i j @s,1 @2v,3 j @7q,5 j o @g,1 -z @2,1 a @5,2 7 @n,d @5f,3 i q @1d,2 -1y @54,7 @b,3 -7 @6,2 @4g,3 @2f,2 @y,3 @2f,5 1g i 14 \
@g,1 -z @2,1 b @5,2 6 @5,2 @n,5 i @41,4 i g 1g j q @22,1 -17 @29,2 @5,2 @29,9 @1a,2 1g j @13,2 -i @2,1 a 14 @k,2 @18,3 @j,2 @h,1 d 5 6 1j 8 9 1k d -ekj8u \
-4a @2,1 h d -ekjfz -4 @2,1 h @b,3 -9 @b,4 -5 @b,2 9 1k f -gbqsu -g @2,1 i f -gbqzz -5 @2,1 h @b,3 -9 @2,1 h @b,2 -4 @b,2 8 9 1l d -ekjn4 -1o @2,1 h d \
-ej59t -5 @2,1 h @b,3 -8 @b,3 -ekju9 -5 @2,1 h 9 1l f -gacmo -g @2,1 i f -gactt -5 @2,1 h 1l f -gbr74 -9 @2,1 @b,6 1j 8 g @2c,3 -1w @2c,7 @b,3 -8 @b,6 i \
g @2c,3 -h @2c,7 @2n,5 @2y,5 i 8 g @2c,3 -1p @2c,6 i @b,3 -9 @b,7 g @2c,3 -h @2c,3 -gbre9 -5 @2,1 i @2n,5 h @b,2 -4 @2,1 h 6 1j @4o,3 i @1o,1 -2c @21,2 i \
@21,2 -gacfj h @b,3 @4o,3 @b,3 @2c,2 9 1k j @5b,3 h @k,1 -4 1k @5,1 8 @e,1 d @4f,3 i @4d,1 -18 @4f,2 i @44,3 i 1l i @1q,1 -a @b,2 @a,2 9 1l @6,1 2 @6,1 c \
@5,2 9 @5,1 d 1j h g @1o,3 -1h @1o,6 i @b,3 -a @40,2 @3z,2 g @1o,2 1 @1o,2 @5,2 9 @1t,3 g 1l @1h,1 -18 @34,1 d @5,2 8 @5,2 @b,3 1 @1f,1 e @b,5 1f @1tb,4 \
1g d 1d -elx0r -4u @2,1 b 1d @hq,2 6 @hv,2 @8,1 -3 @hs,3 -1 @hs,3 -elxm5 -5 @2,1 @ir,3 1e @g,1 -y @2,1 a @5,2 7 @5,2 @n,a i v 1g f 1d @ap,1 -17 @aw,2 \
@5,2 @aw,4 @h7,3 @2,1 h f -gd565 @m2,5 1e @cr,3 a @5,2 @n,c @2,1 h 8 w 1g d 1m @1t,1 -1x @2q,2 @5,2 6 @5,2 @20,3 -2 @20,4 -4 @2n,4 1n @g,1 -z @i,2 @5,2 \
@n,4 @m,2 @h,1 d w 1g f 1m @1n,1 -q @1p,2 @5,2 @el,4 @1t,2 @1o,1 e 1g f 1n @a,1 -j @c,2 @2a,2 @e,2 9 @e,1 @1uh,4 1g i @3a,2 -1x @h,2 @5,2 @fj,5 @2s,3 \
@g5,3 1g i @37,2 @11,3 @3c,4 a @14,2 -1 @14,2 v 1g j @x,2 @20,2 @4h,7 @fd,1 -1 @fd,2 1g j @z,5 @20,5 @e,1 e h w 1g i @2s,2 -1i @x,2 @2g,6 e 1g i @t,3 i \
@b,5 w 1g j @a,1 -r @2,1 h @c,2 a @n,3 @b,2 -k @n,4 @b,3 5 u 1j 8 v @e7,3 -4e @h5,9 -elxta -9 @2,1 i @et,5 v @h5,5 @ei,3 @e7,3 1k f -gd5da @ei,3 @a,2 8 v \
@e4,3 -18 @2,1 i @ef,d -4 @h2,2 v @ef,6 @ee,2 @am,2 9 @am,2 1j 8 w @20,3 -1g @2,1 h d -ely0f -4 @2,1 h 1k @2a,2 @5,1 d w 1k @1t,1 1 -gd5kf d @5,2 8 @5,1 \
e 8 w @1l,3 -19 @1w,8 -ely7k -9 @5,1 d w @c9,3 @ck,3 -gd5rk @1n,3 u 1j @3c,3 @2y,1 -1x @da,4 @f3,2 e @b,3 0 @6,2 @b,5 @2r,3 @11,1 -19 @dl,4 @11,3 @b,3 \
@1c,4 @b,3 e 1j h @2i,3 -1j @10,3 @2i,4 w @1b,6 @b,2 @1b,3 @2c,3 @1b,7 e @b,3 0 @6,2 @b,5 3 1f @1tt,4 1g z @rq,2 -5u @oz,2 @5,2 @oz,2 a 1i z @93,2 @pn,2 \
@pm,2 1g z @rn,2 -j @pe,2 @rs,4 a",
  "@9m,5 9 1g 10 k -i2xkb -p @2,1 a @5,2 7 @2,1 b 1i -i2xyk -2 -i2y5p e @h,2 o @a,1 -j @h,2 @g,2 @e,2 a @e,1 d y g 1g z @qt,2 -1j @1f,2 @qy,6 @qe,3 e 1g z \
@qq,2 @a8,2 @qv,4 @h,4 @1w,3 g 1g 10 q @1b,1 -q @1f,3 8 @1f,2 9 @1t,4 @9,1 -k @2,1 i @b,5 6 11 9 1g 12 @c,1 -1x @e,5 -i1jl9 e @b,3 @p,5 @2f,3 9 1g 13 \
@1e,3 @c,4 @n,1 d @b,3 @n,7 e 11 g @10,3 -1l @2,1 j @20,6 @1b,9 e g @10,3 -r @c,2 -i2xyl a @8,3 -7 @v,2 @8,2 x 6 1j y 9 @7c,2 -43 @o1,1 @8y,6 9 1k -i1jse \
1 -i1jzj d 1k -i2ycu 8 @5,1 e y @ns,3 -19 @m8,3 @5,1 8 @ns,2 9 1l -i1k6o 2 -i1kdt d @5,2 8 @5,1 e 1j y @nj,3 @8y,2 @nj,6 g @16,2 1 -i2yjz e @1b,3 @5,2 y g \
@1b,4 @8y,4 @5,2 g @16,2 1 @16,2 1l -i2yr4 @1b,3 6 1j 11 @2c,3 -1y @27,2 @5,2 @2c,3 9 -i1jsf 1 @2,1 m 11 9 -i1k6p -v @2,1 m @5,2 f @5,2 @t,2 @1u,3 -17 \
@o,2 -i2ycv 8 g @3,1 f @2,1 m 11 g @q,4 @5,2 @q,2 n 1f @1mt,4 1g z @7y,1 -4s @hl,3 @7v,1 @iz,3 @b,3 @hw,6 @b,2 v 1g 10 -i4c4r -r @2,1 @7s,6 @b,3 -k @b,4 \
@63,3 y w @10,3 -1k @iw,7 @1b,9 @ju,4 @10,2 -s @10,3 -i4cj0 @10,2 f @b,3 -l @2,1 j -i4cj1 a u 11 v @7p,3 -1m @7p,7 @b,2 @1x,4 @7g,2 v 1g @h,1 -e @6,1 t 1g \
@b,1 -7 @5,2 11 w @7,2 -17 @7,1 s @5,2 -6 @19,1 t @b,3 @n,6 @b,1 u x u 1j y @h1,3 -47 @h1,7 v @73,b @hc,a e v -i2yr5 1 @2,1 m 1j y @gv,3 -16 @gv,7 w @64,1 \
1 @66,2 y @gp,3 -w @u,2 -gbr75 9 w @u,1 f @2,1 n u 1j 11 v @k,1 -1n @2,1 n @5,2 @6x,2 n 11 @1f,2 -x @j,2 @2,1 g @k,2 @16,2 -m @f,2 @2,1 g 11 @10,2 -a @h,4 \
1 2 1o 4 5 1p 7 8 1q @59k,2 -gy -erexh r @5,2 -8 @5,2 1q @59p,9 r 8 1q c -erfbr -n @59k,2 @5,2 -7 @5,1 r 1q c -gimvr -g @56s,3 @5,1 @59p,3 7 8 1r @16,2 \
-2i @5av,2 -est3p -7 1r @13,2 a @13,2 a -gk0nn @57p,2 s 8 1r @18,3 -erfq1 @18,4 @5,1 r 1r @18,3 -gina1 @18,4 @5,2 1p 7 h @29,3 -31 @11,3 @58q,4 @2k,5 @b,6 \
h 1q @3xw,3 @29,4 @591,3 @b,3 @2k,2 s @b,4 s 7 h @2c,3 -2m @10,6 s @b,3 -h @6,2 @b,5 h @2c,3 @5ac,4 @2c,4 @2n,4 @1b,5 @b,1 s l 5 1p 8 1q @58q,2 -3j -eq1y5 \
r @5,2 -7 @5,2 1q @58h,2 -g -gh9i5 r @5,2 -7 @5,2 8 1r @i,2 -12 @n,7 1r @n,9 s 1p h @10,3 -1k n -gh9i4 r @59p,4 -k @l,2 @1e,4 @3up,2 s @3v0,3 @3uz,2 @u,2 \
h @16,3 -13 @16,7 @1h,5 s @5,2 -8 @5,2 5 1p @7f,3 @56k,2 -3m @56k,2 -eq2cf 7 1q @3qz,2 c @53z,2 -gh9wf @8j,3 @56e,2 -q @56j,4 8 @5,2 1q @3qw,2 -2 @3qw,2 \
@56j,5 @3c,3 @10,1 -1g @2,1 l 1r @x,1 b @2,1 l 8 1r -eoo69 -q -eq2qp l 1r -gfvq9 c -ghaap k 1p @6o,3 @1l,2 -1k @55k,7 @b,3 -2 @3t0,7 h @1o,3 @55v,2 @1o,6 \
@b,3 @58i,2 @b,5 e r h @1u,2 -1i @1u,2 1r -gfvbz c @5,2 h @1u,2 -r @2,1 @1z,3 d @5,2 4 5 1s 7 8 1t @ag,1 -7g @2,1 k 1t @ad,2 @ai,3 -gk0np -7 8 1t @aa,2 4 \
@aa,2 @af,5 1t @af,a 7 8 @z,1 -2l 1u @u,1 u @2,1 k 8 1u @r,2 5 @r,1 s -estw9 -8 1u @o,2 b @8g,2 -gk1g9 -8 1s 7 h @1o,3 -2d @9e,2 @s,1 -8 @1w,5 t @5,2 -9 \
@5,2 h @1o,3 -n @v,2 @9g,5 @b,3 -h @b,6 t 7 h @1x,2 -2o @1x,2 @5,2 a @5,2 h @1u,3 6 @o,4 @2n,2 s @b,3 @z,8 l 5 1s 8 1t m -erg4b -3l @a3,3 @5,1 -6 @5,2 1t \
m -ginob @a3,4 @5,1 @8x,3 8 1u @i,2 -13 -ergil s @5,2 -7 @5,2 1u @i,2 -h -gio2l s @n,3 @5,2 1s h 1t @9h,2 -1m @9m,3 @d,1 @9m,3 @b,3 @9x,4 @b,3 t h @10,3 \
-14 @c,4 @10,2 t @b,3 -i @i,2 @n,3 @b,1 u 5 1s r 8 @9c,1 -3p 1t @7b,1 w @9c,3 1t @9a,1 @9c,3 1t @9a,1 b @2,1 m r 8 -ergwv -14 @h,1 x 8 @e,1 -5 @b,1 x 1s r \
h @u,2 -11 @u,2 @5,2 @8c,4 @u,2 -q @2,1 l 1t @ab,3 m r h @f,1 -15 @z,2 h @9,1 @z,2 y 1o 4 x 1p 7 y @hp,3 -81 @ge,4 @6n,2 s 1q @4g7,3 -i9u1h @4c4,4 @5,1 t \
y @hp,3 @gp,2 s @5,2 -9 @5,1 t 1q @4b9,2 -h -i8g9l s @5,2 -8 @4be,2 7 y @hp,3 -2p @1b,6 t 1r @16,2 -h @1b,8 @i0,5 t @5,2 @1b,3 1r c -i9ufr @1b,2 t @5,2 -9 \
@5,2 1p 7 11 @2c,3 -36 @4eg,5 @11,2 @b,3 @4eg,6 @b,2 @n,2 @4e5,3 @11,3 @5,1 @11,3 @2n,5 u @b,5 7 11 @2c,3 -2s @v,2 @10,5 @2n,5 @1b,7 1r @1b,4 u @2c,5 @b,3 \
@1b,4 @b,1 -a @5,2 l x 1p y 1q @4dq,3 -3n @2,1 h @4fc,6 @5qj,2 @8a,2 1q m 10 -i8gnv -g @2,1 @4d6,7 @8,1 -m -i72hp @4c,3 @o,2 -15 @j7,4 @ji,5 @s,2 -i8h25 t \
@5,2 -9 @5,1 u 1p 11 1q @8,2 -1m @v,2 @d,3 @5,2 1q m -i723f -g @b,4 -8 @5,2 11 @10,3 -16 @10,4 -8 @5,2 @b,3 -h @i,1 u @1b,4 v x 1p r y @ip,3 -3s @ip,7 1q \
@492,3 @48x,2 -i72vz @8v,3 @ih,2 -r @im,7 1q @4bh,2 -1 -i73hd @4bm,3 7 @5,1 f r y @is,2 -1k @ix,3 @x,1 d @2,1 l y @ix,4 m 1r -i73a9 d @2,1 l 1p r 11 1q \
@h,1 -1m @j,2 @5,2 @o,3 @b,2 @17,2 -r @4a6,2 @m,1 7 1q @r,3 m r 11 @19,2 -17 @l,2 @1e,4 m @b,2 @g,1 -r @i,2 @1e,4 m 4 x 1s 7 y 1t @a7,2 -7x @ia,7 1t @7k,2 \
-i @7p,3 -ib87n @7p,2 u y @il,a t 1t @ac,3 -i9uu1 @ac,4 @5,1 u 7 y 1u @16,2 -2s @16,2 @ij,1 -9 1u @13,2 c @18,2 -ib87p -9 y @ig,3 7 @10,2 @bh,3 @5,1 u 1u \
@10,2 -i @10,2 @15,5 1s 7 11 @26,3 -3b @9v,6 u @2h,5 u @5,2 -a @5,2 @n,2 @w,2 @a6,6 @11,2 @b,3 -i @ah,6 u 7 11 @29,3 -2v @v,2 @29,2 @8,3 b @8,1 v @8,1 -a \
@h,2 @p,2 8 @26,7 @2h,5 v @bb,3 @5,2 l x 1s y @jm,3 -3q @iz,3 @tj,3 t 1t @91,3 @a7,2 @ac,5 y @jm,3 -16 @i,1 u @5,2 -9 @5,2 1u @n,4 t m -i9v8b @9z,2 u 1s \
11 @10,3 -1o @10,7 @1b,a v 11 @10,3 -18 @7,2 @10,2 @c,3 @b,3 -j @6,1 w @5,2 -a @5,2 @kc,3 y @k7,2 -3v @2,1 m -i8hgf c y @k4,2 @jt,2 m 1t @8x,5 y @h,1 -17 \
@h,1 z y @k9,2 -i8hup z 1s r 11 @a,1 -13 @c,2 11 @l,1 -5 @2,1 z @b,3 -m @2,1 10 11 @l,1 @n,2 10 15 2 1o 16 @109,4 @3sz,3 -9g @2,1 h 19 -eooys @3sz,3 @b,3 \
-j @3ta,3 @b,1 b -eop5x d @n,2 @3sz,2 -s @3sz,7 @3ta,5 g 19 -gfwis @3qo,3 8 1r @10,3 -1g @10,7 17 @1a,2 @8,2 r @8,2 @k,2 @18,4 @x,4 -gfwpx d 17 @17,2 @8,2 \
r @8,1 e @11f,3 @3rw,3 -1z @1u,6 e @3s7,4 @b,3 @p,1 @b,3 @n,2 j @19,5 @313,5 @b,2 @n,4 @y,4 h 1r @10,3 -1i @10,4 @1x,2 e @1x,2 -l -gfwit s @h,2 @u,2 -f \
@h,5 @15,3 @h,3 t 5 1p 1a 8 1q @3qe,2 -3v @3qj,7 @b,2 @3ne,6 8 @3qo,2 8 1q @3qj,3 @3qb,2 @5,2 9 @5,2 @b,2 -geiqw -1 -geiy1 @3ne,4 @3qg,2 1a 8 1r 1b -eopd2 \
-1h @16,1 e @5,2 8 -eopk7 d @b,2 @1b,5 -gfwx2 @1b,4 1r @1b,a @b,2 @1b,8 e 1p 1a h @2c,3 -20 @2c,6 e @2n,8 @3q1,4 @2c,3 -16 @27,2 @11,5 @b,3 0 @b,7 1a h \
@2c,3 -1j @2c,6 e @2n,6 -geicn 8 h @29,3 -t @29,7 @2k,6 -geiqx 9 16 @zi,4 @8d,2 -4l -eooyt r 17 -eq34z -6 @5,1 s @b,2 @5q,1 -g @67,2 17 -ghaoz -7 @5,2 8 \
1u @i,2 -13 @n,5 -eq3j9 s @b,2 @i,1 @n,5 -6 -ghb39 @zi,4 @10,2 -1n @d,3 @5,1 @10,2 t @1b,7 @5,1 -6 @5,2 h @10,3 -15 @i,2 @1n,4 t @b,2 @n,3 @b,6 5 1s 1a 8 \
1t -eopd3 -3y @2,1 m 1t -gfwx3 c @2,1 m 8 1t 1c -eoprc -t @61,1 e -eoprd 9 1t @3e,1 c -gfxbd m 1a 8 1u @o,1 -14 @q,2 1u @q,3 n 8 1u @l,1 -t @2,1 m 1u @l,1 \
d @n,2 1s 1a h @19,2 -1o @19,2 @5,2 d @5,2 h @16,2 -t @j,1 n @5,2 d @2,1 n 1a h @16,2 -17 @16,2 @m,2 h @13,2 -7 @k,2 @17,2 1o 16 @uu,4 @3cw,3 -53 @2,1 i \
@3d7,7 @b0,2 @c4,4 @b,3 @n,2 @3cw,2 @3ak,2 @3cw,5 f @b,2 -i73oj @3b7,3 -i5pid b y 1r @48,2 -16 -gehyd t @56,4 @ci,3 @k,1 -f @i,1 t @5,2 -8 -i742t @v3,4 \
@3bi,2 -1n @d,3 @5,1 -8 @3bn,2 @b,3 -g @b,4 -7 @b,2 11 @10,3 -18 @7,2 @10,3 @5,2 @b,3 @n,2 @b,6 x 1p 1a y @ap,3 -40 @ap,6 f @b,2 -i5pwm -1 -i5q3r e -i5pwn \
8 y @am,3 -t @40n,5 @ax,4 @3b7,4 -i5qax 8 1a y 1r @ae,1 -17 @2,1 m 1r @u,1 @w,2 m y 1r @5l,2 @2,1 m 1r @l,1 @n,2 n 1p 1a 11 1q @h,1 -1o @j,2 @5,2 @o,2 n \
@b,2 -i4bqh -u @j,2 @5,2 @3aa,3 @n,2 @16,2 -19 @i,2 @m,2 @8,2 @i,1 -7 @k,2 @2,1 f 16 @pr,4 @4v,2 -4a @4v,1 u @5,2 -8 @5,2 @b,2 @3k,1 -h @4v,2 @5,2 -7 @5,2 \
y @9v,3 -18 @n,3 @9v,3 u @b,2 @n,6 @5n,2 v @pr,3 @8,2 -1q @d,7 @1b,4 @4v,1 v @b,5 11 @10,3 -19 @7,2 @c,5 @b,3 -i @6,1 w @5,2 -9 @5,2 x 1s 1a y 1t @4g,1 \
-44 @a3,3 @38,2 -i74h3 n y @9y,2 -u @9y,2 @4h,2 1a y @h,1 -l @e,1 11 y @9w,2 -i74vd 11 @w,2 11 @q,1 -13 @2,1 11 11 @3z,3 12 @b,2 @l,1 -m @2,1 12 @b,5 2 1o \
1f @pq,4 1g d -enbl7 -a0 @2,1 h @2oh,2 9 @2oh,2 @b,3 -i @b,3 -enbzg a @b,2 @n,2 f -gej57 -r @2,1 @2l5,5 d @b,3 -i @b,7 8 1r @10,3 -1h @10,5 -enc6l @1b,a \
@b,2 @n,2 @1b,6 -gejjg @1b,a @b,2 -gejql @pw,4 @2nh,3 -20 @2n5,8 i @n,1 -j @20,6 e @n,2 @2nh,2 -s @24l,8 @2ns,a h 1r @10,3 -1j @2,1 @d,5 d @1b,5 i -gejjh \
a @k,2 j @7,1 -e @9,2 -gd4z1 a 1g @5,1 -6 @e,1 @pw,3 1j 8 1q @2m5,2 -44 @2m5,2 @5,2 9 @5,2 @b,2 @2ma,6 9 @5,2 8 1q @2lz,2 -19 -elyep e @5,2 9 @5,1 d @b,2 \
-gd5rk 0 -gd5yp e @5,2 9 @5,1 d 1j 8 1r @16,2 -1i @16,1 e 1k -encdq @1b,3 @b,2 @16,1 0 @2ky,2 @1b,4 e 8 1r @16,2 -1a @1b,7 @b,2 @1b,8 e 1p 1j h @2c,3 -21 \
@11,7 @b,3 @1c,5 @2mf,3 h @2c,3 @263,4 @11,4 @b,2 @2nf,3 e -gd5rl 8 1j h @29,3 -16 @s,2 -gd5db 9 1r @3,1 @5,2 n h @20,3 -w @u,2 @o,1 9 1r @3,1 f @2,1 n 1f \
@ph,4 @84,3 -4q @84,6 e 1g @8,1 -j -enbzh s @h,2 @5h,1 -f @5h,1 s @5m,4 @pn,3 1g -eoq5n -14 @i,1 r @5,2 -5 @n,2 @b,2 @n,5 -gfxpn -5 @69,2 @pn,3 @d,2 -1p \
@10,6 t @1b,5 t @b,5 h @10,3 -17 @c,7 @1b,5 @b,5 u 5 1s 1j 8 1t @64,2 -48 -enckv e -encdr 9 1t -gejxr e @2,1 n 8 1t @5v,2 -w @5v,2 -encs1 a 1t @3n,1 d \
@2,1 o 1j 8 1u @o,1 -16 @2,1 n 1u @q,5 1u @l,1 -w @2,1 o 1u -gekc1 d @2,1 o 1s 1j h 1t @4w,1 -1q @j,1 o @5,2 @53,4 @16,2 -w @4v,2 @5,2 @50,3 1j h @16,2 \
-17 @n,2 @1a,2 h @10,1 -9 @2,1 13 1o 1f @pn,4 @2g5,3 -59 @bk,6 f @b,3 -l @2,1 j @ay,2 @k,2 -i4c4r -f @2eq,2 @2ev,5 y 1r @47,3 @i,1 @3w,4 @5,2 @b,2 @n,5 \
-i5qp7 @n,3 @pb,3 @d,2 -1p @2ff,2 @2fk,5 @1b,5 @b,6 11 @10,3 -19 @c,6 v @b,3 -g @6,2 @b,5 x 1p 1j y 1q @3u,1 -4b @3w,2 1q -i4cxb e @2,1 n y 1q -gbr75 -w \
@2,1 n 1q @2f4,3 o 1j y @9m,2 -18 @n,2 @k,1 f y @9g,2 -9 @4g,2 -i4dbl f 1p 1j 11 1q -i2ycv -12 @g,1 o @i,2 11 @u,1 -9 @2,1 13 @e,2 @9,1 -m @2,1 14 11 @o,1 \
@2fb,2 14 1f @o8,4 @3s,2 -4f @7o,2 @8r,7 @3s,1 @39,4 @5,1 -7 -i5r3h v y @8g,3 -19 @n,6 u @b,2 @i,1 -g @i,1 @n,3 -6 @n,2 @o8,3 @8,2 -1s @10,5 @3m,2 @b,3 \
@3x,2 w @5,2 -8 @5,2 11 @10,3 -1b @v,1 w -i5qp9 -8 1u @3,1 f @2,1 p x 1s 1j y @3l,1 -3k @2s,1 13 y @3k,2 @2u,1 13 1j y @7v,1 -l -i5rhr @b,3 -8 @b,2 @n,2 \
@3f,2 -14 @3f,4 @n,2 15 @b,3 -n @2,1 15 @a,2"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block084
