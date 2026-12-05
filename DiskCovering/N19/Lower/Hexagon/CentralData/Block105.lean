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

/-! Deterministic central-range partition subtree with 3099 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block105
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (9 / 16), (803571428571 / 1000000000000)], ![(87 / 128), (5 / 8), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9528, String.intercalate " " [
  "25 2 algl7byh cre66i9s 0 367 4xs 1 j w 2 57njpymh 6dp3394w 0 65r 9vk 1 11 1s 2 5646a3y3 @9,2 c4v jr4 0 2i1 3y8 1 21 3k 0 p6x 13i8 1 41 74 2 2lfxi0n5 \
36ujjmkg 1 23 3k 2 23od9ix5 2jvmu3nk 0 otn 13i8 2 agugvrxb @1c,1 1 43 74 2 ajx7rha3 @6,1 2 5acg8pb5 @13,1 1 45 74 1 47 74 1 13 1s 1 25 3k 1 27 3k 0 6j1 \
9vk 0 cvf jr4 0 pk7 @10,2 1ac4e1nh 1lf9rta8 0 56p 7wg 2 22llutuh @1c,1 2 aejepzwr @2l,2 d8p @i,2 qar 13i8 0 qo1 @3,2 1fb1 270g 2 58t2sumr @2i,2 1fob 270g \
0 1g1l @9,2 2msdrdzh @29,1 0 1gev @9,2 ak1 fsw 1 49 74 2 r w 2 2o4u0rbt @f,2 ogd @1i,2 5d1crfzt @u,1 2 5bhzblbf @3,2 24r4o7zt @2u,2 1ekh @x,2 apb0synf \
@1l,2 1e77 @6,2 aque8tbt @2u,2 auotug0r @3,2 aw87aap5 @3,2 25tw2x2h @l,2 1dtx @f,2 2phaa4o5 @3r,2 81 e8 1 83 e8 2 5e6vuc03 @3f,2 85 e8 1 87 e8 2 5fq9a6oh \
@1c,2 63 74 2 26d9s9lt @2x,2 axdqd6pf @10,2 2q5ietcb @1x,2 85hahqrh @1i,2 21mz0s5p @10,2 89 e8 1 4b 74 1 4d 74 0 a6r fsw 0 1h5f @2u,2 87mhoii3 @l,2 \
44cjmy6p @3c,2 1 2 3 4 5 6 7 -2d7e4 23s -44ey4 25 7 -2d7zk -1a -430z4 26 6 7 -2elyk 4 @b,1 28 @b,2 -1b -44fjk 2a 5 6 8 9 -430do -20 @2,1 1n 9 a -41lt8 o \
b -5std8 16 @2,1 v a @c,1 -c @5,1 17 8 9 c -41mem -49 -41msw h c -430z2 17 @5,1 i 9 c a @c,1 7 -5stym 17 a @a,1 -q -5rfsg 18 @b,3 1 @b,1 18 @b,3 -5sucw \
19 6 8 d @16,1 -3g @1x,1 1q d @1c,2 o -5u7xo 19 @5,2 k @5,2 8 d @2i,1 -4g @2,1 1s d @10,3 o @10,1 1a @10,2 -r @10,1 1a c -5u8j2 1 a -431dc k @8,1 1b 4 5 \
e 7 -2bu7n -d4 -431rn 28 7 -2but3 -1e 9 -41nsn 2a @2,1 1o e 7 -2d8s3 -1j -44gc3 2b 7 -2d9dj -1f d -432d3 2d @2,1 1r 5 e 8 9 f -41n77 -3q @2,1 17 @5,2 i \
@5,2 9 a b -408mr -i @2,1 v b g -5rg6p d -5rgdv i @5,2 e @5,2 a h @f,1 -v @o,1 w h @h,4 j @h,4 j 8 9 i f -40985 -5x @2,1 17 f -409mf -r @2,1 18 i f \
-41nsl 2 @2,1 18 f -41o6v @b,3 9 i a b @m,1 -10 @2,1 w b -5q27p e -5rgs5 w a b -3yv1z -1o @j,1 w b j -5q2ly d -5q2t3 9 @5,2 o @5,2 i a @q,1 -14 h @o,1 1a \
@2,1 y a h @o,1 -1r @2,1 x h -5rh6f e @2,1 y e 8 d f @47,1 -4f @2l,1 18 @4,1 l d a @6,1 p k -5sur7 1b @2,1 y @8,2 -e l @6,1 1c @2,1 10 8 d i @2f,1 -5q \
@2f,2 h @2,1 1a i -432d1 3 @5,1 i d i a @f,1 8 @1o,1 1c a @1l,1 -u k @1j,1 1d @2,1 z @e,3 -x -5svcl 1d a @o,1 -u -5svqv 1e 3 4 m 6 -45tik -al -45u40 z 6 \
-47830 2k -478og 11 m 6 8 @c,1 7 n -5vmi4 2i @2,1 1x 8 @9o,1 -3d n @74,2 2l -5u8xc l -5vn3k 1e @k,3 -1v -5x12k 2o 8 @z,1 -1i o @c,1 2r @2,1 25 4 m e 7 \
-2encj -cm @73,1 2f @73,2 -1i -44gxj 2h e -45uwj 8 7 -2enxz 10 -45vhz 2m m e 8 n @3p,1 -2b @l,1 1y n a @6,1 q -5u9bn 1e @5,2 m @5,1 1g 8 n @3d,2 -52 \
-432rb j @80,1 1g n @31,3 r @31,1 1f @31,2 -v @31,1 1g i -5u9x1 2 @8,2 l @8,1 1i e 8 @18,1 -3z o @10,1 2u -5vnw3 28 8 o @1x,1 -3x @2,1 25 o @o,2 s -5uabb \
m -5u9x3 1o 2 3 p 5 6 q 9 r @cq,2 -ek @cq,2 b s -5resq d -5rezw j @5,2 c @5,1 k r h @f,1 -x @2,1 w @5,2 e @5,2 9 t @o,3 -1f @j,2 @o,4 l b s -7imcq -7 \
-7imjw l @5,2 c @5,2 t h @i,2 -z @i,2 s -5std6 @n,2 m h @n,7 d @5,1 m q 9 c r -5rfe6 -65 b @3,1 1a @2,1 w r b @e9,1 -1n @2,1 w @5,2 e @5,2 c r @de,1 -x \
@h,1 1b r @9,1 -r h @3,1 1b @2,1 y 9 c t @x,2 -21 @2,1 x b u -7h8dp e -7h8ku b -7imy6 n t b v -5q17z -1p -5q1f4 9 @p,1 o b v -7h8rz f -7h8z4 a @5,2 o \
@5,2 c t h @x,1 -1a @2,1 z h @u,1 e @2,1 z t @1i,2 -1r @2,1 z h -7incg f @2,1 z 6 q d r @44,1 -4u k @3,1 1b @2,1 y r @g2,1 -e @2,1 1c d t @c,2 -l @2,1 z \
k s -7k0x6 f @3g,2 -7k0x8 d t l @c,1 -f @2,1 10 l @9,1 f @2,1 11 q d @39,3 -5v @2,1 1b r @gf,1 @gp,2 1c @b,3 0 @2,1 1d @b,2 -s @2,1 1e d c t @a,1 -17 k \
@2d,1 1f @2,1 10 t k @2d,1 -1t @2,1 10 k @2f,3 11 @k,3 -12 -7k1im 1h t @u,1 -u @b,1 1h 5 6 w 9 x @6g,3 -6d -7h7zg @6g,5 m b s -7h7sa -7 @b,1 m @64,3 @5,2 \
x @6g,3 -12 @i,1 n @n,4 n @6r,5 @b,5 o 9 y @10,3 -27 @v,1 n @5,2 c @5,1 o b s -98fca -7 -98fjg n @5,2 d @5,1 o y @10,3 -15 @i,2 @7r,4 o h @n,4 o s -99twq \
@n,2 q w 9 c @6y,4 -6s @6y,2 -7h8dq n @3,2 g @2,1 z x @6v,3 -1s @6v,4 p @5,1 b @b,3 5 @6,2 -7h8s0 o c x @6y,2 -11 @6y,2 h @w,2 @5,1 11 x h @g,1 -1v @2,1 \
11 @5,2 g @5,2 9 c y @1f,2 -28 @2,1 11 b -98fxq h @2,1 11 y @14,2 -1w @j,2 b -971rk h @2,1 12 c y @16,2 -15 @n,2 @k,1 i y @13,2 -w @2,1 13 -98gc0 h 6 w d \
x k @3e,2 -4e @4j,2 @7p,2 @8,3 g @3m,2 -7imcs d x @7s,2 -g @2,1 12 l @9,1 g @5,1 14 d y k @7,1 -1p @2,1 12 k -99tws h @2,1 14 y @8,1 -i @5,1 1m w d c x \
@2y,1 -5f @2,1 1i x @7j,2 -v @2,1 12 @2,1 g @e,3 -1 @2,1 1k x @9,1 -w @2,1 1l d c y @a,1 -1c @2i,1 1m y @2f,1 -x @2f,1 1n @b,3 -3 -99ui6 1o y @l,1 -y \
-99uwg 1q p 5 e @ft,4 @o1,2 -fv -5q1tf @o6,6 b g z -5q1m9 -5 @2,1 n 10 -5q1te -4 -5q20j 9 @h,2 5 @8,2 j @8,1 a r @p2,3 -17 @p2,6 k @b,3 -6 @6,2 @5,2 f \
@5,2 9 t b g 11 @17,1 -22 @2,1 o @19,3 11 @1a,2 @2,1 p @e,3 -k @2,1 p @e,2 -5 @1f,2 b g 12 @a,1 -f -7h969 p 10 12 @d,2 -7h9de p 12 @g,1 -f -7h9kj p @h,3 \
-l @h,1 q 10 @e,1 -5 @b,1 a t @1x,3 -1a @13,2 l @13,2 @8,2 4 @20,1 l h @r,3 -5 @18,3 @r,1 -4 @r,2 g -7inqp 4 -7h9df m q 9 i r b 13 -5q27o -6h -5q2et 9 \
@5,2 o @5,2 @b,3 5 @6,1 a @b,4 a r @re,3 -21 @re,6 a b j z @7,1 5 @9,2 z @a,1 -f @2,1 p @h,2 0 @h,2 i r @rt,2 -17 @rt,2 h @16,2 f @1h,2 @8,1 q r h @m,2 \
-1u @m,2 @qe,1 p @8,3 f @1g,4 q @d,2 9 i t b 13 11 @w,1 -2c @2,1 p 11 @z,1 -f @2,1 p @16,2 0 @8,2 9 @2,1 q b 13 12 @a,1 -k -7fv78 p 12 -5onud -f -7fved q \
13 -7h9ro -1 12 @2x,2 @8,1 r t b j 11 @1f,1 -2v -5oo1i p 11 -5oo8n -f @2,1 p @b,3 0 @1s,2 11 @1t,1 -g @b,1 q b j 12 @l,1 -k -7fvli q 12 @a,1 -g -7fvsn q \
@b,3 0 @b,7 i t @3c,3 -20 @4n,4 q @5,2 h @1x,2 5 -7h9yt b @5,2 q @5,2 t @3i,3 -27 @3d,2 @3i,5 h j -7ha5y 6 12 @7,2 @19,1 r @8,2 0 -7had3 b e q d r @95,3 \
-5a @95,2 @vr,1 f @9d,6 @5,4 l r @w8,2 -z @w8,2 l -5rg6r e @5,1 12 d t @j,3 -1n @j,2 @5,2 g @5,2 k @7v,2 -6 @7v,2 @5,2 g -7inxv m t @i,3 -12 @i,1 m @z,1 \
g l @f,4 n -7inqr g q d i r k @6q,1 -6b @2,1 z @5,2 f @2,1 11 r @x8,2 -1w @2,1 10 k -5q2lz f @5,1 11 i @ua,2 -z @h,1 1g r @9,1 -w l @3,1 1h @2,1 13 d i t \
k -5q27p -2a @g,1 12 k -7h9rp g @2,1 12 t k @44,2 -1z @3x,2 @12,1 s k @3y,2 g @3y,2 -7ha5z s i t l @r,1 -12 @2,1 13 l -7ioc5 h @2,1 14 t @1c,2 -22 @2,1 \
14 l @l,1 h -7ioqf 15 5 e @ne,4 g 14 @bl,1 -7q @bn,5 -7fv03 a @b,3 4 @cp,6 b b g 15 @a,1 -g -7fult r 10 -7fusy -5 @n,1 b g @m,2 @8,2 m @8,2 x h @a,2 -1e \
@u,2 m @u,2 @i,3 @4x,2 @e,3 -5 @53,3 @5,1 f @5,1 @o2,4 g @19,1 -2a -7fusz n @5,2 f @5,1 m b g -9725t -5 -972cz n @5,2 f @5,1 o y @10,3 -15 @n,3 @5,1 g \
@10,2 h @i,2 -6 @i,2 g -98gq9 g @5,1 p w 9 i x b 13 @ba,1 -79 14 @b0,1 b @ba,4 0 @5,1 a @e,3 6 @d,2 @5,2 q @5,2 x b j 14 @ai,1 -28 @ak,2 14 @99,1 @ak,2 r \
j @8,1 0 @5,1 a b @6,2 7 @6,2 @5,2 r @5,1 b i x @ap,3 -1d @ak,1 a @6d,1 r h -7fv79 i @5,1 13 x h @m,2 -21 @m,2 @6f,2 @r,3 h -7fvlj 7 @2,1 13 9 i y @1y,3 \
-2a @1y,2 @u,1 r b -972r9 i @2,1 14 y @1o,3 -22 @s,2 @p,1 s b -95ol3 i -9735j 15 i y @1i,2 -17 @2,1 15 h @o,1 j @2,1 15 y @1c,2 -25 @2,1 15 h @l,1 j @2,1 \
16 e @p8,4 @4k,2 -5q @as,5 @4p,2 @b,3 -7 @6,2 @50,5 x @av,3 -15 @av,1 o @av,2 l @3,1 i @2,1 16 d y @r,3 -1t @m,2 -7h96b h k -98gqb j @2,1 16 y l @9,1 -j \
@2,1 18 @a,2 w d i x @ag,2 -5y @2,1 14 @5,2 @43,2 15 x k @9n,1 -24 @2,1 14 @5,2 i @2,1 16 i x @a7,1 -16 @h,1 1o x @9,1 -11 @2,1 1q d i y @a,1 -1d -98hbp \
1q y @c,2 @33,1 1r @b,3 -1 @b,1 1u @b,2 -14 -98hpz 1w 3 p m 6 q n @10p,2 -do @2,1 1d @5,2 n @2,1 1f n t @4,1 -n @sd,1 1h @5,2 n -7lfho 1j q n c r -5u8j2 \
-58 @za,1 1f @104,2 -t @2,1 1g @1h4,3 -5u8xc m n @zp,3 7 @zp,1 1j @zp,2 -v -7k1ww 1j c -7lg32 0 @5,1 o 6 q o -5vmi4 -2v @2,1 28 o @19,1 t -7mu24 2d q o \
-5u8j4 -42 -5vn3k 2a o @o,2 w -7lghc q -7lg34 1p m 6 w n x @21,1 -59 @2,1 1l x @s,1 o @5,1 1o n y @4,1 -q -9b8h8 1q @2,1 p w n c x @1s,1 -47 @2,1 1n x \
@1n,1 -x @td,1 1n c @8,1 -1 @7,1 r n c @tp,1 9 @tm,1 s -9b92o 1r 6 w @1x,2 -2n @2,1 2j o @10,1 11 -9cn1o 2o w o -7k1io -4n @1u,1 2o o @l,1 13 @2,1 2k p m \
e q n r @j2,1 -fv 16 @3,1 1g @2,1 13 r -5u9bn -f @5,1 1j n t @c,2 -o @2,1 14 16 @7m,2 @7j,2 t @8,1 -h -7k2b7 1n q n @i1,3 -5o @2,1 1i r -5svqv -x @gm,1 \
1j @b,3 2 @2,1 1l @b,2 -y @2,1 1l n i t @hd,1 -1c @73,1 1n t @l,1 -10 @h4,1 1o i t @l,1 1 @b,1 1q t @l,1 -11 @b,1 1r e q o @20,2 -4p @2,1 1m @2,1 r o \
@1r,2 x @1r,1 1q -7lgvn t q @1d7,3 -4h @r,1 o -5u9x3 1s o i -7k2wl y -7k3av q -7k2wn 1x m e w n x @2p,2 -5j @2,1 17 @ac,2 @y,2 q @5,1 1t n y @4,1 -r \
-99var 1v @2,1 s w n @9d,3 -4p @2,1 1r x @1z,1 -12 @8s,1 1t i @8,1 0 @7,1 r n i @94,1 d @91,1 t -99vw7 1w e w o @15,1 -2q @2,1 2q o -9b9v7 10 @2,1 2r w o \
@1v,1 -4u @2,1 2m o @l,1 12 @2,1 2i 1 2 17 4 5 18 7 -2bvln -ye 9 19 -40a0r 2a @2,1 17 -41ol7 i 7 -2ahtr -37 9 1a -40at9 2c 19 -40b7j f @2,1 17 1a -41pdp \
4 @8,4 19 @w,3 -36 d @r,1 2e -4335n 1t 7 -2bwe7 -3d d @l,2 2g -41prz f @5,2 1f @5,1 g 5 18 8 9 f @1g,1 -48 b 1b -40a0p 18 -3yvuj g @8,1 g @b,2 -d h @3,1 \
@1y,2 x 9 a b 1b -3yvg9 -1g 1c -3yvui h -3yw1n 8 @8,2 8 @8,5 b 1b 1d -5q309 -b @2,1 n 1c 1d -5q3ei -6 @2,1 o 1d -5q3ln -g @2,1 o @h,3 -g @h,3 @g,2 @e,2 9 \
@e,2 a h @1w,2 -1s @1w,1 @5,3 g -40aez i h @r,3 -4 @2,1 o @r,3 @q,2 1b -5rhkp 7 @8,2 j @8,2 8 9 1a f @44,1 -6h b -3yw8t 19 @2,1 x f -3ywn3 -1q b @3,1 19 \
@2,1 x @h,3 -u h @f,1 1b @5,1 x @4g,2 -1s h @f,1 1b @2,1 y 9 1a a b 1e -3yw8s -1x 1f -3ywfx 8 @2,1 n @8,2 2 @7,2 b 1e 1d -5q3ss 6 @2,1 o 1d -5q3zx -g \
-5opfh o @b,3 1 @2,1 p @b,3 @2,1 o a b 1g 1f -3ywn2 -2p @2,1 o 1f -3ywu7 -g -3xi9r o @b,3 1 @b,5 @2,1 o b 1g 1d -5opmm -h @2,1 o 1d -5optr -g @2,1 o @b,2 \
-5q472 1 @b,1 p 1d -5q4e7 @b,2 p 1a a h @26,2 -1t @26,1 9 @5,2 p @5,2 h @2b,9 @2,1 p 1e @8,1 2 @5,1 8 a h 1g @1r,1 -23 @1r,2 8 @2,1 p @8,2 1 @5,1 9 h \
@1l,3 6 @2,1 @1l,4 @2,1 p @1w,4 @2,1 q @b,2 -h @2,1 q 18 8 d f @8v,1 -5h k @7v,1 1b @2,1 y @8,2 -e @2,1 1c d a k @6j,2 -l @6j,2 @5,2 h @5,2 k @6d,2 -4 \
-5rhyz j @5,2 h @5,2 a l @i,2 -y @i,1 j @12,1 i l @f,2 e @k,4 i @5,1 k 8 d @6i,3 -6m @2,1 1b @6f,2 -v k @3,1 1c @2,1 z 1a f @aj,1 -v @e,1 1d @e,2 -w @2,1 \
1e d 1a a k @b,1 -13 @2,1 z k @3v,2 f @3v,1 9 1e -5rid8 r @5,1 a a k @3s,2 -26 @3z,2 1g -40b7i r @3x,2 k 1g @3w,2 @3j,2 9 @3j,2 @8,2 2 @7,2 1a a l @16,1 \
-16 @2,1 11 l -5rid9 f @2,1 11 a l @1p,1 -1z @2,1 11 l @o,2 g @o,2 -5rirj t 4 5 1h 7 -2aime -fb 9 19 -40bly 2d b -3yx1i 18 @2,1 w @8,2 -d @2,1 19 7 9 \
-295fy -4n @2,1 1q 9 1i 19 -3yyfe p @2,1 19 19 -3yz7y -v b @3,1 @5,2 x @e,2 -40czu -s @2,1 1a 19 -40dse -w h @c,1 1b @e,2 1h 7 -2bx6u -44 d @19,2 2i @2,1 \
@i,2 -41q6e l @2,1 1b 7 d -2ak0e -4v @2,1 1t d @10,3 q @2,1 1b @10,3 @2,1 1b @b,3 6 @2,1 1d @b,2 -y @2,1 1e 5 1h 8 9 f b 1j -3yx1e -5m -3yxmu f @5,2 h \
@5,1 g b 1j 1k @7,1 -2 @2,1 n 1l -3yxms -8 1k -3xjgm 8 @2,1 o @e,3 -e @2,1 o @e,4 -3yy12 7 @e,2 f h @10,2 -1p @10,2 1j -40blu @15,3 @b,3 -2 @o,2 g @n,1 8 \
@8,2 a @8,2 h @8,2 9 a b 1j 1f -3xigy -26 1m @3,1 o @2,1 h 1l 1f -3xj2c -p @2,1 o 1f @1e,1 -g 1m @1h,2 @2,1 h @n,2 @z,1 -v 1n @n,d @m,2 b 1j 1d 1m -5oq0y \
-y @2,1 h 1m 1o -5oq0w 8 -5oq82 8 @8,1 9 1l @f,2 -5oqmc -q @2,1 i @5,2 7 @5,2 @b,2 -5or0m -y @2,1 h @5,2 8 @5,2 1j 1d 1n @s,1 -x @2,1 i @5,2 7 @5,2 @z,2 \
@y,2 1n @3,1 p @w,3 1n @p,1 -z @2,1 i @5,2 @w,2 i a @2l,4 -2b @4i,3 1f @4j,2 @2,1 p 1f @3q,1 -h @2i,1 p @h,3 -f @2,1 q @h,3 -9 @2,1 q @h,3 @2,1 p @1x,3 \
1p @1q,1 -10 -5q4le i @5,2 @2w,2 @1x,4 -r @2,1 q 1d @1m,1 -h @2,1 q @n,2 @k,1 -g 1q @i,1 q @p,2 @k,2 -5q56s @k,8 8 9 1i f b @9k,1 -7g @2,1 x b 1r 1k \
-3xjuw e @2,1 n 1k -3xk96 -g @2,1 o @b,2 -3yyfc 2 @b,1 o @b,5 f b 1s -3xkng -2q -3xl1q 8 1s -3yz7w p -3yzm6 8 b 1s 1k @c,1 7 @2,1 o 1k @f,1 -h @2,1 o \
@b,3 2 @2,1 p @b,5 1i f h @1r,1 -1p @2,1 y h @1i,3 e @2,1 p 1k -3yytm -h @1i,1 p 1r @1s,2 @8,2 8 @2,1 p f h @1l,2 -2t @1l,2 @bm,1 q h 1s 1k @9,1 f @1n,6 \
p @b,3 3 @27,2 1k @n,1 @b,3 9 1i a b 1r 1f @2z,1 -2v 1m @32,2 @2,1 h 1f @1k,1 -y 1m @1n,2 @2,1 h @h,3 -f 1n @h,3 i @h,3 1n @h,4 b 1r 1d 1m -5orew -z @2,1 \
h @5,2 8 @5,2 @b,2 1t -5ort5 -y -5os0a 4 -5ort6 d @8,2 -5nd8p 8 -5ndfu 4 @d,2 e @d,2 @w,2 1n @p,1 -k @r,2 @5,2 @w,2 @8c,3 @r,1 -z @2,1 i @5,2 7 @5,2 a b \
1s 1f 1m @39,1 -3c @2,1 h @5,2 8 @5,2 @b,2 @34,1 -y @2,1 h 1m 1u -3xl1p 7 -3w6oe 4 @5,2 e -3xl8u 4 @t,2 @l,1 -k 1n @3,1 q @q,3 1n @o,1 -z @2,1 i 1n @q,3 \
@l,2 @8,1 e b 1s 1d 1m 1v -5os7f -z -5ndu4 4 @5,2 d -5osek 4 @b,2 -5ndmz 4 @b,3 @5,1 e @5,2 @n,2 1u -5ne19 -13 1w -5ne8e 3 @2,1 d 1u -5oslp 1 @8,2 4 @8,2 \
@h,2 1x @i,1 -9 @2,1 d 1x @a,1 -9 @k,3 @8,1 1 @8,2 @k,3 1s 1d 1n @1l,2 -x @1l,2 -5os7g e @8,3 8 @8,4 @h,2 @1c,2 -10 -5ossu 4 @5,2 e @5,2 @b,2 @13,1 @10,2 \
@b,6 1i a @6i,4 -2g @2,1 q @6f,2 -h 1p @6f,3 i @e,2 @8m,1 -g @e,3 @8m,1 -i @b,1 q h 1r 1d 1p @5n,1 -j @5p,2 @5,2 @5u,4 1p @5u,4 @5,2 8 @5,2 @n,2 @f,1 -g \
@2,1 q 1d 1q @a,1 -i @2,1 j @5,2 @h,3 a h @5i,3 -3g 1p @ay,2 @2,1 i 1f @5h,2 1p @9e,2 @5k,2 @h,3 -g 1q @5z,3 j @h,2 -10 1q @3,1 q @h,2 h 1s 1d 1p @3q,1 \
-11 @2,1 i @5,2 8 @2,1 j @b,2 @3h,2 -11 @3h,2 -5oslq e @8,3 8 @8,1 5 @8,2 @t,2 1q @m,1 -g @t,2 @5,2 @t,4 1q @g,1 -11 @2,1 j @5,2 8 @5,2 1h 8 d f k @nk,1 \
-64 @2,1 z k @kv,2 e @l9,1 h @le,2 i @5,2 f l @f,1 -v @2,1 10 l @c,2 e -40c7a i @5,2 j @5,2 d a k @hp,3 -24 @2,1 p @i6,5 @hp,5 q @h,3 -g @i6,5 @h,5 -i \
@2,1 r k @hj,3 -12 @2,1 r @hg,3 -9 @2,1 r 1d -5q5l2 -i @2,1 r @h,3 -h @h,5 -8 @h,7 a l 1j 1f @28,1 -1y @1i,1 r @nr,2 -9 @1c,1 9 @2i,2 b 1l -40c78 i @8,2 \
l @13,3 -c @2,1 s @1k,5 s @13,2 -j @2,1 s @1k,5 s 1l @g,2 @b,1 a 8 d 1i f k @hg,1 -79 @2,1 10 k @h7,2 e @h6,2 @5,2 s @5,2 f k @h4,1 -26 @2,1 10 k @gv,3 e \
@2,1 q @gv,2 -i @2,1 q @hp,2 3 @8,2 8 @8,2 1i f @sd,1 -1t l @18,1 1f @5,1 12 f l @x,1 -21 @sj,1 11 l @o,2 f @id,3 u d 1i a k @ad,3 -25 @2,1 @ad,3 -h @2,1 \
q @b,3 2 @2,1 r @ao,3 @b,2 k 1r 1d -5q5zc @an,2 r 1d @9t,1 -j @2,1 s @b,3 2 @2,1 r 1d -5q6dm @ab,2 r a k 1s 1f @1n,1 -32 @9o,2 1f @2l,2 1y @9k,1 r @2,1 j \
@e,3 -h @2,1 r @e,3 @2,1 r k 1s 1d 1y @8x,1 -k @8z,2 @5,2 @94,2 k @b,2 @8x,1 -12 @8z,2 @5,2 @94,2 @n,3 -5q6rw -i @h,1 s 1d @9,1 -j @2,1 s 1i a l @2r,3 \
-1y @2r,6 r @mb,3 @8,2 a @8,2 l @2o,3 -k @2,1 s @2o,2 -j @2,1 @2z,6 t @b,4 t a l @2l,3 -38 @2,1 s @2l,2 -j @2,1 s @b,3 @mq,2 @b,3 -k @2,1 t l @29,3 -l \
@2,1 s 1d -5q766 @29,3 @b,3 3 @2,1 t @b,2 -k @2,1 u 17 4 m 18 7 -2da63 -d7 -4335n 2j 7 -2dayn -1n n -433y7 2l @2,1 1z 18 7 -2eoqj -1o -44hq3 2o @e,2 -1q \
-44iin 2r m 18 8 n @164,2 -2b @2,1 1d f @v,1 n @2,1 1g n a 16 @a,1 -o @2,1 12 16 -5rhkr f -5sw57 13 a @8,1 -f @5,1 1i 8 n @154,3 -5f @1fp,2 f -41prz -x \
@2,1 1g @1gn,3 @8,2 j @2,1 1h n 1a a @a,1 -17 -5rid9 1i a -40b7j -y 16 -5rirj 1i @2,1 15 @e,3 -11 -5swxp 1l a @o,1 -10 @b,1 1l 18 8 o @1x,1 -43 @2,1 27 o \
a @4,1 u @1o,1 1l @5,2 r -5uapn 1o 8 o 1a -433y5 -5x -434cf j @38,1 1q o @13,3 v @13,1 1n @13,2 -12 -5sxbz 1o 1a -5ubi5 6 @5,1 m 4 m @13u,3 -er n @13p,2 \
2m @2,1 1d -434qu n 7 -2byku -3s n 1i 19 -41rka 2p @2,1 1e 19 -41scu @13d,3 1i @8,1 7 @7,1 h 1h 7 -2dbra -25 o @r,1 2t @2,1 27 7 -2dd5a -43 o 1i -4364q \
2w @i,2 -4364u 1r m 1h 8 n f @1d,1 -4j 16 @h7,1 1g @2,1 12 @8,2 -e 1z @6,1 1i @5,1 14 @52,3 @ew,2 -1s @hj,4 l @5,1 j @b,2 -5rj5u -3 @ee,2 k @ee,1 9 @8,2 \
c -5rjra k a 1z @l,2 -10 @l,1 @j0,2 l @8,2 @f,1 h @f,1 l -5rj5y m 8 n @ds,3 -70 16 @3,1 1h @2,1 13 f @2v,1 -23 16 @3,1 1i @2,1 14 1i f @31,1 -y @e,1 1k \
@e,2 -12 @2,1 1k n 1i a 16 1r -40czs -17 @ah,1 9 @g,1 w @8,2 @a5,1 g @a2,1 a @5,2 w @5,2 a 16 @es,2 -2i @9t,2 9 @9t,2 @fo,3 @7,2 @e,2 @9n,2 7 @2,1 u \
@9n,5 1s @9x,2 @5,1 a 1i a 1z @1c,1 -1b @2,1 17 1z -5rkju h @2,1 19 a 1z @1y,1 -2d @2,1 @b,2 -5q6ry i -5rlce 19 1h 8 o @4i,2 -5g @2,1 1k f @5d,1 r @5,1 \
1o o a 20 @5,1 -s @2,1 18 20 @3m,1 h @2,1 1a a @8,1 -h -5sxqe 1t 8 o @3c,3 -6g @2,1 1n f @5y,1 -14 @2,1 1n @6n,2 8 @8,2 k @2,1 1r o 1i a @20,1 -1e @1x,1 \
1s a @1u,1 -17 @1r,1 1s 1i a @l,2 -5sz4a 1w a @l,1 -1a @b,1 1x 2 17 p 5 18 @2rl,4 1b 21 -5q309 -i2 @1o3,3 21 @1o4,2 -5oou2 o 21 -5op17 -g @2,1 p @h,3 -h \
@h,6 @1ps,2 21 -5q3ln -f @1pe,2 b 1b z @g,1 -11 -5ooft p 1c z @x,1 @z,2 p z @z,5 @h,2 -i @2,1 @h,3 @x,1 -7 @h,1 q @h,5 r h @1i,3 -1w @j,3 @i,2 @1f,2 \
@1qt,2 q @e,3 @x,4 @1qg,4 h @19,3 -d @2,1 q @19,4 @2,1 q z @g,1 -h @19,1 q @1q,5 q @17,3 @e,2 a @17,2 9 t b 1b 11 1m @2n,1 -33 @2,1 i @5,2 8 @2,1 h 1c 11 \
@2b,1 -o @2d,2 11 @12,1 @14,4 11 @14,2 @3b,3 @h,2 @3b,2 @h,5 @4s,3 12 @10,2 -14 @15,3 -7fvzt 9 @2,1 i 1c 12 @m,1 -p -7fwe2 q 12 @3i,2 -7fwl7 q @n,2 @k,1 \
-j @h,1 q @h,3 -6 @h,1 r @h,2 -i @h,1 s t h @1o,3 -22 @2,1 r @1o,3 @4i,2 r @1o,5 @h,3 -k @h,4 @3q,3 s 11 @3a,1 -i @h,1 s h @1i,3 -15 @1i,1 r @1i,3 -7 \
@1i,1 s @1i,5 @h,2 @x,1 -l @h,1 s 1c @e,1 -7 @e,2 b @e,2 q 9 1a r b 1e 21 -5op8c -7x @2,1 p 21 -5opfh @1tz,2 p @b,2 -5q3ss 0 @b,1 q @b,2 -h @2,1 q b 1e z \
@a,1 -j @n,2 z @n,5 @b,2 1 @n,2 @b,2 @n,3 r b 1g 21 -5opmm -2v @1to,2 21 @1tz,3 p @b,3 @1tz,3 @b,5 b 1g z @a,1 -i @c,2 z @a,1 -h 1m @3,1 q @2,1 i @e,3 \
@1v0,2 q",
  "@e,3 @d,2 1a r h @2f,3 -1w @1we,2 21 @1ue,5 @b,2 @1wp,2 q @b,2 -h @2,1 @n,3 @2f,2 -k @2f,6 r 1e z @3d,2 @2,1 r z @n,2 @b,2 r h 1g 21 -5q472 -2y @2f,4 \
@1p,3 @b,3 2 @1ut,2 21 @1ut,2 @b,2 h @2c,3 -k @2,1 r @2c,5 @b,3 2 @b,4 -i @2,1 r 9 1a t b 1e 11 @1z,1 -34 @21,2 11 @4g,4 @b,3 @4r,3 @b,4 @61,3 12 @2o,2 \
-7fwsc r 12 @c,2 -7eif1 r @b,3 0 @b,1 s @b,2 -i -7fwzh s t b 1g 11 @1o,1 -31 @1q,2 11 1m -5nb9b @1r,2 j @5,2 8 @2,1 i @h,3 @4u,2 r 11 @27,4 b 1g 12 -5nb26 \
-k -7eim6 s 12 @t,3 @2,1 j -7eitb 8 @e,2 @6a,2 -7fx6m s 12 @q,2 @b,1 s 1a t h @2l,3 -22 @2,1 r @2l,2 -i @2,1 s @b,3 @8a,2 s @b,5 h @2l,3 -l @2l,7 @b,3 1 \
@b,1 t @b,2 -j @b,1 t t h @2f,3 -35 @2f,4 @4x,2 r @b,3 @8a,2 s @2q,4 s h @2c,3 -l @2c,1 t @2c,2 -j -7fxdr t @2n,5 @b,6 18 @300,4 @1zm,2 -67 @26o,5 @8,2 8 \
-5q3ej k k @g4,3 -5 @cv,3 @cu,2 @g3,2 1b @8,1 8 @8,2 k @8,2 r @20q,3 -1a @20l,2 @20q,4 l @b,3 -5 @12,1 @5,3 @b,3 d t k @e4,3 -2a @19,6 b @19,2 @28m,3 l \
@8,2 k @dp,3 -f -7hak9 s 1c -7hayi -7 @dm,1 b 1b @8,1 8 @8,2 m -7hb5n b t l @u,2 -1e @1i,4 j @5,1 m l @l,2 -5 -7hayj n @5,2 j @5,2 q d 1a r @21z,3 -7f \
@21z,3 @5,1 s @21z,2 @b,3 6 @b1,2 a @bo,2 @8,2 1 @7,2 r k @av,3 -2a @av,5 @2,1 r @21h,2 1 @5,1 a k 1g z @26g,3 s z @a,1 @5s,3 @h,3 @8,2 a @2,1 t 1a r l \
-5q3st -23 @ym,1 13 l @1f,2 g @1f,1 b @a,1 u r @22n,3 -24 @o,2 -5q473 t @8,3 h @8,3 v d 1a t k 1e 11 @t,1 -2c @8m,7 @2i,4 b k 1e @8d,1 7 @8a,1 a 1e -7hbcs \
v @5,2 t k @84,3 -2g @2,1 t @84,2 -j @2,1 t @2c,3 @8,2 b @8,2 k 1g @7y,1 -m @7y,2 a @7y,1 u @8,2 1 @5,1 b 1a t @2l,3 -1e @2l,4 l -7hbct i @2,1 18 @2i,4 \
-2a @2i,1 b @2i,1 w l @u,2 i @u,2 -7hbr3 x 5 18 @34c,4 1b 14 @kg,1 -81 @kz,3 14 @kj,2 @kz,2 14 @6x,1 -i -7ei0r s @h,3 @kz,4 @h,8 @2,1 @p8,3 15 @g,1 -16 \
@i,3 -7ehtm -7 @t,1 a @b,3 7 @ls,5 @b,1 b x h @16,3 -1e @d,4 -6 @10,1 a @b,3 @o,2 t @o,3 @8r,2 h 1b @9,1 -f @9,2 m @90,3 @j,2 -7fwe3 n 9 y b 1b 22 -7ehfd \
-2c @2,1 t @1r,4 @j,3 6 -7ehtn n b 1b -95ozd -4 -95pdn n @5,2 i @5,1 o y @19,3 -17 @11,2 @5,2 j @5,2 h 1b -973jt @n,2 p -973jv j w 9 1a x b 1e 14 -7ei7w \
-73 @2,1 r 14 @i2,1 -i @2,1 s @b,2 @6t,1 1 @b,1 s @b,5 b 1e @9,1 -k @6,1 a @5,2 t @5,1 b x b 1g 14 @hk,1 -2f @2,1 t 14 @h6,1 -j @2,1 t @b,3 0 @b,7 b 1g 15 \
@a,1 -l @c,2 15 @a,1 @hv,2 t 1g @m,2 @5,1 b 1a x h @8m,2 -1e 14 @8i,2 @gz,2 @8,2 1 @7,2 @e,3 8 @1r,2 -7fwsd v x h 1g 14 @7c,1 -27 @1i,6 @8g,3 0 @7m,2 h \
@1c,2 8 @1c,2 -7fx6n v 9 1a y @2x,3 -2d @2x,2 -7ei7x u b -95prx k @2,1 16 y b @p,2 -29 @p,2 -7eim7 v b -95q67 k @2,1 17 1a y h @o,1 -18 @2,1 17 h @o,1 l \
@2,1 19 y h @l,1 -2e @2,1 18 @k,1 l 18 @366,4 @ex,2 -4r @5m,3 @5,1 i @f2,2 k @5s,2 -4 @5x,6 o x @fp,3 -17 @i,1 o @5,2 k @5,2 l -7hakb -5 @2,1 19 d y @u,3 \
-1y @p,1 p -7fvzv k k @6j,1 @2,2 1a y l @9,1 -l @l,1 1c @8,1 l w d 1a x @da,3 -6j @4g,1 @4a,3 k @3,1 j @2,1 18 x @cs,3 -2b @44,2 @3y,1 w k @3,1 @2,2 18 1a \
x l @j,1 -17 @cj,1 19 @4,1 k x l @d,1 -16 @2,1 1a @2,1 l d 1a y @d,1 -1e -974cd 1v y @a,1 -17 @3i,1 1x @b,3 0 @b,1 1y @b,3 -974qn 1x p 5 1h @14w,4 1j 21 \
@2ci,3 -hy @2ci,2 @5,2 9 @5,1 9 @b,3 -1 @b,7 1l @o,2 -5oqmc -z @2cw,4 8 @5,2 @b,2 @2c0,4 1m -5ncg6 7 @5,2 1j 21 @2cw,4 h 1n @2dy,4 9 @2dy,3 @f,2 @2dy,4 \
@5,2 @12,4 @2cx,2 -10 @2,1 j @2d2,5 b 1j z @23,3 -1j @y,2 @2e,7 -5nbgg -1 -5nbnm @b,4 @5,2 1l z 1m -5nc1w -z @2,1 i @5,2 8 @5,2 z @29,2 -10 @2,1 j @5,2 8 \
@2,1 i 1j z @29,3 -z @29,3 a @2h,9 z @2c,2 @2d0,2 j 1n @15,2 @5,2 z 1n @y,1 -11 @2h,3 @15,3 j r h 1j 21 @2ef,2 -2h @2,1 j @5,2 @2gh,2 j 1l 21 @2ek,4 @h,2 \
@2e1,3 i @5,2 @3c,2 j @t,2 @2eo,2 -z @2f8,2 @5,2 @2fd,2 @t,6 r 21 @l,1 -i @2,1 @1h,3 z @1c,2 -12 @1h,4 @o,4 z @m,1 -s @o,2 z @1c,2 @p,2 j @5,2 9 @1h,3 z \
@1c,2 -11 @2,1 k @1h,6 @t,4 s z @l,1 -j @2,1 s 9 t b 1j 11 @57,3 -35 @57,3 @5,1 @57,3 @5i,5 a @b,5 1l @o,2 @48,1 -10 @5i,4 9 @2,1 j @b,2 @4d,2 @5d,2 @5,2 \
9 @4d,2 1j 11 @5a,3 -11 @10,2 @5a,2 @8,2 @13,4 -5nbgi a 1l @i,2 @y,1 -s @10,2 @5,2 @15,4 @5d,2 -12 @10,2 @5,2 @15,3 b 1j 12 @26,3 -1m @26,6 a 1m -7ej0i -1 \
@2,1 j 1l @i,2 @16,4 1m -7ejlw 9 @2,1 k @b,2 @16,4 1m -7ek06 9 @2,1 j 1j 12 @23,3 -12 @10,2 @23,2 1n @10,1 9 @12,4 @28,5 @11,2 @8,2 @x,1 -j @2,1 k @y,2 t \
h 1j 11 @5y,2 -23 @63,4 @8l,2 j 1l 11 @5a,4 @h,2 @q,1 -i @1r,2 @2w,2 @q,2 @5v,2 -i @l,2 @5,2 @q,2 k @q,3 -t @2,1 t 11 @60,3 @1e,3 12 1p @27,1 -15 @j,2 1p \
@29,3 k 1l 12 @26,1 -t @26,1 t 12 @25,2 @23,1 t @n,2 @16,2 -j @n,2 -7fxky a @k,2 @16,1 -a @k,1 u @k,2 -k @k,1 v q 9 1i r b 1r 21 1m -5ncug -8d @2c7,2 @5,2 \
8 @2,1 @ei,3 @2iu,2 -10 -5ndfu 5 @5,2 d @2iz,2 @b,3 4 @b,6 5 @z,2 @2j0,2 -l @z,2 @2j5,4 j @b,2 -5ort6 -11 @2cu,2 1n -5nd8q 8 @2,1 i b 1r z @1i,2 -11 @1i,2 \
@5,2 9 @5,2 z @1n,5 4 @m,1 e @2kp,5 5 @8,2 1r z 1n @m,1 -h @o,2 @5,2 @t,2 @df,3 @g,1 -11 @1c,2 @5,2 9 @2,1 j r b 1s 21 @2iu,3 -3j @2iu,7 @2j5,b @n,2 \
@2ha,2 -14 23 @2id,4 @8,2 1 @7,2 @e,3 4 24 @e,8 5 1s 21 1n @11,2 -l @2km,4 @16,3 @b,3 @1h,2 5 -5ndn0 e @k,2 @s,2 -11 @2io,3 @5,1 f @5,2 @2iz,7 @b,4 b 1s z \
@2f,3 -16 @2f,4 f @2q,a @b,3 z @2c,3 -15 @11,4 e @2n,5 5 @b,6 5 1s z @29,3 -m @29,4 1n @3,1 9 @2,1 @4t,3 @m,2 -12 @2e,a @12,3 -5ne1a f 1i r h 1r 21 @2kf,2 \
-2i @74,2 @2kk,4 j @b,2 @79,4 @2kk,4 j @n,2 @f,1 -h @2aj,2 21 @2kk,9 j h 1r z @10,2 -13 @15,3 @6x,2 @5,2 z 1p @6q,1 -12 @15,3 @6x,3 k 1r z @f,1 -i @2,1 s \
z @10,2 @2bp,2 k 1q @8v,2 @5,2 r h 1s 21 @2kl,2 -3o @2kq,3 @3a,2 @2ay,2 @b,2 @2ki,2 @3a,2 @2ki,3 @8,2 @37,1 8 @8,2 @37,2 @t,2 @2kl,2 @2b0,2 k @2kq,5 @b,2 \
@2bm,4 @5,2 9 @2bm,2 h 1s z @1c,2 -14 @2,1 k @5,2 8 @5,2 z 1p @14,1 -13 @2,1 k @5,2 8 @5,2 1s z @1b,6 @5e,3 k z 1q @g,1 -14 @16,2 @5,2 9 @n,2 9 1i t b 1r \
11 @bm,2 -3r @br,6 @k0,3 @ay,4 @5,2 @ay,3 @n,2 @bg,2 -i @2,1 k @5,2 @e1,2 k @b,2 @g,1 -13 @4j,2 @bl,5 b 1r 12 @16,2 -13 @16,2 1m -7ekeg 9 @2,1 @j0,3 @o,4 \
1m -7d68a 9 -7eksq j @n,2 @1b,5 @m,2 @8,2 @i,1 -k @18,3 @i,1 @k,2 l t b 1s 11 @9s,3 -3s @8s,2 @ci,4 5 @a3,5 @93,3 @k,2 @8y,4 5 @9p,5 @cn,4 -5lzny @b,6 1s \
11 @9s,2 -m @9s,2 @9x,4 @35,3 @56,3 j @5,2 @4j,3 b 1s 12 1m @5u,4 1m -7d6mk 9 @2,1 @35,3 1u -5lzgt -14 @1c,2 -5lzgu f 1m -7d70u 9 @2,1 k @q,2 @19,2 -i \
@q,2 1n -7el70 9 @2,1 k @b,2 @5x,2 @19,2 1n @l,1 a -7ella k 1i t h 1r 11 @9s,2 -2o @3y,2 @9x,3 @59,3 @9s,2 -14 @41,2 @9x,6 11 @9x,2 @h,1 t 11 @9s,2 @4i,3 \
@2,1 a h 1r 12 @d,1 -l @4x,1 t 12 @r,2 @f,2 l @4w,2 @e,3 2 @e,1 u 12 @d,2 @b,1 u t h 1s 11 @8y,2 -3c @93,4 @3x,4 @8y,2 @2j,3 @5,2 @3x,3 @n,2 @8y,2 @36,3 \
@93,4 l @b,2 @g,1 -15 @2,1 l @93,4 l h 1s 12 @16,2 -16 @j,2 @3t,2 @8,2 @e,1 -k @13,2 @3o,1 a @h,2 @e,1 2 @e,1 u 12 @b,1 -l @b,1 w 1h @1oh,4 1j 21 -5q4le \
-6f @2ti,3 @wm,2 -8 @wm,7 @h,3 @2sf,4 21 @2sw,4 21 @2tz,2 @vm,2 k 1j z @ow,1 -14 @2,1 s @w4,3 -9 @w4,4 @i,3 1j z @x,1 @qq,2 t @h,5 t @wl,4 t r l @1i,3 -24 \
@2,1 t @1i,8 @2ue,2 t @h,3 -i @h,3 @2ue,4 l @1c,3 -d @2,1 u 1l z @d,2 @1c,6 u @h,3 -j @h,3 @t,4 d t k 1j 11 @25,1 -2o @27,3 @ss,2 @v,2 u @ss,2 -k @v,3 \
@h,2 @s3,2 u @h,3 -a @2,1 v @h,5 k 1j 12 @g,1 -17 @sj,1 u @sj,3 -9 -7fy6c v 12 @g,1 -l @sj,2 @h,3 -k @h,1 v 1l @e,1 -9 @e,2 a -7fykm w t l 1j 11 @28,1 -2a \
@1f,3 @w,2 @1c,2 a @2,1 w @e,3 -l @2,1 w @2o,2 -a @b,1 b l @16,3 -e @16,1 w @16,2 -a @13,1 c 1j @8,1 b -7fy6e n q d 1i r k @la,3 -7y @k5,2 21 @2vt,5 @b,2 \
2 @b,6 t @ks,4 @ts,2 t z @a,1 -k @c,2 @b,3 @n,2 u @b,4 u r k 1s 21 @2vl,2 -3a @it,2 @k3,2 @8,2 @2v7,3 k @2vn,6 21 @f,1 -h @2vn,2 21 @g,3 t @jp,3 @a,1 -l \
@2,1 t z @o,2 -k @2,1 l 1y @ag,2 @t,3 @h,2 @k5,2 u z @9,1 -l @2,1 u 1i r l 1r 21 -5q5zc -24 @2f,2 21 @2vl,2 @2f,3 @b,2 @2vw,2 u @b,2 -k @2,1 u l @2r,3 -m \
@2r,7 @2m6,2 2 @8,2 b @2,1 v r l @2f,3 -3g @1m,2 @2f,2 @22,2 t @b,2 @2lw,2 @b,3 -5q766 @1x,2 v l @29,3 -m @29,6 v @b,3 @n,2 v @b,4 w d 1i @50,3 @fv,2 -3l \
@1y,2 11 @1y,5 @b,2 @50,2 v @b,2 -l @21,2 k 1r 12 @2l,2 @fp,1 v @fp,2 -l @fp,1 v @b,3 2 -7fyyw w 12 @n,2 @b,1 w @4r,3 11 @1o,1 -3j @ea,1 u 11 @el,3 u @b,3 \
2 @21,2 11 @21,4 @j6,3 @l,1 -n @ev,1 w @ev,2 -m @ev,2 @f6,5 x @b,4 x 1i t l @2c,3 -2c @2c,6 w 1r @1z,2 @4k,2 l 1r @23,1 9 -7fzd6 b @5,2 z @5,2 t l @1u,3 \
-2s @2,1 w @1u,2 -m @1u,2 1s @45,2 @8,2 a @2,1 y l 1s -7fzrg -o 12 @9,2 @1o,1 y @8,2 3 -7g05q b 5 1h @1wh,4 1j 14 @18t,2 -8o @15i,2 @5,2 @17w,4 14 -7ejlw \
-s @15n,2 14 @ci,1 @153,2 u @n,2 @18e,2 -k @n,2 @m,2 @k,3 -9 @15n,2 @k,5 b 1j 15 @g,1 -15 @2,1 u 1l 15 @g,1 -a -7d51g u 15 -7d5fq -k @2,1 v @h,3 -l @2,1 v \
1l @g,2 @t,1 b x h 1j 14 @b,1 -1f @u,3 @1c,9 v @h,2 @d0,1 @1v,2 @h,6 v @h,2 @ex,2 w h @1c,3 -18 @1c,7 1j @8,1 b @8,2 m @8,2 9 y b 1j 22 @c,1 -2q -7d4g2 v \
1l @2c,1 -a @29,1 @m,3 a -7ejly m b 1j -94c02 -2 -94cli n @5,2 l @5,2 y h @i,2 -18 @i,1 n @5,2 l @5,1 o h 1j -95qki @n,2 o -95qkm n w 9 1i x b 1r 14 @8x,1 \
-7p -7d5u0 u 14 @8m,1 -k @uf,1 t @b,3 1 @oz,2 @b,3 @9a,2 b 1r 15 @l,1 -l @n,2 15 @l,1 @n,2 u 1r @m,2 @8,2 a @2,1 w x b 1s 14 @sk,1 -3g @2,1 u 14 @rq,1 -k \
@2,1 u @b,2 @8u,1 1 @b,1 v @b,2 -l @2,1 v b 1s 15 @a,1 -l @c,2 15 @c,4 @b,3 @n,2 w @b,2 -m @2,1 w 1i x h @29,3 -2a @29,7 @2k,5 w @b,2 -m @bj,2 h @29,2 \
@6,2 b @5,2 x @5,2 x h @20,3 -2p @2,1 v 14 @96,1 @q2,3 @2b,4 @bi,2 @b,2 @b7,3 h 1s @9,1 -n @1u,1 b @5,2 y @b,1 b 9 1i y b 1r @3u,1 -2s @3j,1 b -7d5u2 x b \
-94de2 l @2,1 19 y b 1s @2p,1 -2h @s,2 -7d6mm x b -94e6m m @2,1 1a 1i y h @o,1 -19 -7ekei 1a @n,1 n y h @i,1 -1a @2,1 1b @h,1 n 1h @1yb,4 @8g,3 -4y @mw,5 \
@7y,3 @lq,2 @8,2 m @ly,2 k @6y,2 -e @73,3 @e,1 m @73,2 x l @7,2 -18 @mb,2 @5,2 n @5,1 p @b,3 -4 @6,2 -7fxl2 o d y @x,3 -22 @s,2 -7ej0m n k @7s,2 @2,1 1b y \
l @j,1 -l @2,1 1c -97552 k @ho,3 x k @4q,2 -6z @4q,1 a @5,2 z @4v,2 k @2y,1 a @2,1 1b x k @48,2 -2k @48,2 @5,2 z @5,2 k -7el72 b @2,1 1c 1i x l -7fyyy -1a \
@2,1 1d @2,1 m x l @d,1 -1b -7fzri 1d @5,2 m @k,2 d 1i y @19,2 -2r @2,1 1d -95ryi m y @10,2 -1a @2,1 1b -95sr2 n 1i y @e,1 2 @e,1 1v y @b,1 -18 @b,1 1z 17 \
p m 18 q n r 16 @2i6,2 -em @2jo,2 -5rhkr j @8,3 g @8,1 m @8,2 r 1z -5sw57 -g @2,1 16 1z @9,1 h @2,1 17 n t @l,3 -1x -5q3ej n @a,1 k @8,2 @23u,3 o -7ip4r k \
t @o,2 -i @2,1 1a 1z @9,1 i @2,1 1c q n 1a r 16 -5rid9 -7j @2,1 15 @5,2 h @2,1 17 r @3g5,2 -28 @2,1 16 16 -5q473 h @2,1 17 1a r @f,1 -14 @2,1 1p r @e,1 \
-13 @2,1 1q n 1a t 16 -5q3st -1d @2,1 18 -7hbct j t @r,2 -14 @2,1 19 16 -7hbr3 j @2,1 1b 1a t @u,1 -18 -7ipx9 1v t @u,1 -17 @b,1 1x 18 q o r @30,1 -4x \
@2,1 1q @5,2 t @2,1 1u o @4,2 -t @2f,1 1w -7k3p7 u q o 1a r -5swxp -4y @10,1 1s r -5sxbz -15 @10,1 1u 1a @a,1 5 @7,1 p o @1f,3 d @1f,1 1x @1f,2 -16 -7iqbj \
1v 1a -7k4hp 4 @5,1 n m 18 @536,4 -7hakb -6d @2,1 1b @2,1 k x @1g,1 s @1i,2 n y @9,1 -q -98i4b 1w @2,1 p w n 1a x @31,1 -4z @2,1 1y x @2k,1 -19 @2,1 1z \
@b,3 2 @2,1 1v @b,2 -16 @2,1 1u n 1a -98iwt -1f -974qn p -98iwv 20 18 w o @1c,2 -2m @2,1 1s @2,1 x -99wor 10 w o 1a @2c,1 -2b @24,1 q -7ipxb 1x -99xhb x p \
m 1h @7e,4 1j @y0,1 -ek @3hh,4 a @3hh,3 -5q56u l @e,3 -4 @6,1 m @5,2 m @5,2 r @3hk,3 -14 -5rjra m -5rj5y n @8,2 @4ga,2 @f,1 n @8,1 o @7t,3 @a,2 -21 @u,4 n \
@5,1 o @b,2 -7hc5e @cd,2 o @5,2 o -7hcqu p t @x,3 -19 @i,2 -5q4li p 1z -7hc5i l @2,1 @82,3 1i r @3ht,3 -85 @3ho,2 -5q5ze y @8,3 i @8,1 b @8,2 r 16 @3h9,2 \
-2e @vb,2 a @2,1 v @3hh,5 @e,3 @yn,2 b @5,2 z @b,1 b 1i r 1z @v,1 -1f @2,1 1a @5,2 j @2,1 1d r @3hn,2 -2l @2,1 1b @5,2 k @2,1 1d n 1i t 16 @st,2 -2r @st,2 \
@m,1 10 16 @d8,1 @de,2 1d t 16 @se,2 -2n @1f,2 -5os7i 11 16 @dg,1 l @2,1 1e 1i t @n,1 -19 -7hdje 1y t @16,2 -1a @2,1 1e -7heby j 1h q o r @3ik,2 -50 @2,1 \
1d @5,2 j @2,1 1e r -5sxqe -k @5,1 1w o t @4,1 -t -7iqpy 1v @5,2 s @5,1 1x q o 1i r -5rkju -72 @2,1 1y r -5rlce -1b @19,1 1x @b,3 7 @2,1 1v @b,2 -18 @2,1 \
1u o @1x,3 -1e @1x,1 1w t @l,1 -1b @1u,1 21 1i -7is3u 4 -7iswe l m 1h @9q,4 @hl,1 -68 @5e,1 1d @5,2 @hu,2 1b x @8,1 -k @2,1 1u n y @9,1 -r @i1,1 22 @i3,3 \
n 1i x @3p,1 -51 @2,1 1x x @3g,1 -19 @2,1 1u 1i x @1j,1 4 @b,1 20 @b,2 -1c @2,1 1v n 1i -976iy -19 -977bi o -976j2 1n 1h w o @1c,2 -24 @2,1 1n @33,1 n \
-98jpi x w o 1i @w,1 -21 @2c,1 l -7hdji 1m -98l3i y"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block105
