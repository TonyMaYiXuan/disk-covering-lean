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

/-! Deterministic central-range partition subtree with 1371 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block106
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (1 / 2), (803571428571 / 1000000000000)], ![(1207 / 1600), (5 / 8), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4287, "1m 1 9 g 2 algl7byh cre66i9s 0 3jh 4xs 1 h w 2 57njpymh 6dp3394w 0 6wb 9vk 1 x 1s 2 5646a3y3 @9,2 dlz jr4 1 1t 3k 0 r1b 13i8 1 3l 74 2 1ac4e1nh \
1lf9rta8 0 1hvz 270g 2 abgnuajz @13,2 1i99 270g 1 3n 74 0 rel 13i8 2 2lfxi0n5 36ujjmkg 2 22llutuh 2jvmu3nk 2 aejepzwr @i,1 1 1v 3k 1 3p 74 1 3r 74 0 dz9 \
jr4 0 5jz 7wg 0 s55 @r,2 23od9ix5 @o,2 agugvrxb @o,1 2 58t2sumr @1u,1 2 ajx7rha3 @6,2 2msdrdzh @13,2 5acg8pb5 @9,1 1 z 1s 1 1x 3k 1 3t 74 1 3v 74 1 1z 3k \
1 3x 74 1 3z 74 0 79l 9vk 0 2vb 3y8 0 ept jr4 2 r w 2 2o4u0rbt @13,2 5bhzblbf @1c,2 5d1crfzt @3,2 auotug0r @1f,2 25tw2x2h @1r,2 aw87aap5 @2f,2 j w 1 11 \
1s 1 21 3k 1 41 74 1 43 74 1 23 3k 1 13 1s 1 25 3k 0 1 2 3 4 5 6 7 8 9 a b c d -947my 29d @2,1 m e -947u3 -4 -94818 9 @b,3 1 @b,4 -3 @b,2 b c f @a,1 -c \
@n,6 a @b,3 0 @2,1 n @n,5 a g c d -95m7e -18 @10,7 @b,3 1 @2,1 n e -95mej @z,3 g @10,3 -d @n,6 a c f @l,1 @1b,7 a 9 h b c @b,1 -21 -947u4 k @5,2 a @5,1 j \
@b,3 -3 -92t9o @b,5 k h g @7,2 -11 @n,6 l @b,3 -4 @b,4 b @b,2 8 9 i a b j -9488d -5u -948fi 9 @5,2 k @5,2 b -9488e 7 @2,1 t a b k -948mn -1k -92u9c 9 \
@5,2 l -948ts 9 b -92u28 7 @2,1 t i a g @u,2 -y @z,6 @b,4 6 @6,2 @b,5 a g @10,2 -1v @10,2 @15,5 g -948mo 7 @2,1 v 9 i h b -92tny -1r @1u,1 u @5,2 g @2,1 \
v h @1o,2 -1m @2,1 u @2,1 h i h g @i,1 -6 @2,1 v @i,2 h @5,2 h g @g,1 -1n @13,2 @5,2 h @2,1 w 7 8 l a m @5s,3 -4r @2,1 m @5s,2 -3 -95mlo a @63,9 @b,2 m \
@5s,3 -e @2,1 o @7e,7 @n,6 @63,3 a n @10,3 -1a @d,5 @1b,a @b,3 n @1b,7 @1n,3 b @7e,4 @b,4 @n,2 b l h m c @b,1 -26 @6b,2 @5,2 @6r,3 m @6r,4 l @6r,5 h n \
@i,2 -12 -95mek @n,3 b @5,2 @b,3 @n,2 @13,3 @b,2 m 8 l i a m @5z,2 -65 @64,3 -95mst l @5,2 @b,3 @6f,5 @b,3 a m @6a,2 -1x @6a,1 a @6f,4 a m @6f,4 i a n \
@10,2 -10 -95mzy @15,4 @5,2 @b,3 7 @10,2 -95msu m a n k -95n73 -1o @12,3 @5,1 m -95ne8 a n @10,1 6 @2,1 x l i h m @6q,1 -1w @2,1 w @5,2 @6x,2 x h @1l,2 \
-1q @2,1 w @2,1 i i h n @7h,3 x @5,2 i @k,3 @13,2 -1r @13,2 @k,2 6 7 o 9 p b c -au0mi -5o -au0to k c -avf6y a @5,1 l b -au0mk -4 @2,1 v p g @c,2 -h \
-avfe4 l @h,3 @5,1 m g -avf70 -4 @2,1 w 9 q @l,1 -1a @2,1 1f q @9,1 d @5,1 1g o 9 i p -au17y -4s @2,1 1d p -au1m8 -t @2,1 1e i p -avfse -7 @b,1 1e @b,4 \
1f 9 i @9,1 -10 @6,1 m @5,2 18 @5,2 7 o l p m @1p,2 -2v @1p,2 @1u,4 n m @1j,1 -5 @2,1 x p n @c,2 -i @c,2 -awtrg b n @c,1 i @2,1 z l @23,2 -1e @2,1 1i \
@5,2 f @2,1 1j o l @1x,3 -52 @2,1 1f p -avg6o -u @1m,1 1h @28,4 @2,1 1h @b,2 -v @2,1 1i l @23,2 -12 @h,1 n i @e,1 1b @b,1 p 5 6 r @je,4 s d -92ugh -d9 \
@2,1 n -92unn -5 @8,3 c @8,2 t -92unm -5 -92uur 9 b s @9,1 -b @h,1 i @5,2 c @5,2 a g s d -9490x -z @a,1 o @o,5 @b,3 3 @2,1 n t -94982 @b,3 g @z,4 j s \
@e,1 @z,2 j 9 h @1c,3 -1r @1c,6 j b -92ugj -2 @2,1 v h @u,3 -h @u,3 @h,3 k g @h,3 w 8 9 u a b -92v1x -5k @2,1 u @5,2 h @2,1 v a b -92vg7 -1o @2,1 u b \
-91gvr h @5,1 v u a g @g,1 -z v -92v1w v -92v91 9 @8,2 8 @q,3 g @j,1 -1p @l,2 @5,2 @q,2 w 9 u @16,2 -1s -91ghh 1d h @12,1 -v @2,1 1e @b,3 -6 @2,1 1f @l,2 \
-w @2,1 1f r @gz,4 @3s,3 -3y @2,1 o @3s,3 -949f7 a @43,5 @b,5 9 m @3y,2 -c @34,2 @43,3 -94983 k a n @o,3 -11 @2,1 p @o,5 @b,3 4 @1a,7 n @u,2 -d @u,1 l \
@z,4 l l h @1c,3 -1x @1c,4 d @5,2 m @4l,3 x h @u,3 -i @u,4 d @5,2 n -9490z -3 @2,1 y 8 l u a m @4d,2 -5v @4d,2 v -949mc n -949th 9 m @4i,3 w a m @3o,1 \
-1r w -92vg6 x -92vnb 9 @8,2 8 @2,1 x u a n @r,2 -11 @r,1 a @w,4 a n -949md 8 @2,1 x a n w -94a0m -1t @u,1 a @5,2 o -94a7r 9 n @z,3 y l u h @1l,2 -1x \
@2,1 y @2,1 i @5c,4 1g u h n @a,1 -5 @13,1 z @4,1 j @e,2 -x @2,1 1i 6 r @fb,4 -asng3 -5u -au20j w @2,1 j p g @4,1 d @2,1 x @8,2 9 @f,1 -e q @6,1 1v @5,1 \
1j o 9 u -aso1h -54 -asofr j u p -au2lx 1a @8,1 1h @8,1 -w 9 -aso1j i @2,1 1x r @eb,4 @t,1 -2a @2,1 y @1b,3 n @4,1 f -avgkz 10 @4,1 k l @3,1 -g @2,1 21 o \
l @13,3 -3v @2,1 1j -au307 -y u @5,1 1e @5,1 m l @16,1 j -au2lz 23 4 5 x 7 8 y a z c d -970ru -an @n3,6 a @b,3 1 @2,1 @ne,6 z @nq,3 -g @2,1 p @mc,1 -4 c \
@h,1 c @ms,2 a 10 @r,3 -12 @2,1 p e -970yz -3 -97164 @12,6 @b,5 b 10 @u,2 -g @nb,2 @5,2 b -970z0 n y h z @no,2 -21 @d,3 @5,1 @1c,2 m @b,3 -5 @6,1 @o9,3 \
@o4,2 n h 10 @7,2 -15 @c,3 @1z,3 n @b,3 @n,2 o @n,4 o 8 y i a z @nb,2 -6j @nh,1 b @5,2 m @nm,2 z @nh,1 7 @2,1 x a z @ne,2 -1q @ne,2 @5,2 n @5,2 z -95n74 \
7 @2,1 @z,3 10 @u,2 -13 @z,3 -971d9 n @5,2 10 @x,1 6 @2,1 z a 10 @u,2 -1t @u,1 b @5,2 o @z,2 10 @z,3 z y i h @1o,2 -22 @p,2 @2,1 @8,3 @nr,1 -v @g,2 @of,4 \
@16,2 -6 @2,1 @4,2 @8,3 @f,1 @h,2 @4,2 j 7 8 11 a 12 @3k,2 -4d @4k,1 @4p,3 c @4p,2 @b,3 -6 @6,2 @b,5 a 13 c -98fca -14 @c,3 @5,1 @c,2 o 13 @i,2 -7 @6,1 p \
@n,4 p 11 h @10,3 -28 @j,2 @d,5 12 -970rw -7 @2,1 11 h 13 @4,1 -i @2,1 12 @5,2 i @2,1 13 8 11 i a 12 -971da -6b @2,1 z 12 @2q,2 @5,1 10 a 12 @2o,1 -1v \
-971rk 10 @5,2 i @2x,2 i a 13 @g,1 -15 @2,1 11 @2,1 @8,3 @i,1 -w @2,1 12 @2,1 i 11 i h @d,1 -17 @11,1 1k h @r,1 -w @2,1 1l @b,3 -6 @2,1 1n h @l,1 -y @b,1 \
1o x 7 o y p z @pe,1 -6q @2,1 z z @p3,1 j @5,1 10 p 10 @4,1 -j @6,2 @2,1 j y q @4,1 -h @g,1 1m @5,2 h @2,1 1o o y @pd,3 -5h @2,1 1k @pd,2 -w @2,1 1k i p \
-awucu -7 @2,1 1m p -awur4 -x @b,1 1m y @pj,2 -17 @6,1 q -avfsg 1g 7 o 11 p 12 @13,1 -2m @2,1 13 @1i,2 p -ay8bw k @2,1 1p 11 @8,1 -k @5,1 2b o 11 i @13,1 \
-46 @12,1 q @5,2 1i @5,1 s 11 -awucw g @2,1 2f 5 x r @db,4 s d -95nld -el @kp,4 -4 @lo,4 @b,1 3 @2,1 p t -95nsi @kp,2 b z @jq,2 -e @jv,3 @e,1 @jv,3 a 10 \
@o,3 -12 @2,1 q @o,3 -95nzn a @i,2 3 -95nsj m 10 @6,2 -4 @o,1 m @t,3 @b,1 @d2,4 @16,2 -23 @d,3 @l1,3 m z @l1,3 10 h 10 @c,2 -j @u,4 e @5,1 n 10 @f,1 -4 \
@2,1 12 8 y u a z @kh,2 -6a @km,4 o @5,2 z @km,3 z a z @kh,2 -1v @kh,2 -94a0n p z @3,1 i @2,1 10 u a 10 @j,1 -13 -95o6t z @5,2 i @2,1 11 a 10 @g,1 -1y \
@i,2 @5,2 j @2,1 11 y u h @g,1 -24 @2,1 1j h @a,1 @kp,2 1k @b,3 @l2,2 1l @b,2 -z @2,1 1n r @bz,4 @2n,2 -4i @3h,1 @4f,3 f @3x,2 @b,3 -4 @6,2 @b,4 @bz,3 s \
-9725t -16 @7,2 @5,2 @c,2 o 13 @i,2 -5 @6,2 -95nlf f @bw,3 @5,1 -1m @2,1 12 @5,2 k @2,1 13 h 13 @4,1 -k @2,1 14 @2,1 l 8 11 u a 12 @34,1 -5p @2,1 11 @5,2 \
j @2,1 12 a 12 -95ol3 -20 @2,1 @x,2 @36,3 13 u a 13 @g,1 -17 @2,1 @4,2 k a 13 @i,1 -10 @2,1 14 @2,1 j 11 u h @h,2 @3c,1 1o @3c,2 -10 @2,1 1p @b,3 -5 @2,1 \
1r h @l,1 -12 @b,1 1t x r @bn,4 @n2,1 -71 @2,1 11 @2,1 l p @3,1 h @2,1 1o y @3,1 -i @2,1 29 o y u -avh6d -47 @n1,1 n @5,2 1i -avhkn p y @n4,1 @n6,2 2b r \
@aw,3 -awv5f -2p @p,1 1r @5,2 k @2,1 1v @17,2 -l @2,1 2j o 11 @u,2 -4o @u,1 q -avh6f 1p 11 @3,1 1b @2,1 2l 3 4 14 6 7 15 9 -cl86k -ga @2,1 1v @2,1 15 15 \
9 -cl8s0 -1q @2,1 1x @2,1 17 7 15 l -cmmr0 -l @2,1 20 @2,1 18 15 l @d,1 -1u @2,1 23 @2,1 19 6 7 16 @u,1 -2b @2,1 3g @9,1 -1z 7 -edub0 2t -eduwg 1p 14 6 r \
15 @rm,2 -9n -cl9kj 1z @2,1 @x,2 @py,1 -1y @2,1 3b r 15 l @a,1 -j @2,1 26 @2,1 1b 15 -cla5z -23 @2,1 3m 6 r @9,1 -2e @6,1 1i @5,2 37 @5,1 1p 4 14 x 7 15 \
y @1z,1 -7o @2,1 29 @2,1 @s,2 y -cmncg -20 @2,1 2c @2,1 1d 7 15 -co1bg -n @2,1 3w 15 -co1ww -25 @b,1 3w x @26,2 -2t @26,1 1s -edub4 38 14 x r 15 -cmo4z \
-9c @1d,1 @l,2 @1e,1 -2c @2,1 40 @b,3 -l @2,1 40 -cmoqf -2d x -edvp3 16 @2,1 4g 2 3 17 5 6 18 @15u,4 19 -91ha1 -tu -91hob h 19 -92vuh d @5,1 i b -91ha3 0 \
@d,2 v @d,2 a g @f,2 -z @f,2 @5,2 e -92w8r i g @i,2 -1 @b,5 @5,1 @156,4 @x,1 -1t @2,1 w @2,1 i h g @4,1 e @2,1 x @5,2 j @5,2 8 9 1a a b -91i2l -5v @2,1 v \
@2,1 h a b -91igv -w @2,1 w @2,1 h 1a a g @d,1 -3 @2,1 w @2,1 i a g @d,1 -x @2,1 x @2,1 i 9 1a h @d,1 -w @2,1 1f h @e,2 -903wf 1f @b,3 -4 @2,1 1h @b,2 -y \
@2,1 1h 18 @14c,4 @2h,2 -40 @2s,2 @2x,4 j @b,3 -1 @6,2 @b,5 a n @7,2 -11 @c,4 f @5,2 @b,3 @n,2 k @b,5 l h m -92vuj -1y @2,1 z m @3c,3 y h n @9,1 -j @2,1 \
10 @5,2 j @2,1 11 8 l 1a a m -92wn1 -6a @2,1 x m @37,2 @2,1 y a m @2i,1 -1v @39,3 j 1a a n @i,1 -3 @2,1 y @5,2 j @2,1 z a n -92x1b -1y @2,1 z n @l,2 @5,1 \
10 l @3l,3 -1z @2,1 1j @3l,2 -10 @2,1 1j 1a h @r,1 @3w,2 1l @b,2 -11 @2,1 1m 6 18 o 9 p -asou3 -5z @2,1 1g @5,2 f @2,1 1i 9 @3,1 -e @2,1 1y o 9 -aspmn \
-3v @2,1 1w @5,2 16 @2,1 20 18 o l @o,2 -2c @2,1 1l p -au3ej g @5,1 1n l @3,1 -h @2,1 26 o l 1a -aspml -47 -asq0v k @5,2 1i @5,1 m l @x,1 m @2,1 28 5 6 \
1b @98,4 -904au -e3 -91iva v @5,2 i @2,1 x a g 1c -91iv6 -j -91jgm h @5,2 g @5,2 g @k,1 1 @2,1 y 9 h @l,1 -1c @2,1 1g h @9,1 f @5,1 1i 8 9 1d a -905oq \
-59 @2,1 1e a -906ha -y @2,1 1f 1d a -91k96 -2 @b,1 1g @b,2 -10 @2,1 1h 9 1d @9,1 -w @6,1 h @5,2 1f @5,1 i 1b @7w,4 @1p,2 -2j @1p,1 i @1u,4 i m @1u,3 z a \
n @2b,4 i 1c -92xfm h @5,2 n @h,3 10 l @26,2 -1g @2,1 1k h @c,2 @2p,2 11 @2,1 l 8 l 1d a m @24,1 -5m @2,1 y @2,1 k a m @1u,1 -11 -91l1q z @2,1 j 1d a n \
@d,1 -1 @2,1 10 @2,1 j a n @d,1 -12 @2,1 11 @2,1 k l 1d h @2m,1 -z @2,1 1l @u,1 -13 1d h @l,1 1k @2,1 1o @h,1 -15 6 1b o 9 @41,1 -4g -asqfa 1y @2,1 17 o \
9 -905ou -24 @2,1 20 @2,1 18 1b o l @d,1 -9 @2,1 24 @2,1 1a o l @d,1 -2a -asrta 27 @2,1 1b 17 5 x 18 @ui,4 19 -94aex -91 @aw,3 @5,1 f -94at7 k z @b7,6 \
@b,1 g @5,2 a 10 @7,2 -13 @i,2 @c,3 @5,1 l @b,3 -2 @6,1 m @b,4 m y h z @bc,1 -25 @be,2 @5,2 k @2,1 12 h 10 -94aez -k @2,1 12 @2,1 l 8 y 1a a z @a9,1 -5o \
@2,1 10 @5,2 @b7,2 11 a z @b0,1 -20 @b2,2 @2,1 @br,3 10 -94b7h -2 @2,1 11 10 @i,1 k @2,1 12 a @g,2 -23 @2,1 12 @2,1 k y @bd,3 -13 @2,1 1n h @a,1 -12 @2,1 \
1n @b,3 @cm,2 1p @b,2 -13 @2,1 1q 18 @t6,4 @2n,2 -4n @2y,2 @5,2 h @2s,2 @b,3 -3 @6,1 n @2g,1 h a 13 19 -95ozd -k @3c,3 @5,1 i -95pdn n 13 @f,1 -3 -95ozf \
16 @t0,3 @7,1 -1q @2,1 15 @36,2 h @3,2 @2,1 1u 8 11 1a a 12 @2p,1 -68 @2,1 14 @2,1 k a 12 -94blr -12 @2,1 13 @2,1 @fj,3 13 @38,3 15 @2,1 l a @d,2 -14 \
@2,1 16 @2,1 m @z,2 h @d,1 -18 @2u,1 1t @2u,2 -16 @2,1 1u 1a @a,1 -3 @h,1 o x 18 o y @dp,2 -5e @2,1 1p @5,2 j @2,1 1t y @3,1 -j @2,1 2e o y -au473 -4m \
@2,1 2a @2,1 1c 18 o 11 -avhyz -b @2,1 2i @2,1 1e o 11 @d,1 -2h -avirj 2n @4,1 1d 5 x 1b @7z,4 @bb,2 -e3 -92y12 j @bg,3 @5,1 k z -92xfq 0 @2,1 @5o,3 @c,2 \
-k @c,2 @5,2 i @5,1 l 10 @h,3 13 y h z @bo,1 -1m @2,1 13 @2,1 m h @c,1 j @2,1 1r 8 y 1d a z @ap,1 -64 @2,1 12 @bx,3 @bt,2 -13 @2,1 12 @2,1 @ce,3 10 \
-92ytm -2 @2,1 14 @2,1 l a 10 @bc,2 -92zm6 14 @h,2 y @bp,3 -13 @2,1 1r @9,1 -17 @8,3 1q @2,1 1u @8,1 -19 1b @75,4 @2a,2 -2y @2a,2 1c -94c02 j @5,1 m 12 \
@1z,1 -1 @2,1 16 a 13 @c,2 -l -94cli m -94c06 k 13 @c,1 @5,2 19 11 @2l,2 -1u @2,1 1v h @9,1 m @5,1 20 8 11 1d a 12 @25,1 -6t @2,1 16 @2,1 m a 12 @27,1 \
-17 @2,1 16 @2,1 m 1d a -94de2 0 @e,1 1v a @9,1 -19 @2,1 1w @t,2 @9,1 @6,2 n @5,2 1y @5,1 o x 1b o y @dq,1 -5m @2,1 2e @2,1 1e o y @dq,1 -2j @2,1 2h @2,1 \
1g 1b o 11 -au4zq -9 @2,1 2m @2,1 1c o 11 @h,2 -au6dq 2j @4,1 1i 3 17 14 6 18 15 @l2,1 -eo @2,1 3f 15 @kq,1 -26 @2,1 3j @b,3 @lf,2 3s @b,2 -2f @2,1 3y 6 \
-asou7 -2g -clayn 4z 14 6 1b 15 @1q,1 -9p @2,1 3o @15,1 -2g @8,3 3d @2,1 42 @8,1 -2o 6 -asqfi 1r @2,1 52 17 14 x 18 15 -clayj -64 @2,1 3z -clbr3 -2f 18 \
@5,1 3i @5,1 1j x @16,1 15 @2,1 3t 14 x 1b -clcjq -8j @x,1 1d -clcjy 3f @2,1 2e 1 2 1e 4 5 1f 7 8 1g a 1h @1hf,2 -kp -98fjg o @5,2 d @5,1 p 1h -98fcc -8 \
@2,1 13 a 1i @4,1 -i @6,2 @5,2 i @2,1 14 1g h 1h -970rw -1p @7,2 @4,1 j h @5,1 l @2,1 1q 8 1g i a -98fxq -5p -971da 1l a @1gj,3 1l @b,3 -4 @2,1 1n a \
-98gc0 -y @b,1 1p 1g @1gh,3 -1c @2,1 1p @1gh,2 -z @2,1 1r i @k,1 -6 @5,1 s 7 8 1j a -99tws -3d @2,1 1n @5,2 o @2,1 1r 1j @1o,2 -o @2,1 1t @8,1 p 8 1j \
@1f,3 -4e @2,1 1q @1f,2 -z @2,1 1s i -99ui6 -5 @5,1 t 1j @19,2 d @6,1 u -98fxs 1s 1f 7 o 1g @1fw,2 -5j @2,1 1s -azmwc n 1g @5,1 19 @2,1 2k o 1g -ay8xc \
-4m @2,1 2j @2,1 1c 7 o 1j @i,1 -i @2,1 2k @2,1 16 o -aznhs -1y @e,1 3r 5 1f r @4t,4 @1a9,2 -e8 -972cz o @5,2 f @5,1 p 1h -9725v -5 @2,1 15 a 1i @4,1 -k \
@2,1 16 @2,1 k 1g h @4,1 -m -95nlf 1s @5,2 n @2,1 1v 8 1g u a -972r9 -6a -95o6t 1p a -95ol3 -11 @2,1 1q @b,3 -3 @2,1 1t a -9735j -13 @2,1 1u 1g u @k,1 \
-1e @h,1 q u @e,1 1s @5,1 t r @4h,3 -98gqb -3j @2,1 1t @5,2 q @2,1 1x 1j @1f,1 -q @5,1 2m 8 1j @16,3 -4t @2,1 1w @16,2 -15 @2,1 1y u -98hbp -3 @5,1 t 1j \
-972rb f @2,1 2j 1f r o 1g -awv5f -5i -ay9pv 2m @4,1 1a o 1g -awvqv -29 @2,1 2k @2,1 19 r o @e,1 -c @2,1 3k o -ayabb -1u @b,1 38 4 5 1k 7 8 1l @62,1 -ap \
-9b8h8 2n @4,1 15 8 1l -99ui8 -22 @2,1 2n @2,1 14 7 8 -9cn1o -9 @g,1 3m 8 -9b92o -1u @2,1 38 1k 7 o -b11gs -2o @2,1 34 -b1228 -1m -b2g1c 2q 5 1k r 8 1l \
@2t,1 -8d -99var 2k @4,1 1b 8 1l -98hbr -2a @2,1 2p @2,1 11 r 8 -9b9v7 -7 @g,1 32 8 -99vw7 -1p @2,1 2v 1k r -azoab -2b -azovr 1a -b12uv 2h 1e 4 14 1f 7 \
15 -cpfvw -9c -co1bg 3s -co1ww -1z -cqugg 2w -egng0 25 @e,2 r -co2pf -3f -cmoqf 1c -cph9z 2s -efa9j 1v 4 14 -cs90w -u -xbk -39z -ypj 0 2 1e 17 5 1f 18 \
@7c,4 @oi,2 2sw @oi,1 o @of,1 j 1h @3,1 l @2,1 18 a 1i @4,1 -m @2,1 19 @2,1 n 1g h @4,1 -o @ok,1 1y @5,2 @o,2 1y 8 1g 1a a -95prx -6u @2,1 1u a -95q67 \
-16 @nl,1 1v @b,3 -2 @2,1 1z @b,2 -19 @2,1 20 @n,2 @o2,1 -1g @h,1 r -95prz 1x 18 @76,3 -973jv -2t @2,1 1z @5,2 q @2,1 1u 1j @1j,2 @5,1 2o 8 1j 1a @10,1 \
-50 @x,1 p 1a -974cd 1w -974qn o 1j @x,1 l @2,1 2f 1f 18 o 1g @o9,1 -57 -awwjf 2j @od,3 1g @ob,1 @od,2 2m @2,1 16 18 o @e,1 -8 @2,1 32 o -awxbz -1v @b,1 \
2y 5 1f 1b @3q,4 @ks,1 -e0 @l3,2 @2,1 n a 1i @4,1 o -95qkm 1d @l4,2 1g @l8,2 -n @2,1 1x @c,2 8 1g @kt,3 -56 @2,1 1z a -94e6m -1c @ki,1 20 @l4,4 @2,1 1y \
@b,2 -1a @2,1 1x 1g -92ytq -1a -94de6 2o 1b @3e,3 @19,1 -2p @2,1 1v @2,1 t 1j @3,1 16 @2,1 27 8 1j 1d -95ryi -4p @r,1 n -95rym 1z @2,1 11 1f 1b o -avjk6 \
-2d @l4,1 3g o @l1,1 -25 @2,1 3a 1b -awy4m -4 -avky6 12 17 5 1k 18 8 1l -98i4b -5u @2,1 2h @2,1 z 8 1l -974cf -1z @2,1 27 @2,1 12 18 8 -99wor -3 @e,1 2o \
-98iwv -1k 1k -ayb3z m -103j -39g 5 1k @9c,3 -97552 35r @2,1 27 @2,1 w 8 -976j2 -1w @1u,1 2u 1b -98jpi 1 @7,1 z -aycpa i 1e 17 14 1f -cmpj3 -3p -co43j 3i \
-103j -3b3 @8,2 @kq,1 39r -11ou -39r -11ou 0 -103y 0"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block106
