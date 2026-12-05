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

/-! Deterministic central-range partition subtree with 681 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block088
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (1 / 4), (3 / 4)], ![(1207 / 1600), (3 / 8), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨2172, "17 2 a95loijf cre66i9s 0 2f 3k 1 5 g 0 367 4xs 1 9 w 2 1zdbmqmh 2jvmu3nk 0 65r 9vk 2 2ir0z9yh 36ujjmkg 1 j 1s 2 4vck757f 6dp3394w 0 6j1 9vk 1 h \
1s 0 d8p jr4 1 b w 1 l 1s 1 n 1s 2 9trv9zrl @1c,2 2i1 3y8 2 18zo4ob5 1lf9rta8 2 a62ust6n @9,2 cvf @o,2 17 3k 1 19 3k 1 1b 3k 2 9nmdil23 @f,2 3jh 4xs 0 \
6wb 9vk 0 dlz jr4 0 dz9 @3,2 79l @9,2 ept @6,2 2vb 3y8 1 15 3k 0 rel 13i8 0 5jz 7wg 0 s55 13i8 2 algl7byh @10,1 2 57njpymh @2c,1 2 r w 2 5646a3y3 @6,2 \
23od9ix5 @2x,1 2 2o4u0rbt @2u,1 2 auotug0r @1i,2 1 2 3 4 5 6 -3rmhn ox -5hfh7 33 7 6 -3ovxe -u -5g3he 37 6 -3niqx -25 -5eqax 38 5 6 -3t123 -2v 8 -5iu1n \
33 9 -5iu1g 1v -5hgnv 1b 7 6 -3qahu -3x -5hi1u 37 6 -3qbvt -23 -5g4vd 39 4 5 a b -778gr -46 -78n17 1u @5,2 1e 9 -778gk 1v -779nf 1c 7 a -5eowy -3x -77b1e \
3c a @1c,1 -27 @2,1 3e 5 a 8 9 -78n10 -3c @j,2 9 -7a1lg l -78o7v 1c 8 9 -8zul0 0 @b,1 1e 9 c @h,1 j @8,1 1o -8zvrv -9 7 a 8 @11,1 -3z @2,1 1y @5,2 1f \
@2,1 1z a 8 @17,1 -45 @2,1 1z @5,2 1h -77cfd 20 3 d 5 6 e @2v,1 -bq -3ufmj 1x e 9 -5k8lw 17 -5iv8b 1b 9 -5ln6c n -5k9sr 1c 7 6 -3t3mq -3y e @31,1 39 \
-5iwma 1z 6 -3rqg9 -43 e @34,1 3b -5hjft 21 5 6 f -3vu6z -51 @2,1 1z f @u,2 16 g -5k9sn 1d -5kae3 o 9 h -3vu6s -1 -5n1qs 1m g -5lod3 -8 -5loyj p 7 6 \
-3ui76 -4o f i -5kb6m 3a -5ix7m n @5,2 1f -5kbs2 o 6 f @1f,1 -4t -3t50p 23 f j -5iy05 19 -5hk15 m @5,2 1i -5iyll m d 5 a e 9 k @5e,1 -7e @41,1 1m g \
-7a2s7 -9 -78ot7 p 9 k @2u,1 -4 -7bg5w 1n @b,2 -8 -7a3dn p e 9 c @l,1 -s -9195g 1o g -8zvrr -8 -8zwd7 p 9 c @l,1 -6 l @c,2 @2,1 11 g c @r,1 -18 @h,1 1q c \
@15,1 -10 @k,1 1r 7 a e -78plu -6i i -78plq 21 -78q76 n e i -77b1a r -77bmq o i c @c,1 1e @8,1 1r -8zxr6 -12 a e @52,1 -4w j -78qzp 21 -77d0p n @8,2 t j \
-77cf9 23 @8,1 o 5 a f 9 k @4a,1 -69 m @2g,2 @2,1 10 g k @4g,1 -17 @1u,1 1o k -5ivtn -z @2o,1 1p @k,3 -1t n -7cuqc 1n o -7cuq9 12 -7bgr8 s @n,3 -20 \
-7bhcn 1p k @56,1 -z -7bhy3 1q f 9 c @16,2 -2n @2,1 11 m @31,1 o o -92npt 11 -919qs t @36,3 -20 -91ac7 1r c @1c,1 -10 -91axn 1r 9 c n o -7bg5t -1z @1a,2 \
@1f,2 9 @5,1 t n @u,2 -4 -92ob8 t @5,2 8 @5,1 u g c @1o,1 -21 n @10,1 1s @2,1 12 @12,2 -22 n @13,1 1s @2,1 13 7 a f i k -5iwm6 -7q -7a466 1q k -5hin6 -12 \
@4f,1 1r @b,3 -c @b,1 1r k @76,1 -12 -7a4rm 1r f @4l,3 -12 -8zx5q 1s c @l,1 -13 @4o,1 1t i c @l,1 -d -91bq6 1s c @l,1 -12 @b,2 a f j k -5hjfp -6t @50,1 \
1r -78rl5 -14 j k @7p,1 1h @8,1 1s k @7x,1 -14 @b,1 1t f j c @5a,1 -12 @2,1 1u c @5d,1 -15 @2,1 1u j c @l,1 -d -8zyjp 1v c @l,1 @b,2 1v 2 p 4 5 q b @d5,2 \
-he @cb,3 @c8,1 h @5,1 1f b @6,2 3 @6,1 1h @5,2 f @cj,1 1i 7 q @cb,1 -41 @2,1 3j q @6v,1 -29 @2,1 3l 5 q @da,3 -3u @j,1 1g 9 r @10,2 @2,1 1q @90,4 @h,3 s \
@a,1 -q @2,1 1r @k,1 -7 @8,3 f @8,2 @k,2 -7 @k,1 s 7 q @ds,2 -4v @2,1 20 @5,2 1l -8zx5u 21 q 8 @1j,1 -4a @2,1 21 @5,2 1n @2,1 22 4 5 t @2f,3 -6t @17,1 1k \
@5,2 d @5,1 1l @2q,4 @6,1 1n 9 u @6,1 b @2,1 1v @1q,2 7 t b @1a,1 -46 @f7,2 @5,2 1t @1f,1 20 t @17,1 -4d @2,1 3v 5 t 8 9 v @q,1 -4g @2,1 1t @2i,3 v \
-asgpg d @2,1 1u @2i,2 -6 @2i,1 @k,3 @1c,2 -t @c,1 1w @k,1 -6 9 u @6,1 b @8,2 g -ashw7 -5 @k,1 v 7 t 8 @1g,1 -54 @2,1 23 @5,2 1s @2,1 24 t @2x,2 -4h @2,1 \
24 @5,2 1u -8zyjt 26 p d 5 q e 9 r @a8,1 -dv @4p,4 @45,2 r 9 r @dn,2 -a @2,1 10 l @f,1 @j,2 10 g r @i,1 -17 @2,1 1t r @l,1 -11 @2,1 1t e 9 s w @j,1 -2o \
@2,1 11 @5,2 r @28,1 11 @15,2 -17 @2s,2 9 s l @a,1 -e @c,2 @5,2 s @h,3 s @i,1 -16 @2,1 1v s @l,1 -12 @2,1 1v 7 q e i @9w,1 -6u @ep,1 q i r @6,1 1d @2,1 \
1u @9q,1 -14 @e,3 u @6,1 s @5,2 1d @5,1 r q @es,2 -54 j @95,1 24 @92,1 p @8,2 x @8,2 26 @8,1 q 5 q f 9 r m o -9195d -70 @dl,1 u @cr,3 @dq,2 @b,3 -3 @b,3 \
@5,1 7 @5,1 v g r @cx,1 -22 @2,1 @3f,3 @h7,2 1t 9 r @dq,3 -25 @z,5 @dq,1 v @b,3 -5 @u,2 o x @c,2 @2,1 w @8,1 -1 g r @e2,2 @13,2 13 @5,2 q @2,1 14 r n \
@17,1 -24 @e5,2 @5,2 @1g,2 14 f 9 s m o -asgpd -3y -ashas v @5,2 7 @5,2 @b,3 -4 @6,1 w @b,4 w g s @7e,1 -23 @2,1 1w @4o,4 1w 9 s n @j,2 -2b @o,3 y -atv9t \
7 @2,1 x @8,1 -1 @e,3 -5 @6,1 x o z @13,2 @2,1 @e,2 0 g s n @14,1 -24 @2,1 14 @5,2 @1d,2 15 s -asihn -26 @2,1 1x 7 q f @5u,3 -71 @2,1 1v r @5v,2 @2,1 1w \
@b,3 -h @2,1 1w @b,5 f i s @a,1 -14 @2,1 1y s @a,1 -15 @2,1 1y @b,3 -j -asja6 @b,3 @n,2 1z q f j r @fz,1 -79 @6d,1 1w -8zz55 -16 j r @6,1 1h @2,1 1x r \
@6m,1 -16 @b,1 1y f @6u,2 -13 @6,1 s j s @6,1 1i @2,1 20 s @9,1 -18 @2,1 21 d 5 t e 9 v w @8x,1 -ai @8z,2 @5,2 t @2,1 12 @bt,2 @9l,2 u 9 v @9g,2 -h @c,2 \
@5,2 @h,2 13 g v @i,2 @2,1 1y v @l,1 -13 @2,1 1y e 9 u @10,2 -2w @o,2 @2,1 v @12,2 -4 @41,1 w 9 u @x,2 -l @x,2 @5,2 @dy,2 13 g u @i,1 -16 @2,1 21 @k,1 \
-14 7 t @a6,3 -59 @a6,6 u @b,3 z @6,2 i @40,1 @b,2 w t e @dk,1 -5g @3f,2 27 @34,1 @8,3 11 @2,1 2a 5 t f 9 @7p,4 -73 @6n,3 @5,1 6 @5,2 @80,5 y @5,2 5 @5,1 \
z @33,3 -25 @33,3 @22,1 -12 @2,1 1z 9 v @7m,3 -2i @o,3 -cl2tt @z,2 y n @6,2 @7x,2 z @5,2 @z,2 10 g v @7p,2 -26 @7p,2 @2,1 u @12,4 20 f 9 u @1r,3 -34 @s,4 \
4 @s,2 m @3v,1 -4 @8,2 14 @8,1 11 @40,3 -27 @2,1 22 u @41,2 @2,1 23 9 u @1o,3 -2q @r,2 @w,3 -cl3f8 11 @1z,5 11 @b,4 12 @z,3 -28 @2,1 23 @z,4 24 7 t f i v \
@4s,1 -7k @2,1 20 v @90,3 21 i v @4y,1 -m @2,1 21 @b,4 22 f @59,2 -16 -asjvm x i u @6,1 1g @2,1 25 u @9,1 -17 @2,1 26 t @8x,3 -7u @5i,2 j v @6,1 1j @2,1 \
23 @8,1 -19 @e,3 10 @6,1 w j -asko5 1j @5,1 x 1 2 10 3 4 11 6 -3nk4w -142 -3m5kg 3a -5et2v -2c 11 6 -3oypc 2w -5erow 3b 6 -3nliv -2c @b,1 3d 4 11 a @a,1 \
-1j @2,1 3g a -3m6yf -2f @c,1 3i @b,3 -n -77dtc 3i a @9,1 @b,2 3k 3 4 12 -3m8cf -dd -3m9xq u 12 6 -3nmwv 33 @8,1 3f 6 @9,1 -2k @2,1 3g 4 12 a @a,1 -1e \
@2,1 3k @9,1 -2o 12 a -5eugv 34 @2,1 3m a @9,2 @2,1 3o 10 3 d 11 6 -3qd9s -9g e -5g69c 3c @2,1 22 6 -3qenr -4e e @1k,1 3f @2,1 23 11 6 f @i,1 -2f -3rru8 \
24 f 13 -5hkto 1a -5hlf4 l 13 -5ize4 1k @5,2 6 f @r,1 -51 @2,1 24 f -5g7nb 1c 14 -5hm7n 26 -5g88n k d 11 a e @2v,1 -4k @2v,1 23 e @3,1 1h @2,1 24 a @1f,2 \
-4j @2,1 24 @5,2 1i @2,1 25 11 a f 13 -77dt8 -2p -77eeo m 13 k @1l,1 1k @8,1 1t k -5g6uo -16 @b,1 1u @h,3 -10 @6,1 n 13 c @6,1 @h,2 1w c @9,1 -18 @2,1 1w \
a f 14 -77f77 -77 -5eto7 l 14 k -5g7n7 1n @8,1 1u -77fsn -19 f -77f7b w @g,2 29 @8,1 n 3 d 12 6 -3p1hb -gs e @4d,1 3g @47,1 24 6 -3noi6 -4o -5ew26 3i 12 \
6 f @f,1 -7 -3qg1r 26 f @f,1 1c 15 -5g917 27 -5g9tr j 6 f @l,1 -5a -3p32m 26 f @o,1 1e 16 -5ew1y 28 -5exfy i d 12 a e @p,1 -4f @2,1 25 @5,2 1k @2,1 26 a \
@l,1 -4v @2,1 3r 12 a @16,2 -f 15 -5eugr 28 -5ev9b k @8,2 z 15 -77gl7 2a @8,1 m a @19,2 -5l @2,1 29 @5,2 1l @2,1 2b 2 10 p 4 11 q @4x,1 -ep @2,1 3o q \
@4k,1 -2i @2,1 3q 11 q @51,1 -v @2,1 3q @b,2 -2j @2,1 3t 4 11 t @a,1 -1k @2,1 3y t @a,1 -2o @2,1 41 @b,3 -15 @2,1 41 t @40,1 -2o @2,1 44 p 4 12 q @3u,1 \
-ev @21,1 3s q @7z,1 -2s @2,1 3v 12 q @9,1 -r @2,1 3w @b,2 -2t @21,1 3x 4 12 t @a,1 -1e @2,1 43 t @c,1 -2y @2,1 46 @b,3 -10 @2,1 47 t @l,1 -30 @2,1 4b 10 \
p d 11 q @7g,2 -bl @2,1 26 @5,2 1n @2,1 28 q @7g,2 -4r @1w,1 27 @5,2 1p @5,1 29 11 q @74,3 -32 @6t,1 o 13 r @6,1 1l @2,1 1z r @9,1 -1a @2,1 20 f 13 \
-8zzxo -11 @6,1 q @5,2 1l -900j4 r q @71,2 -5n @71,2 2b @71,1 o @8,2 11 @8,2 2d @8,1 q d 11 t @1u,2 -50 @2,1 29 @5,2 1x -8zzxs 2b t e @m,1 -51 @2,1 2b \
@2,1 1y 11 t f @d,1 -14 @1c,2 2e @1c,1 @8,3 14 @2,1 2h t @19,2 -59 @2,1 2g @5,2 1z -901br 2k p d 12 q @77,2 -ie @2,1 28 -77glb 1r q @3q,1 -2u @2,1 41 12 \
q @71,2 -o @c,1 2c f @f,2 @2,1 2f q @6y,2 -5b @2,1 2e @5,2 1t @2,1 2g d 12 t @g,1 -48 @2,1 4d @4r,2 -33 @2,1 4h 12 t @u,2 -z @2,1 2i @5,2 21 @2,1 2m t \
@u,2 -5s -77i6m 2k @2,1 24"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block088
