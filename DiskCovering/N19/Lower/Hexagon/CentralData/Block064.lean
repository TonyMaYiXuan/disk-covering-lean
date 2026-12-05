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

/-! Deterministic central-range partition subtree with 513 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block064
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (3 / 8), (642857142857 / 1000000000000)], ![(4589 / 6400), (7 / 16), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨1641, "y 1 d w 2 49tc17q3 6dp3394w 0 6wb 9vk 1 p 1s 2 8dh6b0qn cre66i9s 0 dlz jr4 1 1d 3k 2 uge49t5 19xtf1ts 1 1f 3k 0 dz9 jr4 2 22llutuh 36ujjmkg 0 \
s55 13i8 2 129ettlh 1lf9rta8 2 1qr8d615 2jvmu3nk 2 8mpey4sx @u,1 2 8o8sdzhb @x,2 5jz 7wg 1 2p 74 1 2r 74 1 2t 74 2 8l61ia4j @f,1 1 2v 74 2 13lv36xt @u,1 \
0 rel @10,2 4f752p3f @1x,1 2 vj5iyvt @1i,2 r 1s 1 1h 3k 1 1j 3k 1 2x 74 1 2z 74 1 31 74 1 33 74 2 1rtzrv3t @1o,1 0 1 2 3 4 5 -9eyqh 126 6 -9dk61 1e @5,1 \
x 7 5 -9dlr1 -9 @2,1 1g 5 -9c7z5 -f @2,1 1h 4 5 -9gdax -2r 8 @i,1 @k,5 -9f0bh -7 @k,3 -9dmjl -f 8 @3,1 1h @2,1 y 3 4 9 6 a -b4rpx -4k -b4sih 13 a -b66ad \
-6 @5,2 @b,3 -k @6,1 14 @5,2 -8 @5,1 15 7 9 6 -b3eql -1b -b4tb1 x 6 b @6,1 k @2,1 r @5,2 7 @5,2 9 6 -b3fj5 -24 @2,1 y 6 c -b3fj3 l -b21cx j @5,2 e -b3fxd \
k 4 9 8 @1i,2 -4f @1c,3 @1n,2 -b672x 14 @b,3 -m @1i,2 @5,2 -8 @b,1 16 7 9 8 @1l,1 @1n,2 y 8 b @4,1 k @2,1 r @5,2 7 @5,2 9 8 @1d,2 -24 @1d,2 c -b4u3j f \
@5,1 j @b,3 1 @b,4 @1t,2 l d 2 3 e 5 -9c8rp -6w 6 -9au79 1i @5,1 y 5 -9auzt -1g 6 @3,1 1j @2,1 y e 5 -9dnc5 -1l 8 @f,1 @h,2 z 5 -9c9k9 -1g 8 f -9auzr 1j \
-9ave1 j f -9c9k7 g -9c9yh j 3 e 9 6 g -b21r9 -2y @2,1 s @5,2 7 @2,1 r 6 b @4,1 -6 h @c,2 @2,1 h @8,2 -b i @8,4 9 6 f -b22jr -2p -b0odl j @5,2 g -b22y1 j \
6 f b @7,1 2 -b0nzb t b @f,1 -9 @2,1 s @b,3 -d @2,1 t b @l,1 -9 @2,1 s e 9 8 g -b3gbp -30 @2,1 s @5,2 7 @5,2 8 b j @1h,1 -7 @7,1 h @5,2 b k -b3gbn h \
-b225h l b l @c,1 -v @e,2 l @c,2 b @c,1 k @5,2 -2 -b3gpx k 9 8 @23,2 -3a @23,2 f -b3h47 g @29,3 @2,1 t 8 @20,3 -r @20,6 t @2b,a t 2 3 m 5 6 -99h7x -7x \
-9avsd y 6 n @6,1 l @2,1 s n @9,1 7 @2,1 s 5 6 -99i0h -2b @2,1 z 6 o -99i0f l -99iep i @5,2 i @5,2 m 5 8 @m,1 -23 @2,1 z 8 @u,2 k @2,1 t @z,6 8 -9awkx \
-2b @2,1 z 8 o -9awkv @z,2 j @5,2 h -9awz5 j 3 m 9 6 g -b0orx -2x h @3,1 s @2,1 i @8,2 -b i @8,4 6 b @f,2 -o @2,1 h h p -b0orv c -azalp j @5,2 -2 -b0p65 \
k b i @7,2 -v @7,1 @c,3 -1 @5,2 @b,3 -8 @i,2 @n,5 9 6 o g -b0pkf -3e @2,1 t g -azbe9 -b @2,1 t @b,3 -c @b,3 -b0pyp -a @2,1 t 6 o b -azazz -p @2,1 t b \
@l,1 -a @n,3 b @l,1 -d @2,1 u b @n,2 i @c,2 @2,1 j m 9 8 g -b23cd -3k j @3,1 t @2,1 i g l @4,1 -b @6,2 @5,2 b @5,2 8 b @2j,3 -p @2o,3 -b23cb @2o,3 @b,3 \
@2o,4 @b,1 @3b,4 l @7,2 @3b,4 @n,2 -b23ql k @b,3 -9 @n,5 @b,2 9 8 @30,3 -3f @30,7 o g -b244v -c @2,1 u @b,2 -b @2,1 u 8 @30,3 -q j @o,2 @2,1 j @33,2 -t j \
@g,2 @2,1 i @h,3 -v l @3i,2 @2,1 i b l @d,1 -s @f,2 @5,2 c @5,2 1 2 q @i9,3 -d3 r @3,1 1f @2,1 @i9,5 @2,1 1h 5 -9f141 -e r @i9,3 z 4 5 -9hrvd -3t s @n,2 \
@5,1 y 7 5 -9gevx -6 @2,1 @n,3 -d s @3,1 1h @2,1 10 q 4 9 r a -b7kut -4t @gt,1 15 @5,2 -7 @5,2 r @h4,2 -n @h4,2 @b,2 @h9,5 r -b67vh -1b @2,1 z @h4,3 j \
@h9,3 @9,1 8 @2,1 r 9 r @gt,2 -24 -b4uht @h9,4 @5,1 l @b,3 -1 b @7,2 @2,1 s @8,2 -e @8,5 4 9 s @1j,2 -5c -b7lnd 15 a -b8zf9 -7 @5,1 16 @b,3 -o @6,1 17 \
@5,2 -9 @5,1 18 7 9 s @1z,2 -b7mfx z s @1u,2 j @1u,2 @1z,4 s 9 s c -b68nz @1z,4 @5,1 g -b6929 k @b,3 @1z,7 @8,1 -d b @f,1 @8,2 t d 2 q @ix,3 -7t r @3,1 \
1i @2,1 z 5 r @iy,2 -9do4p 10 r @iv,2 k @iv,2 @j0,4 k e 5 -9f1wl -26 s @o,1 1j @5,1 10 5 s @o,1 @q,3 s f -9do4n k -9doix j @5,2 h @5,1 k q e 9 r @hs,2 \
-34 @hx,3 -b4uw5 8 @2,1 s r b t @a,1 -8 @2,1 i t @he,2 a @he,1 @ho,3 -3 @5,2 b u @i0,2 @o,1 i u @h,6 -b4uw3 @h,3 9 r @hv,2 -3b g -b3hih j @2,1 t @8,2 -c \
@8,2 k @2,1 s r f b @a,1 -r @2,1 t b @a,1 @i3,5 @9,1 -d @b,5 @2,1 u e 9 @2c,3 -33 @2c,2 @2h,5 s b v @5,1 -8 @20,2 v @1v,2 b @20,5 -b4vad l b w @f,1 @2h,3 \
w @c,2 a @c,1 m @h,5 9 s f -b4von -3d @29,4 t @8,2 -c g -b4w2x k @2,1 t s @26,3 -s @26,7 f b @l,1 -d @2,1 t b @l,1 -8 w @w,2 @3h,2 2 q m 5 r -9cact -8m \
@2,1 10 r n @4,1 k @2,1 s @5,2 8 @2,1 t 5 r @je,2 -2c @je,1 i o -9cb5b i @jj,2 @b,3 2 n @7,2 @2,1 t @8,2 -b @8,5 m 5 s @y,1 -2z -9dox9 11 @16,3 @1b,2 t n \
@9,1 8 @2,1 t 5 s @16,2 -2d -9cbjl j @1b,3 @5,1 k s o n @7,1 1 @2,1 t @16,2 -a @2,1 u @b,3 -c @2,1 u n @l,1 -a @2,1 u q m 9 r g @ib,2 -3y @i2,2 t @gx,2 b \
@gx,2 @h2,5 g u -b3hwt -u @2,1 i u @h,6 -b3hwr @h,3 r b @u,3 -1a @u,6 l @b,3 -a @6,2 @15,5 b @10,3 -v @10,6 l @b,3 @n,7 l 9 r @ij,3 -3h @2,1 t g -b24j5 \
-a @2,1 u @iu,7 @b,3 t r o b t @b,1 -r @2,1 j @iv,2 b @5,2 b t @iy,2 @2,1 j @5,2 @j5,2 j o b u @g,1 -w @i,2 @5,2 @n,4 u @14,1 -t @2,1 j @5,2 c x -b24j4 j \
-b24q9 a m 9 s g v @3v,1 -3y @2,1 j v @2s,2 b -b3ib1 @2x,4 @5,1 l g w @f,1 -v @h,2 w @c,2 a @c,2 @h,5 s b @u,3 -1c @3g,3 @d,3 k @b,3 -9 @b,6 l b @10,3 -w \
@1h,4 -1 @c,2 @b,3 -b @6,1 m @n,5 9 s o g -b3ipb -3j @43,6 u @b,3 -c @2,1 u g -b3j3l -a w @c,1 v @3b,2 s o b v @p,1 -1c @3p,2 @5,2 @3u,4 @h,2 @3u,2 k v \
@3s,2 b @3s,2 @5,2 9 @5,1 b o b w @m,1 -17 @19,1 k @5,2 b @5,1 j b @1c,2 @4n,3 w @o,2 c @t,7"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block064
