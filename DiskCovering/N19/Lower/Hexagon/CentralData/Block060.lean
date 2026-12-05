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

/-! Deterministic central-range partition subtree with 217 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block060
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(337 / 320), (1 / 4), (267857142857 / 500000000000)], ![(481 / 400), (1 / 2), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨759, "10 1 3 8 2 1i553lft 2jvmu3nk 0 2s9 2gw 1 5 g 0 5dv 4xs 1 9 w 2 76epz5rz cre66i9s 0 al3 9vk 1 h 1s 2 vj5iyvt 1lf9rta8 0 kzj jr4 1 x 3k 2 1du3gt55 \
@x,1 2 73bz3gf7 @l,1 1 z 3k 0 lct jr4 2 3oa3va8r 6dp3394w 2 q5chhih 19xtf1ts 2 7fmym9u9 @f,2 j 1s 1 11 3k 0 ayd 9vk 1 b w 1 l 1s 1 n 1s 0 5r5 4xs 0 gb e8 \
2 7v0p0sm3 @r,1 2 1x7stch5 36ujjmkg 2 40l3e3nt @13,1 1 7 g 1 d w 1 p 1s 1 r 1s 1 f w 1 t 1s 0 1 2 3 4 5 6 7 8 9 a b c -13hnh7 1pw -13hnvh 2a @5,2 -1m \
@5,2 @b,3 -18 @6,1 2b @5,2 -1n @5,1 2c d -13ho9r -6 -11p2jm 2c 9 a e @d,2 -5k @t,6 2b e -15a9lp -1a @2,1 p @n,2 29 -13hoo2 2d 8 9 f b @b,1 -4v @2,1 o \
@2,1 14 @f,2 31 @f,1 2i 9 f @9,1 -5z @2,1 1s -13ho9u 35 g 7 8 h -11p351 -h -11p3qh 2f @5,2 -w @5,1 2h 8 -13hp9l 2 @2,1 1k 7 8 i -zwiel -q -zwj75 2j \
-11p4j5 -w @2,1 2t 6 7 j 9 a k @21,2 -fx @2j,2 @18,1 -1o @2,1 12 @1l,2 30 @1l,1 2g 9 a @9,1 -5t @2,1 1q @b,2 34 @1w,2 j 9 @9,1 -57 -15aaea 51 9 -172vq5 \
-3o @5,1 56 g 7 j @1u,2 -e @1u,1 2k @1r,1 -y @2,1 2k 7 @1l,1 10 @2,1 4l 5 6 l 8 @q,2 -ez @q,1 55 @5,2 -3t @5,1 5a @b,3 -2u @6,1 5i @5,2 -44 @5,1 5n g \
-15abe1 -a -13hqnl 5r 6 l j @d,2 -dk @d,1 5e @5,2 -3z @5,1 5j @b,3 -33 -172wiq 5s 9 -18vhul -4c @5,1 5y @t,2 -6 @t,1 65 4 m 6 7 n @2v,3 -lm @2,1 1r @t,1 \
37 @s,2 -3j @5,1 52 n @6,2 -2y @1x,2 @5,2 -3u @5,1 5f g 7 @2p,1 -a @2,1 4a @11,1 17 6 7 o @g,2 -cq @g,1 57 @5,2 -3q @5,1 5c @b,3 -38 @6,1 5k @5,2 -41 \
@1u,1 5p @1u,2 -5 @t,1 5u m 6 l @1f,3 -c4 @e,1 5o @5,2 -47 @5,1 5u n @2j,2 -3e @6,1 65 -18vhuq -4m @r,2 6a -15acs1 6m 6 l o @f,2 -fc @f,1 5z @5,2 -4f \
@5,1 66 @k,1 -3p -172xip 8g 3 p 5 6 q 8 @f,2 -da @3i,2 @5,2 -4j @5,1 64 @k,1 -3a g -172xih 85 @14,1 74 6 q j @f,2 -gm @f,1 6a @f,1 -4s -1ao3z6 2v @11,1 \
8t 5 6 @6,1 -79 -18vjn5 fe 6 -1cgq3m -c9 @5,1 gu p m 6 q @l,1 -mv @f,1 4i @l,1 9o @k,2 -ay @f,1 fd m @l,2 -97 @6,1 id @5,2 -er @5,1 j8 2 3 r 4 5 s 7 \
-zwjzt -xr @2,1 4x 7 -y3zgh h @2,1 5k @b,3 -7a -11p649 55 -zwlkx p 5 s @6,1 t @6,1 6v -13hs8x -2n 4 5 t -y411l -3c -wbgi9 6d @5,2 -1o @5,1 77 -zwn69 20 r \
4 m @o,2 -hi @o,1 6e @5,2 -24 -11p7pd 72 @t,1 a 4 @i,1 1x -11p9ap eh 3 r -1730ht -c9 -13hvf5 f8 @5,2 -52 -cpd -36n 1 2 u 4 v 6 7 w @5e,2 216 @62,1 5h 9 \
-174aal -3x @3u,1 5m w @40,2 -3i @6,1 5v @5,2 -4a @5,1 62 @5m,2 -1 @4i,1 6a 6 7 x @o,2 -ef @8p,3 @5,1 -45 @57,2 x @43,1 -3u @2,1 1p @55,2 6k @n,1 6v v 6 \
l w @b,1 -eh @2,1 1o @4d,1 2h @4i,1 99 @4i,2 -a1 @5,1 eh 4 y 6 7 z 9 -175ov1 -ix @6n,2 -175ov6 -4f -18wwf6 24 @g,1 91 6 -18yazm -9d @5,1 dy y @r,2 -9i \
@4y,1 fx @53,2 -c3 @5,1 hq u p v @8,2 -ju @8,1 gy @5,2 -da @5,1 im @b,3 -bz -1ao5rl iy -1e9c8h -ek p y @9,2 -71 @9,1 j4 @9,1 -ep @2,1 7g 2 u r 4 v @4h,1 \
-b5 @2,1 5a -15aedd 8f @4c,1 2p @4c,2 -53 -cpd -310 -9jl 0"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block060
