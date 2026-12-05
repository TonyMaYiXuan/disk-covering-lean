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
namespace DiskCovering.N19.Hexagon.CentralData.Block058
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(3131 / 3200), (1 / 4), (117857142857 / 200000000000)], ![(337 / 320), (3 / 8), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨738, "t 1 5 g 2 7v0p0sm3 cre66i9s 0 50l 4xs 1 9 w 2 1x7stch5 36ujjmkg 0 9uj 9vk 1 h 1s 2 y821pkh 1lf9rta8 0 jif jr4 1 x 3k 0 7rn 7wg 1 1t 74 1 1v 74 0 \
137h 13i8 2 3tnwwrm3 6dp3394w 1 z 3k 0 3z5 3y8 2 7rxy539b @1c,1 1 j 1s 1 11 3k 1 13 3k 0 a7t 9vk 0 k8z jr4 2 40l3e3nt @r,1 2 3z1py8zf @3,2 1mg6qdqh \
2jvmu3nk 1 b w 1 l 1s 1 n 1s 0 1 2 3 4 5 6 7 8 9 a b -uipmd 1sg @2,1 e @2,1 k a c @4,1 -6 @2,1 f @2,1 j 9 d @4,1 6 -wbbqt z @5,2 -6 @5,2 8 9 e -uiqev -1p \
-uiqt5 10 @5,2 -7 @5,2 9 -uiqex 5 @2,1 u 7 8 f a @p,1 -36 @2,1 y @5,2 -5 @u,1 y f @3,1 @14,2 t 8 f @u,2 -q @u,1 11 @r,1 -7 f @3,1 16 -wbcjd u 6 7 g 9 \
@k,1 -2l @m,2 @2,1 17 g @d,1 4 @2,1 22 7 g @9,1 -2k @2,1 21 @b,2 5 @2,1 23 5 6 h 8 9 a -sq531 -5r -uir7h 11 @2,1 -7 9 @3,1 17 @2,1 v 8 9 -sq5vl -v @2,1 v \
-uis01 18 h 8 f @d,1 -2f @f,2 @j,2 8 @c,1 0 @2,1 25 6 h g @a,1 -1s @2,1 25 g @a,1 1 @2,1 28 @b,3 -2n -wbdbx 26 @8,1 2 4 5 i 7 8 j a @21,1 -8u @37,2 @2,1 \
-4 j @3,1 13 @2,1 u 8 j @31,1 -p @2,1 v @2d,1 15 7 8 k @d,1 -2f @2,1 v @2,1 14 8 @c,1 6 @2,1 21 i @33,3 -1w -y3xv9 @33,3 @c,2 25 7 @8,1 -2n @5,1 2a 5 i h \
8 @1v,1 -3q @2,1 23 @2i,2 @26,2 26 @b,3 -2j @26,1 24 @b,2 3 @2,1 27 i h @9,1 -1x -wbe4h 2a @5,2 -h @5,1 2e 3 4 l 6 7 m @1j,1 -7x @1b,1 24 @4l,2 @1g,2 -l \
@5,1 2b 6 @6,2 b -y3ynt 2g @5,2 -q @5,1 2i l 6 @z,2 -3y @z,1 2c @5,2 -j @5,1 2f 6 -wbdc1 f -y3zgh 1w 4 l i @p,2 -7q @p,1 2e @5,2 -m @z,2 i -zwjzt 7 @2,1 \
1u l @23,3 -1f @u,1 2i @r,1 -l @2,1 2y 2 3 n 5 6 o 8 -sq6o5 -cx @2,1 26 8 -sq7gp -4 @2,1 29 @b,3 -2i @2,1 27 @b,2 -3 @2,1 2b 6 o -uissl -1t @6,1 28 @5,2 \
-d -uitl5 2b 5 6 p 8 -qxm4t -4g -sq899 2d -qxmxd -8 p @5,1 -7 @5,1 27 6 @6,2 n -sq91t 2c @5,2 -b @5,1 2f n 5 i @1f,3 -9q @11,1 29 @16,1 -2 @16,2 -b @16,1 \
2a i @6,2 e @6,1 2f @5,2 -f @5,1 2i 5 i @y,2 -4n @y,1 2a @5,2 -8 @5,1 2d i -sq89d l -uiudt 27 3 n l @2c,3 -64 @q,1 2g -uissp -h -wbex5 35 @g,2 -5 @2,1 5p \
n l @9,1 -6o @2,1 5e @b,2 0 @2,1 65 1 2 q 4 5 r 7 8 @5x,1 -q5 @4n,1 1z @7s,2 @2,2 22 7 8 @9,1 -2i @2,1 20 @8,1 9 r @54,2 1 @54,1 2c @5,2 -k @5,1 2f 5 r \
@54,2 -3t @54,1 29 @5,2 -e @68,2 @b,3 5 @6,1 2h @6e,4 2k 4 5 s @v,2 -9q @v,1 2b @5,2 -h @6e,2 @b,3 -4 @79,2 @6c,1 -l 5 s @s,2 -1d @76,2 h -y3zgd -f @6h,2 \
s @6g,1 1 @2,1 23 q 4 l @23,3 -6j @s,1 2j @s,1 -o @2,1 2p l @g,1 @2,2 53 4 l @9,1 -6g @2,1 4r -zwlkx t 2 q n 5 r @49,2 -8n @49,1 2c @5f,4 2g r @42,1 a \
@2,1 25 5 r @4y,1 -25 @45,1 28 @2,1 32 n 5 s @d,1 -5x @2,1 27 @2,1 2u 5 @c,1 @2,2 5n q n -y411l -4z -wbgi9 5y @5,2 -18 @5,1 6o"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block058
