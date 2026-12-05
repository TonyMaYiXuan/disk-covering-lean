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

/-! Deterministic central-range partition subtree with 131 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block063
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (3 / 8), (642857142857 / 1000000000000)], ![(87 / 128), (1 / 2), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨456, "l 1 7 g 0 367 4xs 1 d w 2 49tc17q3 6dp3394w 2 1qr8d615 2jvmu3nk 0 65r 9vk 0 6j1 9vk 1 p 1s 2 8dh6b0qn cre66i9s 2 uge49t5 19xtf1ts 2 8mpey4sx \
@6,1 0 d8p jr4 2 13lv36xt 1lf9rta8 1 r 1s 1 1h 3k 1 1j 3k 1 f w 1 t 1s 1 1l 3k 1 1n 3k 1 v 1s 0 1 2 3 -5zcrl rj 4 -5wmsp 3f 5 -4429d 1o -5v9td 2t 3 \
-60rc1 -4a 4 -5zfxl 3k 5 -45gtt 1q -5wodt 2u 2 3 6 7 8 -7nr6h -6j -7me75 1w 8 -7p5qx -3 -7nsrl 1x 7 8 -9eyqh -11 9 -9dlr1 1z -9dmjl z 8 -9gdax -15 9 \
-9f0bh 20 @8,1 10 4 6 7 -7mfs9 -3r @2,1 1v 7 a -9c8rp 10 b -7l209 y -9c9k9 1h a -9dnc5 -k @8,2 z @8,1 1i 6 7 -7l2sx -5e c -7l2st 1x -7l3ld x 7 c b -7jo8d \
4 -9avsd 1i b -7jp0x -k -9awkx 1i c b @i,1 -j -9cact @b,3 -j @b,1 1j 3 6 d 8 -7qkbd -9a -7p7c1 1y @5,2 -4 @5,1 21 d @26,2 -16 9 -9gevx 22 -9f141 10 8 \
-9hrvd -17 @8,2 23 -9gfoh 11 4 6 d -7nucp -3s -7p8x5 1x d a -9f1wl y b -7mgkp 10 -9do4p 1i @8,2 -j b -7nv55 10 -9f2p5 1i 6 d c -7mhd9 -5g -7mi5t x c \
-7nvxp 12 @5,1 y d c b @c,1 2 @26,3 @2r,1 -j e @27,2 -9cb5d 11 @e,3 -1j -9dox9 1i b @o,1 -i f @c,1 @e,2 12 1 g 3 -63kgx -fu 4 -60ui1 3p 5 -489yp 1t \
-5zhip 2v 3 -64z1d -4i 4 -6292h 3v -62anl 1v g 3 6 h 8 -7ryvt -4d -7qlwh 22 -7tdgh -5 h 8 -9j6ft t 9 -9htgd 25 @2y,1 12 8 -9kl09 -1a 9 -9j80t 27 -9hu8x \
13 4 6 h @34,1 -3u -7qnhl 20 h a -9ggh1 w @2y,2 12 @2y,2 a -9hv1h -j b -7p9pl 13 -9gh9l 1i 6 h @31,2 -5j -7nwq9 z c -7pai5 13 -7pbap 10 h c b @c,1 -2 \
-9f3hp 1j @2s,3 i -9dppt 1k @2,1 12 c b @l,1 -1k @e,3 @t,1 -h j @e,2 -9f4a9 13 3 6 k -7us0x -ay @2,1 20 k @29,2 q @29,2 29 -9j8td 14 8 -9lzkp -1d -9kmld \
2b 4 6 -7tgmh -2s k @23,2 2y b -7qoa1 13 -9hvu1 1j a -9j9lx -i @5,1 14 6 k c -7qp2l -44 @23,1 11 -7qp2p 15 k @1r,3 w -9gi25 1l b @c,1 -i -9giup 1l c b \
@k,1 -h -9hwml 1k @b,2 -h @b,1 1m"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block063
