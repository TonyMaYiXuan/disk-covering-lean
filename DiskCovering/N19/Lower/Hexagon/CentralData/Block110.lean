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

/-! Deterministic central-range partition subtree with 20 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block110
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (1 / 2), (642857142857 / 1000000000000)], ![(481 / 400), 1, (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨102, "e 1 3 4 2 3 4 0 9d 8w 1 5 8 2 27zewb7t 36ujjmkg 0 2ez 2gw 1 9 g 0 4nb 4xs 1 h w 2 49tc17q3 6dp3394w 0 93z 9vk 1 x 1s 2 8dh6b0qn cre66i9s 1 j w 0 \
1 2 3 4 5 6 7 8 9 a b c -uivyx 2sf -sqbfl 6w -ukajl -3d -uivz5 35 -sqd0x 6v 9 -wcwo1 -64 -uiz5d bm 8 9 -wbi3l -5o -j1t -35s -y448h 3b4 7 d 9 -web8h -42 \
-j1t -372 -fw1 0 @2,4 -m8e 0 -fwu @2,3 -s0e 0 -fym 0"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block110
