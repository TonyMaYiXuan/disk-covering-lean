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

/-! Deterministic central-range partition subtree with 27 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block109
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (3 / 4), (642857142857 / 1000000000000)], ![(723 / 800), 1, (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨114, "b 2 3 4 0 xj 18g 1 7 8 2 27zewb7t 36ujjmkg 0 2f 3k 1 d g 0 367 4xs 0 3jh 4xs 2 4m4bk155 6dp3394w 0 21p 2gw 2 a95loijf cre66i9s 0 1 @z,3 5 6 \
-6n8fl 2b3 -a48z5 6w -a8goh 8l 5 7 -bu1yp -k -fb2i9 9x -ffa7l 8m 4 5 8 -a1m68 -ie 6 -6ggwe 8t -9xhfy al -a4fbi d 5 8 -f714w t -p72 -3ap -m8e 0 3 -fnpm9 \
3a3 -m8e -3a3 2 3 9 5 -m93ld 39f -fw1 -39f -fw1 0 @h,2 -fwu 0 1 2 a 4 5 6 -6f549 374 -rzd -374 -rzd 0 @2,2 -xce 0 -s0e @2,3"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block109
