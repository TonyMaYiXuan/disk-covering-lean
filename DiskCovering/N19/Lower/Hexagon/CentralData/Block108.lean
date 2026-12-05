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

/-! Deterministic central-range partition subtree with 109 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block108
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 2), (3 / 4)], ![(723 / 800), (3 / 4), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨414, "t 1 5 8 2 a95loijf cre66i9s 0 21p 2gw 1 9 g 0 3wr 4xs 1 h w 2 1zdbmqmh 2jvmu3nk 0 1iz 1z4 1 x 1s 2 4vck757f 6dp3394w 0 f33 jr4 1 1t 3k 2 \
9nmdil23 @x,1 2 9trv9zrl @3,1 1 1v 3k 0 fgd jr4 2 2ir0z9yh 36ujjmkg 2 18zo4ob5 1lf9rta8 2 a62ust6n @f,2 z 1s 1 1x 3k 0 805 9vk 1 j w 1 11 1s 1 13 1s 0 ut \
zk 2 algl7byh @16,2 57njpymh @1i,1 2 r w 0 1 2 3 4 5 6 7 8 9 a b c -g7pn5 2jh -g6bo4 1p @5,2 2 -g7q8k 1r @b,3 -n @b,1 1t -g7pn8 1 d a -g6c9j -1c @2,1 34 \
a -g6cuz -1f @2,1 3a 9 a e c -g947l -4r @r,1 1t @5,2 @w,2 1x e @r,1 -r -g947o 21 d a -g7qtz -1f @t,1 3d @q,1 -1i 8 9 f b -hyx78 -36 @2,1 1y @2,1 1c d \
@f,1 n @f,1 21 9 f @9,1 -1y @2,1 3l -hyye3 s g 7 8 h -g6dni -7i -eds4i 1r @5,2 2h -g6e8y 1y 8 -g6dnm 10 @2,1 4p 7 8 i -edsx1 -8d -edtih 1s -edsx5 2v \
-g6f1l 35 6 7 j 9 a k @24,2 -an -g94t0 20 @21,1 3 @2,1 19 d -g95ef p -g7rff 24 9 a -gais4 -1w @2,1 3p -g95ej u j 9 -i0bro -1u @1r,1 4m @5,2 2 @5,1 48 g 7 \
j @1j,1 -7j -g7s82 4u -hyzs2 2h 7 j @1g,1 -39 @2,1 4b @2,1 22 5 6 l 8 9 @2m,1 -de -g6c9n 4p @5,2 -4 @v,1 4l 8 -hyx7f -1f @2,1 3v g @u,1 -2m @o,1 3c 6 l j \
-jrjbv -39 @2,1 3o @2,1 20 -hyzs9 r 4 m 6 7 n 9 -gbxck -bu -gajyz 4k @5,2 7 @5,1 3q n -i1qcb -1l -i34wr 3h g 7 -g96si -27 -ujm -382 -hz161 3aw 6 7 o \
-gdbx7 -2e @2,1 32 -ryz -3bk -ujt 0 m 6 -lk5gb 3br -ujt -3br -rzd 0 3 p 5 6 @1j,1 3a1 -ujt -3a1 @a,2 @2,4 2 3 q 4 5 r 7 8 -edub4 2xd @2,1 4t @2,1 36 7 \
-edvp3 -4e @2,1 79 r 7 -g6gfk -1l @2,1 5a -g6htj -2i 5 -g6gfr 1q -xbr -3b4 4 5 s 7 -clayn 34b @2,1 6a 7 -clcjy -3q -11ou -36v -edx3i 3bf -103y -3bf -xce \
0 @2,2 -s0e 0"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block108
