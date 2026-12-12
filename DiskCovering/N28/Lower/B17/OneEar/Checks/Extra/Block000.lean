module

public import DiskCovering.N28.Lower.B17.OneEar.Evidence
public import DiskCovering.N28.Lower.B17.OneEar.Extra.Group00
meta import DiskCovering.N28.Lower.B17.OneEar.Evidence
meta import DiskCovering.N28.Lower.B17.OneEar.Extra.Group00

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Checks.Extra.Core.Block000
open DiskCovering.N28.Lower.B17.OneEar.Core.Evidence Exact.Certificate.CompactData

def payload : Payload:=⟨362, "w 1w 0 gndiymhfpj4gqg2i5971618y11bjxluse2 4 3 5 7 9 4 0 1 3mk95z 1w 1 gndiymhfpj4gqg2i5971618y11bjxlussa @c,5 6 0 1 3hhnzl 1w 2 gndiymhfpj4gqg2i5971618y11bjxlut6i @o,5 8 0 1 3mq3e5 16 3 gndiymhfpj4gqg2ptsazwn42fzlqwwt2ka 4 2 4 6 9 2 0 1 4qi1cl 21 4 2cac88sbrs02cq3j7boqoo0ics7h9wl6i 3 1 3 4 0 0 1 74zsnd 21 5 2cac88sbrs02cq3j7boqoo0ics7h9wldm @b,4 1 0 1 6v811w 21 6 2cac88sbrs02cq3j7boqoo0ics7h9wlyy @m,4 4 0 1 69c5f2 21 7 2cac88sbrs02cq3j7boqoo0ics7h9wm62 @x,4 5 0 1 69resb 21 8 2cac88sbrs02cq3j7boqoo0ics7h9wmka @18,4 7 0 1 6sif69 21 9 2cac88sbrs02cq3j7boqoo0icsdf77j96 3 1 6 7 0 0 1 5x8zg3 21 a 2cac88sbrs02cq3j7boqoo0icsdf77jga @b,4 1 0 1 6621nt 21 b 2cac88sbrs02cq3j7boqoo0icsdf77k1m @m,4 4 0 1 5v50y6 21 c 2cac88sbrs02cq3j7boqoo0icsdf77k8q @x,4 5 0 1 5i3hau 21 d 2cac88sbrs02cq3j7boqoo0icsdf77kmy @18,4 7 0 1 5gtymn 21 e gndiymhfpj4gqhl4k33xrermogj38ceuyi 4 3 4 @1k,5 ai9xry 21 f gndiymhfpj4gqhl4k33xrermogj38cev5m @c,5 1 0 1 ai8fbz 21 g gndiymhfpj4gqhl4k33xrermogj38cevqy @o,5 4 0 1 99jcr6 21 h gndiymhfpj4gqhl4k33xrermogj38cevy2 @10,5 5 0 1 95dogb 21 i gndiymhfpj4gqhl4k33xrermogj38cewca @1c,5 7 0 1 99jefz 21 j 2cac88sbrs02cq3j7boqoo0idkboonxa2 3 3 4 6 0 0 1 7u1ofu 21 k 2cac88sbrs02cq3j7boqoo0idkboonxh6 @b,4 1 0 1 7he2rm 21 l 2cac88sbrs02cq3j7boqoo0idkboony2i @m,4 4 0 1 6i61jx 21 m 2cac88sbrs02cq3j7boqoo0idkboony9m @x,4 5 0 1 6rgbo2 21 n 2cac88sbrs02cq3j7boqoo0idkboonynu @18,4 7 0 1 74hofa 21 o 2cac88sbrs02cq3j7boqoo0idkboyninu 3 @50,4 0 1 614chb 21 p 2cac88sbrs02cq3j7boqoo0idkboyniuy @b,4 1 0 1 5uavs5 21 q 2cac88sbrs02cq3j7boqoo0idkboynjga @m,4 4 0 1 5gnh35 21 r 2cac88sbrs02cq3j7boqoo0idkboynjne @x,4 5 0 1 5f1006 21 s 2cac88sbrs02cq3j7boqoo0idkboynk1m @18,4 7 0 1 5qu0j8 21 t 2cac88sbrs02cq3j7boqoo0idkbpimpfe 3 3 4 9 0 0 1 663jtv 21 u 2cac88sbrs02cq3j7boqoo0idkbpimpmi @b,4 1 0 1 5x8zoy 21 v 2cac88sbrs02cq3j7boqoo0idkbpimq7u @m,4 4 0 1 5gtoyh"⟩
def items:=readItems payload
private def bankBlock := DiskCovering.N28.Lower.B17.OneEar.Extra.Block000.certified
private theorem authentic : items.all (atBlock bankBlock)=true:=by native_decide
theorem valid : ∀s∈items,TrueRow s:=fun s h=>trueRow bankBlock s (List.all_eq_true.mp authentic s h)
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.OneEar.Checks.Extra.Core.Block000
