module

public import DiskCovering.N28.Lower.B17.OneEar.Evidence
public import DiskCovering.N28.Lower.B17.OneEar.Extra.Group01
meta import DiskCovering.N28.Lower.B17.OneEar.Evidence
meta import DiskCovering.N28.Lower.B17.OneEar.Extra.Group01

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Checks.Extra.Core.Block001
open DiskCovering.N28.Lower.B17.OneEar.Core.Evidence Exact.Certificate.CompactData

def payload : Payload:=⟨368, "w 21 0 2cac88sbrs02cq3j7boqoo0idkbpimqey 3 3 4 9 5 0 1 5i4nr6 21 1 2cac88sbrs02cq3j7boqoo0idkbpimqt6 @b,4 7 0 1 5v4w06 21 2 2cac88sbrs02cq3j7boqoo0idkfn0vmm2 3 3 6 7 0 0 1 5uaveh 21 3 2cac88sbrs02cq3j7boqoo0idkfn0vmt6 @b,4 1 0 1 614jvl 21 4 2cac88sbrs02cq3j7boqoo0idkfn0vnei @m,4 4 0 1 5qw3xy 21 5 2cac88sbrs02cq3j7boqoo0idkfn0vnlm @x,4 5 0 1 5fc80t 21 6 2cac88sbrs02cq3j7boqoo0idkfn0vnzu @18,4 7 0 1 5gnfy3 21 7 2cac88sbrs02cq3j7boqoo0idygqxpoai 3 4 @1j,5 7he2p7 21 8 2cac88sbrs02cq3j7boqoo0idygqxpohm @b,4 1 0 1 7ty06g 21 9 2cac88sbrs02cq3j7boqoo0idygqxpp2y @m,4 4 0 1 74i7un 21 a 2cac88sbrs02cq3j7boqoo0idygqxppa2 @x,4 5 0 1 6rgzyl 21 b 2cac88sbrs02cq3j7boqoo0idygqxppoa @18,4 7 0 1 6i5xaq 21 c 2cac88sbrs02cq3j7boqoo0ieqkych0e2 3 6 7 9 0 0 1 6v74mm 21 d 2cac88sbrs02cq3j7boqoo0ieqkych0l6 @b,4 1 0 1 74zsmi 21 e 2cac88sbrs02cq3j7boqoo0ieqkych16i @m,4 4 0 1 6sifps 21 f 2cac88sbrs02cq3j7boqoo0ieqkych1dm @x,4 5 0 1 69k32c 21 g 2cac88sbrs02cq3j7boqoo0ieqkych1ru @18,4 7 0 1 69c85u 1e h gndiymhfpj4gqhl4k3ernkrtujsg2n20xm 4 1 4 6 @1k,4 5ubkjt 1e i gndiymhfpj4gqhl4k3ernkrtujsg2n21bu @c,5 2 0 1 5iee63 1e j gndiymhfpj4gqhl4k3ernkrtujsg2n21q2 @o,5 4 0 1 5ek2os 1e k gndiymhfpj4gqhl4k3ernkru03c7pmdwl6 4 3 @10,6 84azf8 1e l gndiymhfpj4gqhl4k3ernkru03c7pmdwze @c,5 2 0 1 6zbyme 1e m gndiymhfpj4gqhl4k3ernkru03c7pmdxdm @o,5 4 0 1 6n7vjl 1f n gndiymhfpj4gqhl4l657s2ihq2izhq8shm 4 1 4 @3k,5 5icgjw 1f o gndiymhfpj4gqhl4l657s2ihq2izhq8svu @c,5 2 0 1 59hkr4 1f p gndiymhfpj4gqhl4l657s2ihq2izhq8ta2 @o,5 4 0 1 59e2a2 1h q gndiymhfpj4gqhlc7jhgdb3sd28ulf4th6 4 1 3 6 @49,4 5nbsnj 1h r gndiymhfpj4gqhlc7jhgdb3sd28ulf4ugq @c,5 6 0 1 5ckfxr 1h s gndiymhfpj4gqhlc7jhgdb3sd28ulf4unu @o,5 7 0 1 5a06ts 1h t gndiymhfpj4gqhlc7jhgdb3simkog84shm 4 3 5 @10,5 74iyzg 1h u gndiymhfpj4gqhlc7jhgdb3simkog84th6 @c,5 6 0 1 5ybqid 1h v gndiymhfpj4gqhlc7jhgdb3simkog84toa @o,5 7 0 1 68okh4"⟩
def items:=readItems payload
private def bankBlock := DiskCovering.N28.Lower.B17.OneEar.Extra.Block001.certified
private theorem authentic : items.all (atBlock bankBlock)=true:=by native_decide
theorem valid : ∀s∈items,TrueRow s:=fun s h=>trueRow bankBlock s (List.all_eq_true.mp authentic s h)
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.OneEar.Checks.Extra.Core.Block001
