module

public import DiskCovering.N28.Lower.B17.OneEar.Evidence
public import DiskCovering.N28.Lower.B17.OneEar.Extra.Group01
meta import DiskCovering.N28.Lower.B17.OneEar.Evidence
meta import DiskCovering.N28.Lower.B17.OneEar.Extra.Group01

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Checks.Extra.Core.Block002
open DiskCovering.N28.Lower.B17.OneEar.Core.Evidence Exact.Certificate.CompactData

def payload : Payload:=⟨253, "l 1i 0 gndiymhfpj4gqhlc7jhgdezxr41yzdldmi 4 1 5 6 9 1 0 1 8ryzqa 1i 1 gndiymhfpj4gqhlc7jhgdezxr41yzdlem2 @c,5 6 0 1 7hj2gc 1i 2 gndiymhfpj4gqhlc7jhgdezxr41yzdlet6 @o,5 7 0 1 7lra0t 1i 3 gndiymhfpj4gqhlc7jhgdezxwnlqmcx9a2 4 3 @10,6 88deig 1i 4 gndiymhfpj4gqhlc7jhgdezxwnlqmcxa9m @c,5 6 0 1 6m5vzq 1i 5 gndiymhfpj4gqhlc7jhgdezxwnlqmcxagq @o,5 7 0 1 6wnfp9 h 6 gndiymhfpj4gqhljy7b56volw2h9hd1vlm 4 1 3 @1c,5 4qqelh l 7 gndiymhfpj4gqj3yoiewxtcddetvkhssvu 4 1 4 6 9 2 0 1 3wbax5 l 8 gndiymhfpj4gqj3yoiewxtcddetvkhsth6 @c,5 5 0 1 3ja2a4 l 9 gndiymhfpj4gqj3yoiewxtcddetvkhstve @o,5 7 0 1 3wbaui 1q a 2cac88sbrs02e8ialbe8gn25mcgzh1ika 4 0 2 3 @3c,4 bwihc0 1q b 2cac88sbrs02e8ialbe8gn25mcgzh1jju @c,5 6 0 0 b01omb 1q c 2cac88sbrs02e8ialbe8gn25mqm0w4hfe 4 0 3 5 7 1 0 1 5f23qx 1q d 2cac88sbrs02e8ialbe8gn25nis7bzvi2 4 0 5 7 @4c,4 6mrj2b 1q e 2cac88sbrs02e8ialbe8gn2b6adnvgd2y 4 2 @o,6 6mrdjr 1q f 2cac88sbrs02e8ialbe8gn2b72jubbr5m 4 2 @o,6 5f246g t g 2cac88sbrs02e8pz4fcz2i6ndkv04m52y 4 0 @2c,6 5w5tlq t h 2cac88sbrs02e8pz4fcz2i6sx4mn3xzy2 4 2 4 6 9 3 0 1 3kom0p t i 2cac88sbrs02e8pz4fcz2i6sx4mn3y0qi @c,5 7 0 1 3vhpx0 v j 2cac88sbrs02e8q075t3o4zwxcglclc8q 4 0 4 @20,5 7mkthr v k 2cac88sbrs02e8q075t3o502gw88bx7wa 4 2 @c,6 51jsq7"⟩
def items:=readItems payload
private def bankBlock := DiskCovering.N28.Lower.B17.OneEar.Extra.Block002.certified
private theorem authentic : items.all (atBlock bankBlock)=true:=by native_decide
theorem valid : ∀s∈items,TrueRow s:=fun s h=>trueRow bankBlock s (List.all_eq_true.mp authentic s h)
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.OneEar.Checks.Extra.Core.Block002
