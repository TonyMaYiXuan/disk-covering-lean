module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block021
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0^8S*009Ak5fKmwAQ2G_0000I0RR91-]B9LciD:d]mt)d-4/4%IB$jz*7,F4kD!m][rQ7ayASPngntaLhx8i!^8_p][ndip-BW8msz1@y0tF@3AiL,#5:^uvj-LAEdWS+G/#Fw9ii]#)!vZXt)FU#ef-qO0Bm[*pM$VBO)u_7--*;;_X.$,Qm!:7Al#*cX:Lzz7vTgR7Cr2sBdh(tt7U_%5:Y,~WYA~XQq?c.9WP+65/P9*nQlZYLDugPSuCl8lQYy:xlCE1TD*uAJv6L(zGUCW-$t:+FQq;_RExK!F-s&;/hO3!!&bu)#:&&9/zG5#=^DyYfkuV,:g9tvsFzKu?6z-?ov=B&qmdENbY;t#P%M&tw%5yF.Ix^P;(:lt^G!X3kM?=2a03"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block021
