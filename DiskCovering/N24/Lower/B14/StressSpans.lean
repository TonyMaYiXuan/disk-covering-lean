module

public import DiskCovering.N24.Lower.B14.StressPacket
public import DiskCovering.N24.Lower.B16.StressPacket
meta import DiskCovering.N24.Lower.B14.StressPacket
meta import DiskCovering.N24.Lower.B16.StressPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.StressSpans
open DiskCovering.N24.Lower.B14.StressPacket DiskCovering.Exact.Certificate.CompactStream

def data : Payload := ⟨631, "1OZb+2j~R%1OoyA7!(f&26r./WB:sM;?xqMOzhx5:CXSbS2@d?XJkM7mLZ[I%HY#xeQDyboI$t1e*$68wg7~^A/:~#zz~IiF./N%0vxaeSOO7P0Rz2r)PGcF5IeLV0bkj8ggQwHMWK-~x-O;oUO?#e03kSrb$_sMA(en3fFZSj0^$AHLd4ix5O,;B[NkrE)%_x6y#-j7A?F4(fFUqncEAv/1R,DuSOOHVhb#dM0EAWmRse+75HNS0o*sKg,v)YD;b?-6K+uQ3Jc?R1COM)!1TKICumm!&v9JU,8vsGy:uK-t1PmR_+(Dte!$KT?b$m@8Kg,7N]T_!d3-g5%6^e**0S;##mH:n,A&US)z!2qtn!pf:5URisz!18;+Q1OX1VX;NummY#4p-&h0SK%CtSiZ?3#.VO0Sv4GECCIyLlzDNfFa8ORe&KCA$5eIfFYHD4S*rF0ux^-Yyk;[KsEq_U.gft9k2u^0SH(E3-@wO"⟩
def table : Array B16.StressPacket.Axis := (parse data (readArray readAxisSpec)).getD #[]
theorem valid : (parse data (readArray readAxisSpec)).isSome = true := by native_decide
attribute [irreducible] data table

end DiskCovering.N24.Lower.B14.StressSpans
