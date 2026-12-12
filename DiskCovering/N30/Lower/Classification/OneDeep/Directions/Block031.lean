module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block031
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(3kU&$4,O3sMP;EZ000yuARhn#4KIHm@rI+Z,]lEl[NW-8az$.L9sc+LqkIAJz5&#X0aisL-34^o5V7xoGdIABtKd.]a4#eV15^!@J4eB]6nVXH2X*%ZbpLQiDi-LILvT@=HwAofa9t+e1^(~PXJ(Q&#%9BCMn*RVVgYb*[WFXaL2!Dd@XqM@aD#/d2!2;7j0Iu008@be1r:J*PW5n.$u^jnFL0ZL*9r1UaH52K3SLENsU$FW#6Y8PkB]#P,reC^cf2f#cZH[p=VAEI7evy&=)-%GV*Y!/TL*Yw$L^af&EbX$yfHyVhBhWu$b?0OK!z?x50ai4.@Y1KEuI-iso^VWo*C%B-h:7h8YG!nqsU?OQ05om3-TW/nOEVaU-Y^!f8nQ&]u+Rp0Eb"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block031
