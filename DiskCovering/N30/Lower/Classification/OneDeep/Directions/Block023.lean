module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block023
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(3kU&$4,O3sMP;EZ000yu-2![0=#.lv%[6[GleK&Lt,bzE,v66OfCi(#9;@I.D5Q75KU;4(J=6G&@zn6N2%QFI8i3V&FV8Lo@%[5PH;9VzzTkFm;g%FC-EnE^36^wTq-3dq@S;qbEpToM(njFA*lr9)#?BDZE)9yv-NomR4!*xa?(&^=-.diu:kqCEtTy2WcP.e6uHhHzt[YvC-V0;d684!UHt9v~-*Xl)/&ddjh7RFG6mAr]]ozt5yekdyg;YQ%vKKD*n%qwC+E;BdB)h[h&v-!6;+eFY-eBghFg-lP7pS;s?vbt_kG_B4#oid!Q?O(9JTiUq!!6vwGc~2NI9K&N%~/z_(.;kP3]%5E!u&KvZ?K7i]4^^?!%NdDG~LVpPSY:?]F#5l0a$"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block023
