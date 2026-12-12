module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block006
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"00C1&2LJ(q5fKm%GB6Pl00001o&x];+Bp)hO3G1(%_JvB2@lbaA]p&S[~9lTkF_B[@PJDc*a(fZ9MO]A3N7E-MJ#(~lb:x)HSM/(y^^eWw=4wr=1!o*#)P[^kaIrX3FF)HtNVe9UvQT^ZXbvPabbTGjwA1jiQhAu5cgKxm#Bv2yt210-RU&*.E@r2[EG#DqjY0++ok)a,A0[2:gwebT-~/:6SyC=[MhPjt,ej!Y^L)jT[PAhpPRe[uHE$,@V7-9w_+-Jyk)b4.ZYLIEo@$Ux;@)TI_.Z[7*AW!z$o68;xyuX-5V+dS,qOBjqUkzZ+Po%d/6Sd-,bjACYAdezO91aC0S.qsx[OLO#QyHLT&b)/Wo3V+kPleoAWw,,:Flh]luEY02"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block006
