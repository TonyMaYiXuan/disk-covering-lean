module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block020
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0^8S*009Ak4h-+mXA%$(0C6Kl9]:OViaURx8_?UC;==/Fz8=ag[[~:P]Tcfjm1D!j!Vg7PyFKn+wEG//0r~y-Cl4Ee9H@23bX2***c$3/dyBV8T5l6)8oef,GWY&@+wF.,*X(EK*hLHlV#hG/k:JN8VxuYz@RQW?j5JZ%@^&Iq.6tGM4YrofH;rHP-wx_bmMzE#j.,7@65UwNsdp1QCF2b5m#0I@,w6+9ebhd2]tW#k37G)~Tx1?#Nf77gf.-ZDfgAFS.cg^4l9nkmOa,N-HqM#$@8N6jL#hh^yQu:dqNiq3TB[^BYT;CUtX,Axw9r];-HhkCxCP8wwilc$GGH99A%[Bq1~)4fnMZ7nX2,J)p~_yUp_R^o06"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block020
