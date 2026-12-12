module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block008
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r4,O3rMRyVq000yuz.*!:UxuI[E#SVH=54@Mo*HoF-id%28c.)?qsK6wB!(&BiItujtcl?E[koo++2Nc?o*A6d-g/3z89=0dA[r#iVm^xBOsjZfE?iD@]o#fRyf8snh4w9jyoLPtM9D7j8du&IaXZ4?;^52s;+YSw-a,mRD,rSiq:w1wc;/!G5n5a+A2q?;i[*y4O~P&xTqW=[!cY?vBmqTTFcj[w[B,hj79U(8Ykk5FP+T9$g~95VTpfXa!NnMW8yS&_otd!Qk)(~mn&8^Rw~fJc5Zo2.g~3T2+!Ha%!5kew5K,NI;H+GjQSfcRpPpO^4OhUto8VE%=FIj64gwZESr69uibs3_QN97x,vE3=fCnSL/MpP#2^HK6uzTO,59uA"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block008
