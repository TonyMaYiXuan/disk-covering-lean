module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank15
def payload : Exact.Certificate.CompactStream.Payload:=⟨145, r"1p!k,2j~Hj4h-qXA^VnFLk4GaQbhs/kVEi43hxTvK)968?.Wr8W]CYl[4TUJAP[iu1Q90wBnS_*fadR^?y^0^2%24Wf&=gEMx.Xef[BOVCRs.r5H_@QKhNNSofc^_4!a7siU2]MqDKV;NOJcn-Z8Lyzyc391Yj0DFam=?Qj~2P;XuJ,0SCWYAi)tPE=04v+-IVOglhPLh$^!orZK/!5AWwRv#jw^oPdn$3K0kgi]0vIO1SML9t0k7P:7%e4Nc!rKEs-QCBiqPRB]3[XedM/L-_.z)F]F$5PC+tfr27]LNopY@^89d2)j3rA@~j[j*_!9p%Lm7gTBfQ0O1#$AdUfGDL?np:$/N$GB@EefI%DT7%)UhW-lB.gc:CbK^QNDLIXhng,ip4CsNjkUeIC60%?"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank15
