module

public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B16.K11.JointRoute
meta import DiskCovering.N29.Lower.B16.K11.JointRoute
public import DiskCovering.N29.Lower.B16.K11.AreaController
meta import DiskCovering.N29.Lower.B16.K11.AreaController

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block005
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint (rangeCheck rangeCheck_of_fast)

def input : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨59, "0^8S*1ONd$3knGcLsJb51OOvbTlfG#*NiRxNMKxyVGkLxOX/%.9IlqhTyhhU#yK&YY9/#S&F:JMKV+f?!G3!F3D5@w:AKGiwzU8rat,7w2+i5m"⟩
def slots := input.decode.getD #[]
attribute [irreducible] slots

theorem ok : rangeCheck slots 8917 59 = true := rangeCheck_of_fast (by native_decide)

end DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block005

namespace DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block006
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint (rangeCheck)

def input : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨139, "0RdA(1OWky3knGcR$:hd0]^pM]zCvn=]$e^6r&MC%1KaCxPo~yM,T%uG$_+#UW%)gTmrMDSQxJvvSCb8O(a:o,(=zz/mQ3y19IPlB6$wLT/4)i8Dx%?B^r(g%76=Y+ap%]cGxYR3@5FY$+ibTWv&1:0vJ9&B+9XfW@XN%062"⟩
def slots := input.decode.getD #[]
attribute [irreducible] slots

set_option maxRecDepth 1000000 in
theorem ok : rangeCheck slots 8976 139 = true := by native_decide

end DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block006

namespace DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block007
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint (rangeCheck)

def input : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨174, "0RdA(0RRE63knGYW,tv50]^jaDYyVcE*P5nqbH0Kc;g,(qqBh;EBT4@O?5Xd#X:m%T&Ss,152m?cylg*x~K]58bAiK4]4/QtI:]t09RhB.Ew#8ifaQ?/K9H%0ar-:*sW@qynlVx$v.EZu:61$c0tF7AMhTiJ^8n101"⟩
def slots := input.decode.getD #[]
attribute [irreducible] slots

set_option maxRecDepth 1000000 in
theorem ok : rangeCheck slots 9115 174 = true := by native_decide

end DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block007

namespace DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block008
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint (rangeCheck rangeCheck_of_fast)

def input : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨23, "0^8S*2mk:W3/9klF+dCq1ONa4s^WxfjD0+;[O_LjML-9#1,K"⟩
def slots := input.decode.getD #[]
attribute [irreducible] slots

theorem ok : rangeCheck slots 9289 23 = true := rangeCheck_of_fast (by native_decide)

end DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block008
