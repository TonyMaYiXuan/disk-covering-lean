module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block006
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨222, r"0RdA(0ssNt5)cjtMne_A1pq=LVIN/sJZZ&5b:J#2K]iRzFQ8EVByT+D9xCmGDb08pX]zw@LLym~nIfF(n)AmebUy~sQnU$5WI$)eIHyo:ZBwbe&jricMN&$2qP6EDsoGpUb~e]/9uSoQb(HS#(OvY62mu=R0~]icPNnW145yQz+T(4]FjE[tMB7u,*2E]Re!!~id(-Y#fC]kyWFLnEULbiHf)rg0;x+[]7WWJAy5rLD]A*j*qu9&/#(EhJz_:(ulX8!J2T8Xcauj?%md$lj:=YeE@B5r(-htG3bzw&DOiT9j%jHK-%y6N~aR&#JE5Hb%[mCRAUqG4kNfd$330KF6Q/0HHmR0@qgVZlCZ].1EQ1v!TIv.A~sAQ;,gml*gngu$8WXjb;:z*50q/~tde;_6#2~)JVQ,5sY-3:2z0=Nwpp]ok%o)7@AcaSdX1.CCldg?&P,iDstGX)z0(9:l,q=jaap8bMw/$a)G%%T:$a;itnE*YC(K;)*$hgJ)b:8!:3@(%b*Vo5uh0M[4o,bjh6l-~*FH2=87p?iXF0Bd?fKyv]rTi2;zM_Lq5g=!sW96@!98~oM]19-"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1200,1300⟩
def row00 : Proposal := block.rows[0]?.getD default

def inner00 := Classification.TwoFanAttached.forest band00 row00.inner
attribute [irreducible] inner00
def annulus00 := Classification.TwoFanAttached.forest band00 row00.annulus
attribute [irreducible] annulus00
def boundary00 := Classification.TwoFanAttached.forest band00 row00.boundary
attribute [irreducible] boundary00

def result00 : Priced 18 11 false where
  span := band00
  inner := inner00
  inner_sound := by unfold inner00; exact Classification.TwoFanAttached.sound _ _
  annulus := annulus00
  annulus_sound := by unfold annulus00; exact Classification.TwoFanAttached.sound _ _
  boundary := boundary00
  boundary_sound := by unfold boundary00; exact Classification.TwoFanAttached.sound _ _
  otherPrice := 2170902474
  shellPrice := 3894688415
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

theorem ordered00 : result00.otherPrice≤result00.shellPrice := by native_decide

def band01 : Span := ⟨1300,1400⟩
def row01 : Proposal := block.rows[1]?.getD default

def inner01 := Classification.TwoFanAttached.forest band01 row01.inner
attribute [irreducible] inner01
def annulus01 := Classification.TwoFanAttached.forest band01 row01.annulus
attribute [irreducible] annulus01
def boundary01 := Classification.TwoFanAttached.forest band01 row01.boundary
attribute [irreducible] boundary01

def result01 : Priced 18 11 false where
  span := band01
  inner := inner01
  inner_sound := by unfold inner01; exact Classification.TwoFanAttached.sound _ _
  annulus := annulus01
  annulus_sound := by unfold annulus01; exact Classification.TwoFanAttached.sound _ _
  boundary := boundary01
  boundary_sound := by unfold boundary01; exact Classification.TwoFanAttached.sound _ _
  otherPrice := 2173904517
  shellPrice := 3889817828
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

theorem ordered01 : result01.otherPrice≤result01.shellPrice := by native_decide

end DiskCovering.N30.Lower.B18.OneDeep.Block006
