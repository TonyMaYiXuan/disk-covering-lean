module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block021
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨232, r"0RdA(0]]W&5)cjxL@,%81ps0)A-Vw*kE2d1UHGcVz=*d8qmx[:X4aAVYp!Q5a]2&KQI~%]71c%ij&&fKaHnI8W-rzs7bBtg#Wa;^2L~yd&n@f&NysNI(bqf=DX!2Ca6n3Gd2~l.N(ga7qr1RGg:e:105pPno7GX@.,9gPi1Kt0gbiT7Fhrb/R5K&f,cQ#RPkz9V$8QDk1G0E,Oj#d;:XF]6Aw?HTyXUni%=U9$/.w7IofF9P83I1fIe2t/#K%!sIy_)qqtND8,*7gS(/Np$m+I1hkDUPgziVddZZ=nrRf0EvfgN+Xh[3d;O_Pt3RA&O]x$;64kawAN2Unjv7;e5jn_689YmKXH(g5?wPVHNYKnbn7mPgKCn*]PeNGa3g.&mSEjap+#/zb4;[:qv--p#wmiU?LNmo%;QM@lmR#p7%exM).3jj^)O7*t;kj@&_ubHyvF0R0&uV0%Y^?%,0[qsh/Y)e(j)z=nwy*A9.NPOeu~J?KNy547/hMK+Z.C8O_*GM.$+D5$pic9Nw8[cM*gz#U)fXos2?:h!)JI~+~[9:;*Jo;L(&HNu8!2M6+q88IDDU$iY8!T/5r&nY=I0C0Wr:fOBSLBZzY.vP=S1n$.^"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨3100,3200⟩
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
  otherPrice := 1937416847
  shellPrice := 4276571937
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

def band01 : Span := ⟨3200,3300⟩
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
  otherPrice := 1917319702
  shellPrice := 4309416664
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

end DiskCovering.N30.Lower.B18.OneDeep.Block021
