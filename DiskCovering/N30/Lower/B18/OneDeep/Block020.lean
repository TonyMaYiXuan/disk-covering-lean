module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block020
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨232, r"0RdA(0]]W&5)cjwHB%Q91ps3rhlgMQeH_QcFT:)N=HSCqIW=&YomyP-69!vqUqBOGCtWAbNk*nJIn-,Yc^s;]R&-gl/[*4Df5ueepx~]r)Wl5ASm7NRGdkylA7C.WONWbDxf7E+7$[=c-ho+AZbMKp2mwjls$=9NM.-hib~DM)C]Z%COu)QiOJ4NPV=k_zai0BwiARwJ90oG+TZ0CE!#(B,poJ2,54dlL4;dEUVNvkZ1)rL=K1M)qJqvj%C=nEir0S2FJuIh](f8Z~%W~:m!kA[iDIc8x2MM7p,@ph?Yr6p*QeZ+BR$nO]?OXob?-Y/3tv(:&)HmW%*4G.1ah#gsWhAMEE_+Wo/P#fNIT?4c?2F,q%-!/Ftpw;)-k(n[kNnPuaovklI)jH+$5fG%7z:5gcns?F@2fXtw74mBE0WAJ6N7:a@!,?cNAfiV=PHI#%A&,K1zUH3kMlg8-=ZnB?vn)y.hG[a4r1:B]f2w;SBMTl]5S%]?s-fxRnU4GkwFS2ApdYk!Tva.tD/+v/P6oB!BhdkU0rr8)B(ZiTA3=r0m0_KH!m[bBX(a4L-&FaMLW^e!R/7B$jN]Ke!X#kx-i4?xUzTlh&sK:eBOl*0O7nB"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2900,3000⟩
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
  otherPrice := 1949454168
  shellPrice := 4256964751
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

def band01 : Span := ⟨3000,3100⟩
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
  otherPrice := 1946964440
  shellPrice := 4260993854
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

end DiskCovering.N30.Lower.B18.OneDeep.Block020
