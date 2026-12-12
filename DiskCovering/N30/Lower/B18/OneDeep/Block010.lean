module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block010
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨242, r"0RdA(0ssN:5)cjwL@,%81ps3rz)N5N@^uArzX0*!PK@YPpbD*+dc)?0d&At(&3Gmv$$sP!4C7)GgB0gd42+$hq4,plEkLnTML8SBsni=9buxEGJS7Booo%Vtnjx#nM[:@@bVZ^Tz%$w%Q6?Kn;UcD9Q?Ei[VzMgp1K0f[7L[1mT@E,+?voBo3W96YL;/XgLZ1DD/P@q]M2Lk/u^g-z0K0SOJkdi2cy]KVz%7~Pc1Mp(@H?Jwqu9(ClDR~fz:,WHO-wM5ZF19GbOF3Hyr;QZbt;#GqxKj#[FDie;.4e]hKWZP$xoK/5pbB:)%NR+sMO06MEO~K;Azl6AnNqi-2nNG(X#Wm0cE*$hJ5Ap6v7*guL4vtEm4]^hYUrYI,Kf3U*WRpKL]Sdva?bGvu=9dr%,T2[AN+f=MDSPvK*&ex2pf89i@q7j29+l0FqdHbp/lE5=.JxPY3^qW]BsV1Xdwm*D?ev!:QnVo^%DBaFG6L5^VosGAZxa%O4g=g%c3qqJ=Z]0pjR&xbV~rONFg[I0Mtlti~V89,iexhlRnw?TeL.O5gzW&/?f*PzR=:xHeqg,9awMl&AyKYZ6%;:FAwFf0pP0a!WuPfF7Rua(DFb;Gf~@j2r:!V#s_QJ^Oh=PWYc~09%d"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1700,1750⟩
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
  otherPrice := 2140909016
  shellPrice := 3943772897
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

def band01 : Span := ⟨1750,1800⟩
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
  otherPrice := 2135921667
  shellPrice := 3951934283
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

end DiskCovering.N30.Lower.B18.OneDeep.Block010
