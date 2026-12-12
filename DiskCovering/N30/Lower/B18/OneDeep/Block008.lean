module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block008
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨237, r"0RdA(0ssN+5)cguMMD/91prebz/u!(c+,lAH,Oghd4k-5[T/3+zfZ1mKpMvdPHVvOVhfMeAi_yVi7[%fR@ud#Q/#_3n,z/8f+43_4s^+%@Jbupu6QVQ([[mmTD2kYl],s:hBhey=C+_6vjkM[[jJY!Bf.bK(ooe3odY:8SD7@D&hN+9o^%Eep-)Z)0m=Ka(NBKCoIbID5;tX]]HUOXV)A]W=YD.^O:8W.-1%,Xw+u(6C.F&UQS4:~SbKqU1W:X-5;J=#CiU!X0EfwSJeMCj&snD~i2ITVi~ShNVSv;8pqi:b4JzVWoku?/3=~m3aFgAsBukAEa~x#0.z=1tPsoK5:FHDAKC4@oz%_jQP/0,2OPs!dXTg_a=G4RcER^E5+l*EMQ/LdMbEYMP]1*vnqSPtSO_YO]ok787#Ggib6Xja)^0&lzmd]DPrNT=[6sY2zq1tArDtCAVJ62Y[02@bE0-wtC#D=:.6!LTn.]d6V1]F)XnyPwcJT;Vk[vTfA$GUYron3b@f)q((CW?o!=Is5QxmW^!xp.Pe00Yy]Iim@!9,c%]kQ/YS?xH~7z6t:JspbuugVDTxNEQ$SeHLJQpa%z^Y0b+@dY@FWHERHHq8yU8dg2Zb[%lH00To"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1500,1550⟩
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
  otherPrice := 2153387791
  shellPrice := 3923323669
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

def band01 : Span := ⟨1550,1600⟩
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
  otherPrice := 2139349759
  shellPrice := 3946307140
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

end DiskCovering.N30.Lower.B18.OneDeep.Block008
