module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block004
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨212, r"0RdA(0]]Wk6A/&%BtsVz1ps3t5yM~rkE2d13fLm5ZI)&0%jf@_Q@JD0GKGt^-Hk_cS?n:NbEyECdOweZ!Bc2)eA1l]N?RElj,cTKq!lQF-7RMHv8@(IteC00(&3l8zX7C.MCShNXzuU]@e0[n0U@sXuGo(V](Wl_=?lLg73P)HF@DxWB^S3+4r1G91^Vjz586HZ9#5Ig=Ze@S,KSJ=zRVJ#+Au.gfJMmYybNVw-[M0siKUs&V2=)kh*G0LzTgtcv+C.dMxXwz2Hy4PMvsI+pEh47c^7is6CV&_fM:8in%zH5Q.u-HAgB5K=NRAr-$%~r!i2ZRQ/Lc:TEq(-@)B60fD%)oYV~/B9YMki,79((g%RN,-,xz0s[PhC(%[LN(%RKduBz&PBfG#LTVXm#0E=PCQ&vZWBRV-&c]&CLJn*XuDgpQTX,[bS)Cjjg1SzXtlo~zzsy4vQ=ZcrLuRzFikd!!ix,deAe:_+I%/_!zBIK^Dr_hg?zHkO,]EBbi24^95a_,![Isp@]T8XV6/s2~f5u5;7ivD_RgIm_[/G7SZ09"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨800,900⟩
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
  otherPrice := 2189223868
  shellPrice := 3864506462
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

def band01 : Span := ⟨900,1000⟩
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
  otherPrice := 2181684956
  shellPrice := 3876895625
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

end DiskCovering.N30.Lower.B18.OneDeep.Block004
