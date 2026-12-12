module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block026
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨124, r"0RdA(2Lb;m6cP])B1J.N0000(pd-f=wVpKMwU+W?mz0N:Cpk62[Kcz9;G77#oW6lmwCll:2YbOuM:XI.r3F)cAtjttq%BT$)RL6d/zbf%DOmOtI)8Q0lT)ZTVdd0w/Z6XBsPzRpkHC9%6+26Z2c5Y?yaF?is,[77a11cz6!3ruC=7T2bPVy@H~:iUFgn#xWO[,=qV5-W9]qqHWTi4;-lKy#,81n/rJh;WQYaxrg-#5jRf]:;t=9pHi*!gIg%YEJ0!vG2c7i/GkU+aDJ&eJMUxa/@z;!Pr&@$1Z;i7hlbOEdI^L+z)?0gmYL^iYw+a?,uF%&G.4pv@(w!7S1ALpF"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨4100,4200⟩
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
  otherPrice := 1819289552
  shellPrice := 4469289825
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

end DiskCovering.N30.Lower.B18.OneDeep.Block026
