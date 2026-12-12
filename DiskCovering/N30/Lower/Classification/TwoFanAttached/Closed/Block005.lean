module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block005
open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep

def code : Exact.Certificate.CompactStream.Payload := ⟨147, r"0RdA(1pon)6A/&&B~lm?1pres9ESh?5z~sHXK[o[%&3R0HR8eeZUw^M42*_I2bv#_JP]x4%3D6)kC=FtZ;a!CHP0qMEl0*9lEyV??Lm;0%FOA$yTMfxFNWu,OObbK&MCqHx;APP.miE6D-D0&*l;+ynVmBgE3t3Bi7HfFMnum2Lw-g2d?l6k#?nX,9ILR,YC#GLTxQAgkBAE@9$9:dd;9IlduNCwh5)mwkIW@vIzcf6Zi0a9G(Rl^B1(r(-4R67ahija+bV45o._!cjM^24]#@W7rfn[wJPC@q-IU5bt7X*Pcjyusl-HrMEsE~7bX5Ufg[4JbP9I,?Gp1sbp]:GTU!!AG&_Mh+SUeT3hYRZ1+_~YK.aQ)ONFhN)HrZ;-=$@YrxOjp[04+Q"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1000,1100⟩
def row00 : Proposal := block.rows[0]?.getD default

def inner00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.inner
attribute [irreducible] inner00
def annulus00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.annulus
attribute [irreducible] annulus00
def boundary00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.boundary
attribute [irreducible] boundary00

def result00 : Priced 16 12 false where
  span := band00
  inner := inner00
  inner_sound := by unfold inner00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  annulus := annulus00
  annulus_sound := by unfold annulus00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  boundary := boundary00
  boundary_sound := by unfold boundary00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  otherPrice := 2556465010
  shellPrice := 3416973154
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

def band01 : Span := ⟨1100,1200⟩
def row01 : Proposal := block.rows[1]?.getD default

def inner01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.inner
attribute [irreducible] inner01
def annulus01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.annulus
attribute [irreducible] annulus01
def boundary01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.boundary
attribute [irreducible] boundary01

def result01 : Priced 16 12 false where
  span := band01
  inner := inner01
  inner_sound := by unfold inner01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  annulus := annulus01
  annulus_sound := by unfold annulus01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  boundary := boundary01
  boundary_sound := by unfold boundary01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  otherPrice := 2603579255
  shellPrice := 3354192858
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

end DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block005
