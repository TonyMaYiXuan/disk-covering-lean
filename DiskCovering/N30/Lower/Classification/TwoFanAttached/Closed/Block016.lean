module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block016
open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep

def code : Exact.Certificate.CompactStream.Payload := ⟨157, r"0RdA(2LJ([6A/&%BSIGx1pq_f7()O6BTg!U,^,@j3Z,UslU-hhddL&0wu:ZCGhQPH:90v/:2^yZJkb2Uw@mEs%WjIax[WL=]arg&n&*:Mg+7F0E/8LxJwP69?+ped6-0j.NFr*k-Q*h--;I=TizkG[jrmSaIhp2bQ:J1xd[rEM*p*zW&OH;GAJ(6HdGO&?o;1r&#cM4p(MTahLT9;V!5palbmf/IoAC0D*O^?BtW@s:*IPlVwIpg_LullVh$j9rY~ngI$KzE~aps5RY*PJ64qX.Nv)Z0&j@Qz@l,E3*4~g[rn=f?^=s4swycg3KHJ$pK0+MFeFI,cEQjL&=4oY%#]Mj7fsnanH6otgQ[x8@N,6/^)Kw_~SN$10aU?1gg3M]trVlzrXZgO99fy5Jk0HDW"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨3200,3300⟩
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
  otherPrice := 2298640731
  shellPrice := 3761361282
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

def band01 : Span := ⟨3300,3400⟩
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
  otherPrice := 2294174213
  shellPrice := 3767325701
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

end DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block016
