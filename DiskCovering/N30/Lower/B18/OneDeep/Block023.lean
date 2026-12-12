module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block023
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨222, r"0RdA(0]]Wu5)cguMMD/91?[1MA-Vw*qoYnL)!sanW=PUcrzW=^8e3?zkV)#4FQ5=UM6eX+.t-MpIn-#BV!@mvjd2oRAg4p]3bVTWs5nzk.l4;td.&G(6jQEvg-3*Xw761qg5Nb$1)=!/aZc^6IEagUAOmr4B~Dd5KVU;V1w5Swt!gco%m~-#geTPWB$I~lBj2z_=3g89a4KAhQLqvCUDog-iU;6OvAb*3i2%2zUDi/.a(M_CAs)tI(S;H~zTkEWau3BvySILWN6vsV*X:!FjEh[%M/LLs3SK)*W@=.;fv;99,/tr:a7rsNx-0Ks)[HBrD0-aAY0h6j:zauO1Vch%H0pDyPO(CQ(EJw/-.K=,4!?l&*%ayyv;nPzu6Q7y0?8eDd@=j~3RASWgv(nm,QYX~(O@38T2y4,FsFn77cI1r$.R!bTGQ[SE(l8Tk.saxn#nEfd,e&mMwOm44gf!?Y7^-OY8uHzQ9%kPtG8+UbYDNDa,gz]B(n6k2uG#hg^Q(52Diwp9Ue%q,-PC.0+m1,ZA7Zw16%*[?$D6N*+iT[4=U3r//~e!/+PGlh6]KhnZzAmrdNrG0Ap)"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨3500,3600⟩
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
  otherPrice := 1893630904
  shellPrice := 4348032646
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

def band01 : Span := ⟨3600,3700⟩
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
  otherPrice := 1871366154
  shellPrice := 4384404400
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

end DiskCovering.N30.Lower.B18.OneDeep.Block023
