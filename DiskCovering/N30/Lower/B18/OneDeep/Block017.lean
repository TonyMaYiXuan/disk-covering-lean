module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block017
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨272, r"0RdA(0ssP#5)cguHA5E?1OQ^rz:i/6(~5v23rF$z)2I/=t]6_v9Bf(1?C&QLKrVY&N/MFL1fGHwok)GAD1q*;lqTkKR&+lL:LG/UI4loV2_HA~[Wjw^XI$]0EsVzX-b6pD;?=2%P[0TWo!$V0E+=s62%Y=[.4Ev-3glrrc]&FQ%8S5O0~,jF77INyiL/&O=7OfI-akg*FKhCuzN7HqshuX25Tbn;Hp)R1Jt^ny:mB.+i=Ym29vXm_TFO8xk&u3#pxdZN2Es(!D,q@3f:Uj2:39tB.Sio+frMcG-4FI;Nv(hGTzl:YtM.z&1,i:v9bA0qd]WW~c79tzPevUST/Pa70:+5A!rTVJviVV@tWlZr,rh,DNce-!N;(Q@Q+aAAtmM_XvKjlhJ#(*-/P#fbfdraU3xWzHO]vXzj,+ztEay=Ur0NsR!lF&OC;%Z@(iXX5s5mC:SlXnsP#mo~6/z)VqScJyw74BE#*_QcdPqFS*/KivNvetNAOb=d&G*@ox$3[qWu8ufQO/]~Ou+S$l;U;A)uOX?6npjuzO[9uI1PThG:s@yAb)8YPZ2:1Wq)UE0TT3BovS2D5RQ,QR5?D5ImDqw(QE)hND4~=00bksU]w(W5RQfjZlVAHj)mxCA;aWc4a4f&0SNW$-8v8xK8DEvKal[J5MH;Spb(G2x0kT&j+9C8Mds(m5iU,8QI@,Kn!Ja1"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2400,2450⟩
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
  otherPrice := 2020797314
  shellPrice := 4140291459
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

def band01 : Span := ⟨2450,2500⟩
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
  otherPrice := 2004766299
  shellPrice := 4166509087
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

end DiskCovering.N30.Lower.B18.OneDeep.Block017
