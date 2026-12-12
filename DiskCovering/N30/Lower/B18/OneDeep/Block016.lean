module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block016
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨262, r"0RdA(0]]Ys5)lv$BSRMy1ps3+BgbF:&!.i*z4$/tJ;4^!t0uTl3nvpgnl[3!tiFH+1VNh5$Wjpbs%tusJCa$6ejIS~p@NT&%;*Y5HK-gA2rIJE!!,Qa.bkboSSnW+t)-;uCmWkF17[;]7m2Oj*_bb1xIhSFHhpO,EB_Ui?]V9Pz_finx=HDaO.))1E_s.Lr8VEM;1PF94hI;:uyS/=t%l&2st8bJaQAM0K]e[H):%FKM@d0IGJG[wwg9w4[56K0Iup[@K%6LW1PXl71)[w9:39xpz.WLu1Iog/tZDb$=EM%lfG3E]rgKluTuy4I?Z!#_+ayj==nSOSGI)!Dw7T.JzC_6Bg=Qh-?M;.%@/EewUxd)G&S[]PvTKEaX,RLUnme1eFQ5T,4D~bX@(G3a#.Qsl8a0v[!YKc=lp(DTWMjp$twF*_JYabl14J][EC#jD=RP1#t)-:=XB#4?0sKJm*?#Z=9BL~Qt[Gyq!JZr94pU)=c@z6!9Bm##u9.,e*H-A=7CZ#[mX&wx&FXmY=Ze:,8y31%$&7Des,T4in.IBF]q(A(BZ$_m@FrOsam)bznz00N2mpV2h;L/k1N+PHLOZVjdtQ+@3fKUD7K=MqC)mso9RC?%2uGD0PL/yGbyfCvm-=uyY!xuUe%T/BI#mFKBLF^K0SNv&4E(,~As%Lp!eYn7KXBIe00"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2300,2350⟩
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
  otherPrice := 2056856452
  shellPrice := 4081309248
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

def band01 : Span := ⟨2350,2400⟩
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
  otherPrice := 2040422822
  shellPrice := 4108189527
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

end DiskCovering.N30.Lower.B18.OneDeep.Block016
