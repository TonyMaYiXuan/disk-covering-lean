module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block011
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨257, r"0RdA(0ssPm5)cdtL]k;O1OQ@q-6q:l?V5onegVbfIUF$Epcfn1z(eOR1nF;)&3G62G*jTwgZ(M,6,7DJ!i@g(/zbN01zrY_t4iGGjZUE8iA2/F/Z5vbDBra=vSqLxi0v*I,[u)Ucmu3MN:~baQ1a[]3V1*Y.~&G5/p&cuL3:f-XbEoYRXsBUE3qrNuxu&x9bZ%53Gfyy1Sp@PjTM;jV2:AKqo01z]AF/^T:Lcw8su6IKQvJ7]KMxV-2b3tWU!y5Sh6/j6ZSI-l43?@;gB62@0;JXUc$U_/RhCslrS34Y_a&0f3U!pI*ajEoT6h1?3SvQpeIo8gv~%pra9.~(;&.P?0N6-C&SwDKe;Rb3set;b-Bk2]@$NT:PS8y=Dc$J9M?$2=_cTjQVQCnjp$V8:qa?[ROo&Uy:(t]-ENO4mQ@xmkZO9APPyTT8%gycf:TLZSj9U@.%$U*;(hmn%&bpT5%Y;L2vfoU7WUdH$.Qr^I(~s83D~wpp2~V/)V^@f[vNn~zOThS%A?ybP(q6SJkcu=z4*a$zOjHm;%pz*XRTll,*jrxoDKjVWn*tJ2mpU]vBKa[0DpM^%(8Kq]nZDJRfv/UYqh4W0DpJ);.6xd7uc+yu^OZ)jRC1a@mR[4GFVUtiGwF.0sY$.UhMy=gZtqP-6?C-0UCVM"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1800,1850⟩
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
  otherPrice := 2130448619
  shellPrice := 3960891526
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

def band01 : Span := ⟨1850,1900⟩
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
  otherPrice := 2114919646
  shellPrice := 3986299834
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

end DiskCovering.N30.Lower.B18.OneDeep.Block011
