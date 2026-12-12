module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block015
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨252, r"0RdA(0]]X15)lv#BSRMy1ps3+BgbF:&!.i*#rP#VsH%+U3dycM27KXyD#(o[KC/1%ju5[_K?7ddBB[wEav_t5v@A?GF~XOI4c!TZvzpW#KwK6Ux!_uUE4g6SXQ38o!&?&)7/kss=DZtFp6QKlIb=xP6:xwbT&(#[&]Z_K[WRKofQ4)kO;1o~EPB6kU=(F!wsdR1ZRU3sd?i;q4^p!cJ~u=50aXMjE!111]h(-OHc!l+$O!]DqEjcx1UlGB?a/At1xJ^o:39u.U^#AI0@&m~Bx(2DIXc]Q09YQEL&l$,ze*)X-]W*$wv%9~K;w5Olf+yM3EZ3U=+saEB60O)jyxT==du_fzXm=kP^?7TWY,ACT)]9E(v0QQvibll5XPN81XhP4/QW*3.g^=4AB4R8WpT4w2+:azLt2A_.)FWLo*P-x!XAxlA[$C;HMF:L)k_E21UazJd2;I5($g*[aDWl&4Ey8NPw$N-+*QfY!($/xbj%hK[o2]SJlrWS:_$VZ+E*0?I1(?jeKo~/*9~T$R1l!Sd2Z9;K0qwCAanpd)G)T,vV1iGZL3-d01xj(a#R#De^Vn^N73K@ZZ0bdCIAobkusDv0DpO?*5rZ]mNvM!0^0+^b7G?M,/ha#*5yDS5ZBG=06)L~5,~HA2luyjxBl7j2!1)8"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2200,2250⟩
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
  otherPrice := 2084410132
  shellPrice := 4036237828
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

def band01 : Span := ⟨2250,2300⟩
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
  otherPrice := 2074548175
  shellPrice := 4052369527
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

end DiskCovering.N30.Lower.B18.OneDeep.Block015
