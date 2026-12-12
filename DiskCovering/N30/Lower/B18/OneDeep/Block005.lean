module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block005
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨217, r"0RdA(0ssNo5)lvvCQ/s?1presaUWm+c.IGddx55n-L~_zW%N=%#5mfnVxY[)!I[fV,3GL-:PuR,(UKI*(D:#@v6:&0:%;$b9I?r=,wKS:Bz56R&2!2YsV!$jQI$iCItFbny^s(2crQb8p=;HQCu]+=GlT,nxr+aYkWi)iF?uHs-njQ4%v0Vjyod&Lq4-,0=7STMe(qq=Wv*XdTqnbYS_hYP5TL?Y@BSx3ijiNAiawWxmS*OwV/[b~Xl2VEXBD$2WAC@1)05j!ADsgBe,s^YAFbR~W4;wv#H$e+S$vFk9LGd1CBz!u@1*-DP+?E~QsND70nA6H=nBtz2KgD97H6gh%.4.M%+n^wmUh7ZVL@T7%$i+os5xe^mKH_D%7I+9@,47~X]qI%rOJ0;b$T$(2Uj4Irtbx,l860N6v2CQeu11Iy_KBaa&%TD9p*j8g0XjB.2q(4r~%j?PYDe6dCGU_FFVJ3-lj.q=?H?16=Tg@4OD?=tL;VV16$(38q4Ys,nZ2mI?]qb64[xifHl7&^4e/Y0Be3e02[#y@!*(^27&.ACHcKK5Nmu~4qr7F"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1000,1100⟩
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
  otherPrice := 2174239931
  shellPrice := 3889129820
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
  otherPrice := 2169996236
  shellPrice := 3896122483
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

end DiskCovering.N30.Lower.B18.OneDeep.Block005
