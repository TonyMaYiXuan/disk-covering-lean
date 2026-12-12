module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block014
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨247, r"0RdA(0]]W]5fBXtHA5E=1OP)aA-VArg[,X;5?e?fCsL;!XjwJG$-Y#)0aMd/Jl3,MF#rTKI*/:O7jHFdtOQQB6^E1zArx7I!!~4D0Tr!5]o~+Bt#iUCj.Z?d1n#3)XBBNOM_$.),QXZjT_lk91d2HTjs-vGMuyH[.me,j0_#,vY_7N==mEa2d/uQf*e(m=uEDDB6x5oFK;)2,4M?jaj3ySEEROx4o/hw=M~0wb?JB=6JkdZ%E)=C#fR]veYgrzbDq;732/+4uh5]I([+=k3/Nl~?;6qy8Isv)9qP~;MVN@@PQP26-0=@ohL?&6kvN(%=#AT*7[4ntCcfne+:&,8:OAvZ^QQQ%rNo[S0BC:0T4Cy*UJv@Qe48T:0Y7Lm,TF#?rk%hxE=KC2Duf/Oa6$^ASP-j895Y.g.+Dq*5D%U(DU&~8*-GxhnVL;]XfRxppt/.E*O4M/s08hM]=po0i6lT1ou1.o4P%y?A6Sm@LF%=*oRq^cg]eqiLw@gITp/4eX0em.VvR0qKg$3^HuS9B~1It^oYykfKY?JPs-1BLKc!-(U01xi2lvqc[Ke[2xP)[H?JlwIrzm.SJrna.Q:GToJrYckcJyvWL0D5[.^6Tzl#yJ]uSzrgJ$!#^2YY/*LLw4s00Ccl"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2100,2150⟩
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
  otherPrice := 2092215569
  shellPrice := 4023463657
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

def band01 : Span := ⟨2150,2200⟩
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
  otherPrice := 2082674215
  shellPrice := 4039080781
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

end DiskCovering.N30.Lower.B18.OneDeep.Block014
