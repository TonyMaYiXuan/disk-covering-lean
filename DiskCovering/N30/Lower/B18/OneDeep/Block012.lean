module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block012
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨247, r"0RdA(0]]W]5)cjxG(#5=1OQVq5yMabr/w0PD^[l#5GbBneE/,E4*[!?sgX^vg@[hEX7VNdbs:lzm^3w@ugfYN+?a+Ie(oC$gNK?gP.9nsbO7$g1zP8YkqDybTrMuo5J0Nhh0/pXs=:o;x$!W]02X9LB222[!XHY_S0@NCREruo3Yn2(,xYMsTOd-T:.D51:sD2Fk%*zn1Sm4SCL^mweN0;fEgkzo:r57FN17,NLc)ju=Df1^w2LFsMUDKH!aa.?1,CbK+y:(zZ04x.8+oCdodAcLTK6iC$he$2]e_g2/5pL9(s1tQ-Ze[=R4/J90?*StHE7Wn?ImDWmR_,@d-0yJ7=4!=dNksqH?6Cl:WTJN%O.#?Q7bv31y-_2!Rs%e(g236sRqFHzB@8O1RQ.@%B:H.e8@GN4iXS#HEI/VGvag2YPHV.PQgWMxJGTBaxPW0j&5oSR@@2%FUiv_0Dd#BN[F.taY7^Za&!m?.W/599&5w4J_T*$]=?AX@6);#c5+I)K)xL]f)o[DlRefHV*V_aaIgobt1sAH=Bj_?0h-Vc06jVmSGIZs9,Q0@]EnIcb~7U9=g)Fy+i^SaJv,prS7bVX]j3x2fF7N2Kc5zP1Jl=xH7-~0/3:z!tO4oWtd?ay-tx)-H=+~*1x^Q"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1900,1950⟩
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
  otherPrice := 2110825488
  shellPrice := 3993004147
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

def band01 : Span := ⟨1950,2000⟩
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
  otherPrice := 2103833463
  shellPrice := 4004442577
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

end DiskCovering.N30.Lower.B18.OneDeep.Block012
