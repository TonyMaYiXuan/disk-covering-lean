module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block009
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨232, r"0RdA(0ssN%6A/&#BtsVz1ps6tfJ.Ni=uw9Legi*~vY5P6fD~M~i@e@CAwGjMHQ*:3f+cB37RAQ2.~h!!55ML%q4*S2Dp[bcQJVtyoazo5TnY?7-lxrSQKpW$ir8AOJ4/VMFqCl[29-Wx[/UF%(FsA+ct8dCuOMNRg4Mum3B#UF.wd7QOu:(s)f~)?Ipy4dj(heFBu@RRU,X3qKt:2rF5wv#8i9i#KxdI23$0:DJP7o:z/((#J&eGv4/SZ.nZ#FuCy#x/aBiDuf/x2i?9ny.SD8a9H,D)o.2B,HvHn;NE-x&YOKx@dW%99)#lNBRj/My6VetnCalZjj#:Gs(UqA_3pC!l6vj/fOqnhv+l+gtgQVz2vDX$#oK#m4-InewYv/uyX4OxwV.j!:mnG&lMu6Re^E8I9Ect)@9T8[4-T5Z##,U7nF+Bn%AHQeE+MII0UW@3t1PJ%+c,YmHu/U%)$$n;w,d+A8WV3=sI+!*J,Pztc~g%xTVkz#~kFaqt*tO3FJSW@^B060CWO8]w5!Q!]Vy!aFWdV-R?oB@f6n@91r3#kiE/qUNnzgrrB9bdijvlgO&NwtfGlmP1e@lcZ;SKcrz+V,#qUPvwnOy^TMZ9Cr/00)"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1600,1650⟩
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
  otherPrice := 2139792647
  shellPrice := 3945595890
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

def band01 : Span := ⟨1650,1700⟩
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
  otherPrice := 2140006805
  shellPrice := 3945245969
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

end DiskCovering.N30.Lower.B18.OneDeep.Block009
