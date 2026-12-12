module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block024
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨227, r"0RdA(0]]Wz5)cjyG(#5=1pq=bA-VArGowx@gx*GM46yK5t0uT8qg@y7fJSSlzJLiW5fX!_qRgJP&ZH3EhBH$tQ~*,c4OWNYVGb1[py7++lYPNfK19E.O0~_fZWvS(xG/3oZn-&oO:M68m2U73u6(Ni04B6&THaN](u96-D&*)HpzUcaW([d7uq&dvfFIcDhd8eN$XujKUk(L7e:7:)!o5bz/%f&!ASayHx(_?M/*+T35meac?dr*nvnNoF@A;2by@Lqu-AU04jul6~*(^K^/mIfX4ANA5MR7ao.Wa~[t,-dE;T:ARh&8=7,beaVi17gvCb%lpUSjyG%4^dCfC;:k]Bx^n:htvuco7C,k-]V3]hU70omO/qJ=@!4ABDo(+;4fNF0^0:Dzyg&zEG5Zct9v,h9*@6MlHbtt)-.$lO2)T0t[$,96GJuVkldbR^o,$5y]N)/rj[XJ&da4a9%i:-axKZ;/-ufSAM@[NcEE_=ZbaZb2gk6PSA5Oia[nsxY=@2p!2^yy;Z2E:RAjdzyNT1W,GxL0m1UlaxzcY-QHLQ*RV.etM.wiKpY-8TdArk7RMIOXweq~W9wqcLDk@k*ez3:HNM~c"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨3700,3800⟩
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
  otherPrice := 1856037073
  shellPrice := 4409423971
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

def band01 : Span := ⟨3800,3900⟩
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
  otherPrice := 1845465049
  shellPrice := 4426656249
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

end DiskCovering.N30.Lower.B18.OneDeep.Block024
