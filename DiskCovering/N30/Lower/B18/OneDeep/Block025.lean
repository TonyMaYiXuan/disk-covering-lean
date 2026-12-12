module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block025
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨237, r"0RdA(0]]W,5)cjyMN/0P1pq=LhlfxAEgd+hQ*uM5;yHS.IW=s+TKuq-gsW]V/m4VVW0@gYmqZs(n(%jGN:Uu7M+7AP=TWSEo4%,q55ax@Eo@3F0tA_7[kg@,&Bi6V&j:c^PKs)EgK22UsoGo?piSjN-4Q+:JXa~*6XYY?6!3r*LU?2aIt.&oM&)XG4E;@7$Vl^eKkwM=Dn0uE?@x2MkHdfuW_0iLiF&TJiqud,ITpy+qTLrBc+J8Lz,(aC++iO_xZxOuA7e1dD2]ZEz/zP(0M#FT;n&W-bOByM1K;DC3L,yi5pb[7xQtyL-R$hzva.O^(cnP1zus:yUZsdSaIx,6Fxt&:oo6Pv3RNU5eJ4k5/Iao3!dGeDcs/;%SnCnZHq_.iQ/Ldn*u/9B-K?)T($!9fxQiUtI)jH9.woD7SvmBbqEoJT4s]xrw77a/o2)idIAoISD?t6[NG!UR-Q%,pQ87m-ANw~,7LnxWwRN0$?vn&G(C*+U[v5.aN;:X^mn4]xIUk1tZ40#3g%Y0Wu)v6*1Cj;1fknD4t$:IL9bWxGV6FB5@1Oc~0dN57Tx&1FPzP7b9+gy@*uRd#?r!/;Jp*-W)%%eJyMbH*/23awBCJ8x(13T.05t."⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨3900,4000⟩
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
  otherPrice := 1839366530
  shellPrice := 4436568776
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

def band01 : Span := ⟨4000,4100⟩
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
  otherPrice := 1824814343
  shellPrice := 4460316751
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

end DiskCovering.N30.Lower.B18.OneDeep.Block025
