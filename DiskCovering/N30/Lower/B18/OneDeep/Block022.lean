module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block022
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨222, r"0RdA(0]]Wu5)cjyL@,%81prebA-SOw/c7(4wR~=&DH?z/Dao!oLJGL^ZU1+E.=5keQAw6OPf5-[PIV#Pda?GO8TfT@8:!IzjQ%p7)Epg;QfU?cNSto^tfyS;5kf_WX:i0Fb;?YEr4Fs;Vx8UrY0(wpKn0VoOT5Z:nSjy=BA!lybbS][W(7K4QBVqcDauG@k;+@TE^X2e-7i1kv(KaO45.+o6cD1MOE%3pMfieE$O^a9iLDy.Iy?N2,1zWpMnHjMpF_Ml25z*Ur0DiDPcXx@d+q[OZoU3gI=v/&Bj,RA*#(;/k:+2Baph(58.&xD96n=sI=Ke=,ChvB-DAsQvVxqNsSyEfB(~%qo?tvCYpAJ&)i=.nR-N0UX0lkaABFW/RzU;i5s?e1H9CWWk+My,o(SF=+D-VfDrGV5RP8PmZ=^38z&M(c*ltt1/*)DYPY3^d#OagmL2L+GX$4Ow/Q.UOJu;D,f](l!g2?(g*CihPOI[k;kHdj5FnXTQiD.?V^Kw0Y4J=46i*!gfebC,/poHsRc~*_7JJzd~$,o,?oiP~N0N3~j4drKQzUm/N+JGAV8vE^+gJ0Mt.G+%4A;=F@"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨3300,3400⟩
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
  otherPrice := 1902769360
  shellPrice := 4333185773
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

def band01 : Span := ⟨3400,3500⟩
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
  otherPrice := 1893084073
  shellPrice := 4348984201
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

end DiskCovering.N30.Lower.B18.OneDeep.Block022
