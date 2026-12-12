module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block014
open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep

def code : Exact.Certificate.CompactStream.Payload := ⟨147, r"0RdA(0]]V&6A_-&BVrg81?[quKOX/9:Ga~MyzLhmqL8tkAPgVtPDe9dr:Q$5L,K^:v7Xp,nVHl-r!=yCH=vZgo/9Yu28a%8,(]0!3C*R*p_;kayTKZmQ*Y841sU[3;jmOh4kQ%TMsjpk#q(pWGZDOuUu!]~f+-mjW=moHgn=2]hYQH^v)j;n/(N3IAcYn]w#WM:u3+4YEWTAfAewfbj_S/w1;QIEL5z%P#1cQA#;:3ai?kpw@~wV;m9b)q4p7-1Tm(*PTP[9Q9M;RMJIVr&OObg;OJKvBClN=&3Nv;tr@ZL)&JYRZo*kbQIw.cSu&QG=$WC8=+^HSZnUgPUzhXXsH!@;v+dn^b9OuJ=DbU$#iyE3*M)MFtZYB$35.gXT],Hy_03"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2800,2900⟩
def row00 : Proposal := block.rows[0]?.getD default

def inner00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.inner
attribute [irreducible] inner00
def annulus00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.annulus
attribute [irreducible] annulus00
def boundary00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.boundary
attribute [irreducible] boundary00

def result00 : Priced 16 12 false where
  span := band00
  inner := inner00
  inner_sound := by unfold inner00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  annulus := annulus00
  annulus_sound := by unfold annulus00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  boundary := boundary00
  boundary_sound := by unfold boundary00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  otherPrice := 2473677053
  shellPrice := 3527899645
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

def band01 : Span := ⟨2900,3000⟩
def row01 : Proposal := block.rows[1]?.getD default

def inner01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.inner
attribute [irreducible] inner01
def annulus01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.annulus
attribute [irreducible] annulus01
def boundary01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.boundary
attribute [irreducible] boundary01

def result01 : Priced 16 12 false where
  span := band01
  inner := inner01
  inner_sound := by unfold inner01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  annulus := annulus01
  annulus_sound := by unfold annulus01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  boundary := boundary01
  boundary_sound := by unfold boundary01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  otherPrice := 2424150826
  shellPrice := 3593959186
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

end DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block014
