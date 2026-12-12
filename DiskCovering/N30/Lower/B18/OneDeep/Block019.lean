module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block019
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨232, r"0RdA(0]]W&5)cjwG(#5=1OQVqA-VArXQNIkEqpiFDjKd(s:!Y,Q+l/:YspAVdduhnk0A4A5R,wz92I9$Zu]c~ABErs,ex6QOBqz~R,oXlDUsB%-W/C((uG#JzBPG[R;?]C-my;bfQlp]xmK%pk0(]ctAqe=d1P=2&_/XrwsTd.1/+jes@B;6lVL5p*b+a5-022B)wvn/.zEg5M7W~u3MQgfW]N/ym7WRNk&syH-SM,Q5TRxH:5/A&ES2bKJ=)~j@UDT#(a4V,6ny9eAIT%ZA8@H!y=~_JPKwlw8Y19#74jyT6l6SREcCMZH7;L~gM,TU!-e6CD+8jpn&M/Is^mWSg1qyIzJMsb6W2$qHXIZ3R&?mUhA[8-Suo~E^5c&*!@N)24hlh0AY-]PPPAGnO0~_qQ_k~7mkJkgZ,HvI[Ebn6#ap_s(LyB:5CTBl5%r3$Du@wqs-*9hBYsxK%oFsYpK8=~-1IdutG]5A&6JjS5Qs8[XR7#cx2HudP*RLS4#,jn45&BHJT(KFgke51I/tm$/*~L-yDV8FfkOZ~]*7(cp+Fs6Qw6oRuF4?m;ie5rC+W!%VgTy/-WkiP:h8XRZNgRnI/TsWfd:bOGI!G6"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2700,2800⟩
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
  otherPrice := 1967113077
  shellPrice := 4228145615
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

def band01 : Span := ⟨2800,2900⟩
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
  otherPrice := 1965069477
  shellPrice := 4231455224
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

end DiskCovering.N30.Lower.B18.OneDeep.Block019
