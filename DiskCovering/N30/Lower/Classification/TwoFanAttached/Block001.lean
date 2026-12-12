module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached.Block001
open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep

def code : Exact.Certificate.CompactStream.Payload := ⟨137, r"0RdA(0]]Vu5)lv$Bw[m71pq=sKObNK:Ga~NdwN/!C--kaeL0g^JH;+w0)])&9Zf-VU/u4G/aaG3TJJKNExOs(6*iY9tdz,O=JL9M(RNC1Smoy%slowvYD&1aqQ_jYYw/T)I_/Z;I%X)UAIo6=n$G/*t:c&.hYGNAzsma06ch5jlg1Q+BiW8pFOg5ZyrwbB96/4;r*BW6tjiyJeWx-OYL~O^f*aCOrFQ)&!LqsA*i&5c1sU5fOO&?LWsSm]9jkBp1vhvnzg@6G0W08J[pl[qZSt8d$.ZMOmsZKCA03wHVx2P-01MKwD4qKdV)9Nepr?xx1W(ims_MtaKDPWL8~mc]Yu[A600t"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨200,300⟩
def row00 : Proposal := block.rows[0]?.getD default

def inner00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.inner
attribute [irreducible] inner00
def annulus00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.annulus
attribute [irreducible] annulus00
def boundary00 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band00 row00.boundary
attribute [irreducible] boundary00

def result00 : Family where
  span := band00
  inner := inner00
  inner_sound := by unfold inner00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  annulus := annulus00
  annulus_sound := by unfold annulus00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  boundary := boundary00
  boundary_sound := by unfold boundary00; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  otherPrice := 2111525170
  shellPrice := 4179351013
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

def band01 : Span := ⟨300,400⟩
def row01 : Proposal := block.rows[1]?.getD default

def inner01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.inner
attribute [irreducible] inner01
def annulus01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.annulus
attribute [irreducible] annulus01
def boundary01 := DiskCovering.N30.Lower.Classification.TwoFanAttached.forest band01 row01.boundary
attribute [irreducible] boundary01

def result01 : Family where
  span := band01
  inner := inner01
  inner_sound := by unfold inner01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  annulus := annulus01
  annulus_sound := by unfold annulus01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  boundary := boundary01
  boundary_sound := by unfold boundary01; exact DiskCovering.N30.Lower.Classification.TwoFanAttached.sound _ _
  otherPrice := 2104809621
  shellPrice := 4192134209
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFanAttached.Block001
