module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached.Block009
open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep

def code : Exact.Certificate.CompactStream.Payload := ⟨147, r"0RdA(1pon)6A_-(BvTg=1pq[cJdXeX6Vr,.yUow%xlUH:a%+eLY4!:ZIW&s)bUzC_W?3lO-buYIIfBlh$jIE~opZq%P8bvd-pW,APsL8sun:BTr+0wFF!x080UsD_@Lh$br6%tRr.0(E)a08MFjc?DM7*/pJ&CL7=7OWjEgia9Ql+d&DEv4a[!hCh3MsEbY#Px)x8)[)%jF6Ak^WW^aRiT(yS:DSBUJDZ/O(zL,lgf7REBMj*Fp&&8Of%m:JA*nl3*IFJw[d;.Ehs;X#S,^w74M#JJlppHY_eAx_Dwud$1DlAOgPYBC9n#AqY/L+MZ5/%wBUvOu/=Up-VgB*:-S1XTM-fz@Ue3Tzr.k)FbfVq*R]l5Td7wcDY#--;hlMp~MnD27Df"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨1800,1900⟩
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
  otherPrice := 1901287226
  shellPrice := 4579169479
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

def band01 : Span := ⟨1900,2000⟩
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
  otherPrice := 1853484062
  shellPrice := 4669979440
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFanAttached.Block009
