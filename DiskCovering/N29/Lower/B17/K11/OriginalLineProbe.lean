module

public import DiskCovering.N29.Lower.B17.K11.JetPay
public import DiskCovering.N29.Lower.B17.K11.JetProbe
public import DiskCovering.N29.Lower.B17.K11.OriginalLinePay
meta import DiskCovering.N29.Lower.B17.K11.JetProbe
meta import DiskCovering.N29.Lower.B17.K11.OriginalLinePay

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
def feePath : List Nat := [6, 9, 0, 7, 9, 1, 6, 8, 2, 4, 1, 6, 8, 2, 4, 1, 7, 9, 2, 4, 1]
def feeFace : FaceBox := ⟨⟨197430841913/68719476736,203669410760/68719476736⟩,⟨241291262689/68719476736,249065668890/68719476736⟩,⟨241291262689/68719476736,249065668890/68719476736⟩,⟨-18249316042/68719476736,-15642270893/68719476736⟩,⟨23463406337/68719476736,26070451486/68719476736⟩⟩
def proposed : Vector ℚ 5 := #v[0,0,163/492,0,0]
def listedDebit : ℚ := 3300114786033432981/4000000000000000000
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval

theorem fee_address : (boxes (physicalBox (feePath.foldl cut (integerBox (root .jump false false))))).toList=(boxes feeFace).toList ∧
    fixedCap feeFace.old=listedDebit ∧ room .jump false false feeFace (Vector.replicate 5 0)< -8/100 ∧
    1/5<room .jump false false feeFace proposed ∧ funded .jump false false feeFace proposed 0=true := by native_decide
theorem auto_receipt : automatic .jump false false feeFace 0=true := by native_decide
theorem fee_representative {t : Vars} {l y : ℝ} (h : Inside feeFace t) (g : Edges t) :
    -(tol (tag .jump):ℝ)≤fee .jump false false t l y :=
  funded_sound h g (by simp [MarkDebit]) fee_address.2.2.2.2
theorem fee_subbox {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t) (g : Edges t) (b : insideBox B feeFace=true) :
    -(tol (tag .jump):ℝ)≤fee .jump false false t l y :=
  fee_representative (subset_sound h b) g
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
def savedLine : Line:=⟨0,255,55895742656,-158558703476,40287578013⟩

theorem source_box : support feeFace.old=savedLine ∧ supports savedLine feeFace.old=true ∧
    1/10<lowerPaid .jump false false feeFace savedLine (Vector.replicate 5 0)+tol (tag .jump) ∧
    chargedAt .jump false false feeFace savedLine (Vector.replicate 5 0)=true := by native_decide

theorem paid_original {t : Vars} {l y : ℝ} (hit : Inside feeFace t) (geometry : Edges t) :
    -(tol (tag .jump):ℝ)≤fee .jump false false t l y :=
  chargedAt_sound (by decide) hit geometry source_box.2.1 source_box.2.2.2

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
