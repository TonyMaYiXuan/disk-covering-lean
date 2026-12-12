module

public import DiskCovering.N29.Lower.B17.K11.UnpaidContract
public import DiskCovering.N29.Lower.B17.K11.ContractProbe
meta import DiskCovering.N29.Lower.B17.K11.UnpaidContract
meta import DiskCovering.N29.Lower.B17.K11.ContractProbe

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
open scoped Classical

def beforeAdvance :=
  let B:=originalBox
  let L:=support B.old
  passes (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.restrictions B++[sub (input B 4) (input B 3),DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid.feeRow .ordinary false false B L]) initial 3
theorem original_face :
    (boxes (physicalBox (sourcePath.foldl cut (integerBox (root .ordinary false false))))).toList=(boxes originalBox).toList ∧
    empty beforeAdvance=false ∧
    1/25<ceiling (supportFor capRaw originalBox.old)+ceiling (supportFor capRaw originalBox.new)+
      originalBox.angleOld.hi-originalBox.angleNew.lo ∧
    empty (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid.region .ordinary false false originalBox)=true := by native_decide

attribute [local irreducible] DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid.region originalBox

theorem original_fee {t : Vars} {l y : ℝ} (h : Inside originalBox t) (g : Edges t)
    (ext : Extra .ordinary false false t) : -(tol 0:ℝ)≤fee .ordinary false false t l y := by
  change -(tol (tag .ordinary):ℝ)≤_
  exact DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid.empty_paid h g ext original_face.2.2.2

def sourcePrice (k : Kind) (p q : Bool) (B : FaceBox) :=
  decide (k=.ordinary ∧ p=false ∧ q=false) && insideBox B originalBox

theorem original_price {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t)
    (g : Edges t) (ext : Extra k p q t) (ok : sourcePrice k p q B=true) : -(tol (tag k):ℝ)≤fee k p q t l y := by
  obtain ⟨kind,within⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨rfl,rfl,rfl⟩:=of_decide_eq_true kind
  exact original_fee (subset_sound h within) g ext

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine
