module

public import DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue
public import DiskCovering.N27.Lower.Residual.PhaseSupportDomain

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K9.Classification.B16NineSupportDomain
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.OrderedSupportWords

def valid (w : Fin 9 → ℕ) : Bool := decide
  ((∀ j,w j+w (finRotate 9 j)≤6) ∧
    ((used (DiskCovering.N27.Lower.Classification.OrderedSupportWords.support (by decide : 0<16) w)).card,
      (repeated (DiskCovering.N27.Lower.Classification.OrderedSupportWords.support (by decide : 0<16) w)).card)∈
        Residual.PhaseSupportDomain.allowedCounts 16 9)

end DiskCovering.N27.Lower.B16.K9.Classification.B16NineSupportDomain
