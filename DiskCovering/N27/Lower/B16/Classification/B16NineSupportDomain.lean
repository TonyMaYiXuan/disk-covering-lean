module

public import DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue
public import DiskCovering.N27.Lower.Residual.PhaseSupportDomain

@[expose] public section

namespace DiskCovering.N27.Classification.B16NineSupportDomain
open SupportAccounting OrderedSupportWords

def valid (w : Fin 9 → ℕ) : Bool := decide
  ((∀ j,w j+w (finRotate 9 j)≤6) ∧
    ((used (OrderedSupportWords.support (by decide : 0<16) w)).card,
      (repeated (OrderedSupportWords.support (by decide : 0<16) w)).card)∈
        Residual.PhaseSupportDomain.allowedCounts 16 9)

end DiskCovering.N27.Classification.B16NineSupportDomain
