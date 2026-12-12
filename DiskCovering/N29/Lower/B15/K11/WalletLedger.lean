module

public import DiskCovering.N29.Lower.B15.K11.WalletKernel
meta import DiskCovering.N29.Lower.B15.K11.WalletKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet

theorem certified (b : Page) : verifyPlans b = true :=
  (by native_decide : ∀ p : Page, verifyPlans p = true) b

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
