module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block055
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block056

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block103.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 55 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block055.cached (address%32) key
  | 56 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block056.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block103.Local
