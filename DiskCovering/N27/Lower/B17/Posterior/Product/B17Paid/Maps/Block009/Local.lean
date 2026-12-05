module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block002
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block030
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block033

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block009.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 2 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block002.cached (address%32) key
  | 30 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block030.cached (address%32) key
  | 33 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block033.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block009.Local
