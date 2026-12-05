module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block029
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block030
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block113

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block066.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 29 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block029.cached (address%32) key
  | 30 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block030.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 113 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block113.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block066.Local
