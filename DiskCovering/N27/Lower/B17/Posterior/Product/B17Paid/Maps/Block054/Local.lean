module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block023
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block024
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block063
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block086

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block054.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 23 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block023.cached (address%32) key
  | 24 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block024.cached (address%32) key
  | 63 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block063.cached (address%32) key
  | 86 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block086.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block054.Local
