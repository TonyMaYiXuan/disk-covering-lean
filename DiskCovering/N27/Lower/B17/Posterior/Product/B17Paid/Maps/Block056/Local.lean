module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block024
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block025
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block064
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block075
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block077

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block056.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 24 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block024.cached (address%32) key
  | 25 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block025.cached (address%32) key
  | 64 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block064.cached (address%32) key
  | 75 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block075.cached (address%32) key
  | 77 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block077.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block056.Local
