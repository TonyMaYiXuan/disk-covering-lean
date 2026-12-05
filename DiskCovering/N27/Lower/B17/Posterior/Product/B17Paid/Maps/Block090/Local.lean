module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block045
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block046
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block083
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block114
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block115

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block090.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 45 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block045.cached (address%32) key
  | 46 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block046.cached (address%32) key
  | 83 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block083.cached (address%32) key
  | 114 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block114.cached (address%32) key
  | 115 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block115.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block090.Local
