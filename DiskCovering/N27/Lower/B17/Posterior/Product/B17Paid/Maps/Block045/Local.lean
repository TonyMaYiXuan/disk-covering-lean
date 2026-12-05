module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block017
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block018
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block111
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block112

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block045.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 17 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block017.cached (address%32) key
  | 18 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block018.cached (address%32) key
  | 111 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block111.cached (address%32) key
  | 112 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block112.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block045.Local
