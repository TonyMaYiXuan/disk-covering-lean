module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block016
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block017
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block110
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block111

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block043.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 16 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block016.cached (address%32) key
  | 17 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block017.cached (address%32) key
  | 110 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block110.cached (address%32) key
  | 111 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block111.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block043.Local
