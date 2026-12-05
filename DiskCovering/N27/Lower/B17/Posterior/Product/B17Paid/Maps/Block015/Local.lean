module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block003
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block004
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block095
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block096

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block015.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 3 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block003.cached (address%32) key
  | 4 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block004.cached (address%32) key
  | 95 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block095.cached (address%32) key
  | 96 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block096.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block015.Local
