module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block004
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block096
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block097

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block017.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 4 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block004.cached (address%32) key
  | 96 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block096.cached (address%32) key
  | 97 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block097.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block017.Local
