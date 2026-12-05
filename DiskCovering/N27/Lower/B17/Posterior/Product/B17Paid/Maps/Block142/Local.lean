module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block085
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block086
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block123

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block142.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 85 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block085.cached (address%32) key
  | 86 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block086.cached (address%32) key
  | 123 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block123.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block142.Local
