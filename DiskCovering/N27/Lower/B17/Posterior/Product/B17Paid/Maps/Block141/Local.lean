module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block084
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block085
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block123

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block141.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 84 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block084.cached (address%32) key
  | 85 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block085.cached (address%32) key
  | 123 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block123.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block141.Local
