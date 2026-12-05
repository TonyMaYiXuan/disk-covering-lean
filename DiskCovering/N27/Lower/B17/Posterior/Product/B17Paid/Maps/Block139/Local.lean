module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block083
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block084
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block090
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block122
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block123

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block139.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 83 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block083.cached (address%32) key
  | 84 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block084.cached (address%32) key
  | 90 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block090.cached (address%32) key
  | 122 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block122.cached (address%32) key
  | 123 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block123.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block139.Local
