module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block050
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block051
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block115
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block116

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block096.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 50 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block050.cached (address%32) key
  | 51 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block051.cached (address%32) key
  | 115 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block115.cached (address%32) key
  | 116 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block116.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block096.Local
