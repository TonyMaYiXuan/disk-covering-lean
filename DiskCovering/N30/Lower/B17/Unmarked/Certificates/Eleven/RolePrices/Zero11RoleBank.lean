module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalPrices
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RolePrices.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RolePrices.Part01

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RolePrices.Zero11RoleBank
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalPrices
def rows := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RolePrices.Zero11RoleBankPart00.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RolePrices.Zero11RoleBankPart01.rows].flatten
attribute [irreducible] rows
def index : Std.HashMap Nat Bank:=Std.HashMap.ofList (rows.map (fun b=>(b.model,b)))
attribute [irreducible] index

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RolePrices.Zero11RoleBank
