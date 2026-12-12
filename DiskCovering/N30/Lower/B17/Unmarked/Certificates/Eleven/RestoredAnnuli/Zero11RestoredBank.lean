module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredCores.Block000
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredCores.Block001
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredCores.Block002
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredCores.Block003

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank
open DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows
def annulus := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Zero11RestoredBankPart00.annulus,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Zero11RestoredBankPart01.annulus].flatten
attribute [irreducible] annulus
def mesh := [RestoredCores.Zero11RestoredCores0.rows,RestoredCores.Zero11RestoredCores1.rows,RestoredCores.Zero11RestoredCores2.rows,RestoredCores.Zero11RestoredCores3.rows].flatten
attribute [irreducible] mesh
def index : Std.HashMap Nat Annulus:=Std.HashMap.ofList (annulus.map (fun v=>(DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.signature v.widths,v)))
attribute [irreducible] index

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank
