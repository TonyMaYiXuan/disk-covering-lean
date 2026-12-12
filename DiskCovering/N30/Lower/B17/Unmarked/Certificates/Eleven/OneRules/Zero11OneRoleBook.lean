module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroOneRoles
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Part02
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Part03
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Part04
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Part05

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBook
open DiskCovering.N30.Lower.B17.Unmarked.ZeroOneRoles

def table0 : Prices:=Std.HashMap.ofList (DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart00.rows++DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart01.rows)
attribute [irreducible] table0

def table1 : Prices:=Std.HashMap.ofList DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart02.rows
attribute [irreducible] table1

def disk638 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart03.disk638
def disk643 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart03.disk643
def disk644 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart03.disk644
def disk646 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart04.disk646
def disk647 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart04.disk647
def disk656 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart04.disk656
def disk658 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart05.disk658
def disk660 := DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBookPart05.disk660
attribute [irreducible] disk638 disk643 disk644 disk646 disk647 disk656 disk658 disk660

def book : Array Prices:=#[table0,table1]
attribute [irreducible] book

def selected (mi : Nat) : List Choice:=match mi with
  | 638=>disk638
  | 643=>disk643
  | 644=>disk644
  | 646=>disk646
  | 647=>disk647
  | 656=>disk656
  | 658=>disk658
  | 660=>disk660
  | _=>[]

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBook
