module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRatesPart00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRatesPart01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRatesPart02
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRatesPart03
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRatesPart04
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRatesPart05

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks

def catalogs : List (List DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate) :=
  [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates00.catalog, DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates01.catalog, DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates02.catalog, DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates03.catalog, DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates04.catalog, DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates05.catalog]

def catalog : List DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate := catalogs.flatten
attribute [irreducible] catalog

theorem verified : catalog.all (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11) = true := by
  rw [catalog, List.all_flatten]
  apply List.all_eq_true.mpr
  intro xs hxs
  simp only [catalogs, List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates00.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates01.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates02.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates03.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates04.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates05.verified

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates
