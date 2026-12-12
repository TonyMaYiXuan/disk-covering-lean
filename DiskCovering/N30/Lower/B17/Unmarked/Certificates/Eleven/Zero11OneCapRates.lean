module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRatesPart00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRatesPart01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRatesPart02

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks

def catalogs : List (List DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate) :=
  [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates00.catalog, DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates01.catalog, DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates02.catalog]

def catalog : List DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate := catalogs.flatten
attribute [irreducible] catalog

theorem verified : catalog.all (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 11) = true := by
  rw [catalog, List.all_flatten]
  apply List.all_eq_true.mpr
  intro xs hxs
  simp only [catalogs, List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates00.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates01.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates02.verified

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates
