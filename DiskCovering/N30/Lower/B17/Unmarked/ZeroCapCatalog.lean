module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Zero10OneCapRates
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Zero10MultiCapRates
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Zero10OneCapRates
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Zero10MultiCapRates
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11OneCapRates
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.Zero11MultiCapRates

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
def ten := Certificates.Ten.Zero10OneCapRates.catalog++Certificates.Ten.Zero10MultiCapRates.catalog
def eleven := Certificates.Eleven.Zero11OneCapRates.catalog++Certificates.Eleven.Zero11MultiCapRates.catalog

private theorem tenRows : ten.all (fun r=>decide (chartOK 10 r))=true:=by native_decide
private theorem elevenRows : eleven.all (fun r=>decide (chartOK 11 r))=true:=by native_decide

theorem ten_paid {r : Rate} (h : r∈ten) : chartOK 10 r ∧ check 10 r=true:=by
  refine ⟨of_decide_eq_true (List.all_eq_true.mp tenRows r h),?_⟩
  rcases List.mem_append.mp h with a|b
  · exact List.all_eq_true.mp Certificates.Ten.Zero10OneCapRates.verified r a
  · exact List.all_eq_true.mp Certificates.Ten.Zero10MultiCapRates.verified r b

theorem eleven_paid {r : Rate} (h : r∈eleven) : chartOK 11 r ∧ check 11 r=true:=by
  refine ⟨of_decide_eq_true (List.all_eq_true.mp elevenRows r h),?_⟩
  rcases List.mem_append.mp h with a|b
  · exact List.all_eq_true.mp Certificates.Eleven.Zero11OneCapRates.verified r a
  · exact List.all_eq_true.mp Certificates.Eleven.Zero11MultiCapRates.verified r b

end DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog
