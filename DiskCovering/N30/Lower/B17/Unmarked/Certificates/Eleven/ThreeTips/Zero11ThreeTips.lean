module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Part02

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips
def rowParts := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart00.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart01.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart02.rows]
def rows := rowParts.flatten
attribute [irreducible] rows

theorem verified : rows.all (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.check)=true:=by
  rw [rows, List.all_flatten]
  apply List.all_eq_true.mpr
  intro xs hxs
  simp only [rowParts, List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart00.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart01.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTipsPart02.verified

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeTips.Zero11ThreeTips
