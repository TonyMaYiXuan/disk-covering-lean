module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Part02

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees
def rowParts := [DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart00.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart01.rows,DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart02.rows]
def rows := rowParts.flatten
attribute [irreducible] rows

theorem verified : rows.all (fun r=>decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chartOK 10 r) && DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check 10 r)=true:=by
  rw [rows, List.all_flatten]
  apply List.all_eq_true.mpr
  intro xs hxs
  simp only [rowParts, List.mem_cons, List.not_mem_nil, or_false] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart00.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart01.verified
  · exact DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFeesPart02.verified

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees
