module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Part02
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Part03

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes
def rows := [Zero10ThreeSingleBoxesPart00.rows,Zero10ThreeSingleBoxesPart01.rows,Zero10ThreeSingleBoxesPart02.rows,Zero10ThreeSingleBoxesPart03.rows].flatten
attribute [irreducible] rows

theorem verified : rows.all BoxCheck.certifiedFast = true := by
  unfold rows
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true,
    Zero10ThreeSingleBoxesPart00.verified, Zero10ThreeSingleBoxesPart01.verified,
    Zero10ThreeSingleBoxesPart02.verified, Zero10ThreeSingleBoxesPart03.verified]

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes
