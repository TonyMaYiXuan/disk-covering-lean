module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Part02
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Part03
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Part04
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Part05

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes
def rows := [Zero10ThreeBareBoxesPart00.rows,Zero10ThreeBareBoxesPart01.rows,Zero10ThreeBareBoxesPart02.rows,Zero10ThreeBareBoxesPart03.rows,Zero10ThreeBareBoxesPart04.rows,Zero10ThreeBareBoxesPart05.rows].flatten
attribute [irreducible] rows

theorem verified : rows.all ThreeSingleBoxes.BoxCheck.certifiedFast = true := by
  unfold rows
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true,
    Zero10ThreeBareBoxesPart00.verified, Zero10ThreeBareBoxesPart01.verified,
    Zero10ThreeBareBoxesPart02.verified, Zero10ThreeBareBoxesPart03.verified,
    Zero10ThreeBareBoxesPart04.verified, Zero10ThreeBareBoxesPart05.verified]

end DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes
