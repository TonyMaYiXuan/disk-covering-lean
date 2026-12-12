module

public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Part00
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Part01
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Part02

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuli
def rows := [DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart00.rows,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart01.rows,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart02.rows].flatten
attribute [irreducible] rows

theorem verified : rows.all DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.check = true := by
  unfold rows
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true,
    EarThreeAnnuliPart00.verified, EarThreeAnnuliPart01.verified, EarThreeAnnuliPart02.verified]

end DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuli
