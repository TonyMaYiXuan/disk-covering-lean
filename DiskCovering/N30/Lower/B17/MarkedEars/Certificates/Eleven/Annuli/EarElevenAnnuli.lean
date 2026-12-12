module

public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.Part00
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.Part01
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.Part02
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.Part03
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.Part04

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuli
def rows := [DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuliPart00.rows,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuliPart01.rows,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuliPart02.rows,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuliPart03.rows,DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuliPart04.rows].flatten
attribute [irreducible] rows

theorem verified : rows.all (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.checkFor 11) = true := by
  unfold rows
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true,
    EarElevenAnnuliPart00.verified, EarElevenAnnuliPart01.verified, EarElevenAnnuliPart02.verified,
    EarElevenAnnuliPart03.verified, EarElevenAnnuliPart04.verified]

end DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuli
