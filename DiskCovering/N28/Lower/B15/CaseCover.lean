module

public import DiskCovering.N28.Lower.B15.ManyPorts
public import DiskCovering.N28.Lower.Classification.CaseCover

@[expose] public section

namespace DiskCovering.N28.Lower.B15
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral

theorem owner_exclusion : Classification.CaseCover.OwnerExclusion 28 15 := by
  intro d σ D hp h15
  obtain ⟨F⟩ := exists_frame D.diagram.cycle D.normalized D.strict hp (by omega)
  exact ManyPorts.exclude F h15 D.strict D.diagram.normalized
    (OwnerChords.chordless D.diagram.normalized D.normalized hp h15) hp

end DiskCovering.N28.Lower.B15
