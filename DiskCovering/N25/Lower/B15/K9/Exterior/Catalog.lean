module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open DiskCovering.N25.Lower.Classification

def OriginalOccurs {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 15) : Prop :=
  ∃ k, Occurs C hB (entry k).stress

theorem original_impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 15}
    (source : OriginalOccurs C hB) : False := by
  obtain ⟨k,hk⟩ := source
  exact impossible (entry k).pairs (source_checked k) hk

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
