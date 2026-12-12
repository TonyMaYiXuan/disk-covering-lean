module

public import DiskCovering.N25.Lower.Classification.CentralContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

@[expose] public section

/-! Construct the actual ordered central boundary of a prepared 25-cover. -/

namespace DiskCovering.N25.Lower.Classification

open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
noncomputable section

def Prepared25.centralBoundary {ρ : ℝ} (C : Prepared25 ρ) :
    Data C.center C.centralBlock := by
  exact of_normalizedCover C.normalizedCover C.originSite
    (Finset.mem_sdiff.mp C.originSite_deep).2 C.deep_in_centralBlock
    (by
      have hc := C.central_block_eight
      change 8 ≤ (originalBlock C.originSite).card at hc
      omega)

theorem Prepared25.centralBoundary_size {ρ : ℝ} (C : Prepared25 ρ) :
    C.centralBoundary.size = C.centralShell.card :=
  C.centralBoundary.size_eq_shell_card

theorem Prepared25.centralBoundary_size_seven {ρ : ℝ} (C : Prepared25 ρ) :
    7 ≤ C.centralBoundary.size := by
  rw [C.centralBoundary_size]
  exact C.central_shell_seven


end
end DiskCovering.N25.Lower.Classification
