module

public import DiskCovering.N18.Lower.Classification.CapFanLabeling
public import DiskCovering.N18.Lower.Classification.ActualInnerLabeling
public import DiskCovering.N18.Lower.Classification.KernelPhysicalLabeling
public import DiskCovering.N18.Lower.Classification.SingleDeepPoint
public import DiskCovering.N18.Lower.Classification.CapFanExtraction

@[expose] public section

/-!
The continuous classification begins with an arbitrary prepared strict
competitor. It constructs the actual inner disk, normalizes its labels to
one of the fifteen kernels, and extracts the complete actual annulus.

No supported circle, Euler count, deep point, dissection, cap/fan word,
literal face transport, angular domain, or local candidate bound is an
input to the public producer. All such witnesses come from this same P.
-/

namespace DiskCovering.N18.Lower.Classification

open DiskCovering.N18.Lower.Classification.ActualDisk
noncomputable section

/-- Actual geometric extraction, before any forest is used. -/
theorem actual_classification {R : ℝ} (P : StrictInput R) :
    Nonempty (ActualClassification P) := by
  obtain ⟨L⟩ := actual_raw_inner_labeling P
  obtain ⟨K,hK⟩ := normalize_actual_inner_disk L
  obtain ⟨A⟩ := actual_raw_cap_fan_labeling P K
  exact ⟨⟨K,hK,A⟩⟩

end
end DiskCovering.N18.Lower.Classification
