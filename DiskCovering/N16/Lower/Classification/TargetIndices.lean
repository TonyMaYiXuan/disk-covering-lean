module

public import DiskCovering.N16.Lower.Classification.Input

@[expose] public section

namespace DiskCovering.N16.Classification

/-- Actual global indices, retaining candidate 163.  This is finite input,
not an assumption that every geometric input has already been classified. -/
def actual34Indices : List ℕ :=
  [40, 43, 46, 48, 55, 60, 64, 66, 80, 81, 82, 83, 84, 85, 86, 87,
   88, 89, 91, 128, 129, 130, 131, 138, 139, 140, 141, 142, 143,
   158, 159, 160, 161, 163]

theorem actual34_indices_range : ∀ k ∈ actual34Indices, k < 176 := by decide +kernel

/-- `Fin` conversion occurs only after the raw natural indices are checked,
so an out-of-range literal cannot silently wrap modulo 176. -/
def actual34 : List (Fin 176) :=
  actual34Indices.attach.map (fun k => ⟨k.val, actual34_indices_range k.val k.prop⟩)

theorem actual34_length : actual34.length = 34 := by decide +kernel
theorem actual34_nodup : actual34.Nodup := by decide +kernel
theorem actual34_range : ∀ k ∈ actual34, k.val < 176 := by decide +kernel
theorem actual34_candidate : Classification.Input.candidateCase ∈ actual34 := by decide +kernel
theorem actual34_boundary : ∀ k ∈ actual34,
    Classification.Input.caseBoundary k = 11 ∨ Classification.Input.caseBoundary k = 12 := by
  decide +kernel

theorem actual34_B11_count :
    (actual34.filter (fun k => decide (Classification.Input.caseBoundary k = 11))).length = 19 := by
  decide +kernel

theorem actual34_B12_count :
    (actual34.filter (fun k => decide (Classification.Input.caseBoundary k = 12))).length = 15 := by
  decide +kernel

end DiskCovering.N16.Classification
