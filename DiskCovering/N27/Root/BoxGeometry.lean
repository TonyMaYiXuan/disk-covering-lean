module

public import DiskCovering.N27.Root.BoxData
public import DiskCovering.Exact.Root.BoxContraction
public import DiskCovering.Exact.Root.BoxCoordinateMeanValue

@[expose] public section

namespace DiskCovering.N27.Root

theorem inBox_iff_mem_box (z : Vector) :
    InBox z ↔ z ∈ Exact.Root.BoxContraction.box center (boxRadiusQ : ℝ) := by
  change (∀ i, Exact.Interval.Contains (inputBounds i) (z i)) ↔
    ∀ i, |z i - center i| ≤ (boxRadiusQ : ℝ)
  simp only [Exact.Interval.Contains, inputBounds, center, Rat.cast_sub, Rat.cast_add, abs_le]
  constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith

theorem box_lipschitz (f : Vector → ℝ) (d : Fin 8 → Vector → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ z, InBox z → ∀ i, HasDerivAt
      (fun t => f (Function.update z i t)) (d i z) (z i))
    (hb : ∀ z, InBox z → ∀ i, |d i z| ≤ M)
    {p q : Vector} (hp : InBox p) (hq : InBox q) :
    |f p - f q| ≤ 8 * M * ‖p - q‖ := by
  simpa using Exact.Root.BoxCoordinateMeanValue.abs_sub_le
    (lo := fun i => ((inputBounds i).lo : ℝ))
    (hi := fun i => ((inputBounds i).hi : ℝ)) f d hM hd hb hp hq

end DiskCovering.N27.Root
