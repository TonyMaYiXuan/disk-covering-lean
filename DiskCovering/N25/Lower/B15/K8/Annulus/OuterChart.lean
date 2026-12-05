module

public import DiskCovering.N25.Lower.B15.K8.Annulus.OuterGeometry
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Catalog

@[expose] public section

/-! The bounds on the actual outer geometry select an original enumerated word. -/
namespace DiskCovering.N25.B15.EightAnnulus.OuterChart

open Classification CentralPatchBoundary NineExterior.SupportOrder
open DoubleFan.Balanced (Shell)
open scoped BigOperators Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (CentralBarrier.deepSites C.center).card=2) (P : prof C hB)

theorem spelling : Enumeration.Conclusion (rawWord C hB hd P) := by
  let : NeZero C.centralBoundary.size :=
    ⟨by have := C.centralBoundary.size_ge_three; omega⟩
  let e := (finCongr (size C hB hd)).symm
  apply Enumeration.obtains Shells.covers
  · exact (Equiv.sum_comp e P.lift.increment).trans P.sum
  · exact fun i=>P.bounded _
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    have t := ShellChord.zero_unique C C.centralBoundary (size C hB hd) hB P.lift
      (idx C hB hd i) (idx C hB hd j) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact e.injective t

end DiskCovering.N25.B15.EightAnnulus.OuterChart
