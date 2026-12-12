module

public import DiskCovering.N25.Lower.B15.K8.Annulus.OuterGeometry
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Catalog

@[expose] public section

/-! The bounds on the actual outer geometry select an original enumerated word. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary K9.Exterior.SupportOrder.NineExterior
open DoubleFan.Balanced (Shell)
open scoped BigOperators Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2) (P : prof C hB)

theorem spelling : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration.Conclusion (rawWord C hB hd P) := by
  let : NeZero C.centralBoundary.size :=
    ⟨by have := C.centralBoundary.size_ge_three; omega⟩
  let e := (finCongr (size C hB hd)).symm
  apply DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration.obtains Shells.EightAnnulus.covers
  · exact (Equiv.sum_comp e P.lift.increment).trans P.sum
  · exact fun i=>P.bounded _
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    have t := DiskCovering.N25.Lower.B15.ShellChord.zero_unique C C.centralBoundary (size C hB hd) hB P.lift
      (idx C hB hd i) (idx C hB hd j) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact e.injective t

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart
