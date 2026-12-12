module

public import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Block000
public import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Block001
public import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Block002
public import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Block003
public import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Block004
public import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Block005

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Dispatch

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

theorem actual {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (A : Ordered C hB) (P : CatalogPlacement C hB) (wheel : P.row=21) :
    ∃ (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 8) (i : Fin 6),hard i=DiskCovering.N25.Lower.B16.Wheel.Frame.step m A.steps := by
  have gates (f : Fin 6) : Covers f.val := by
    fin_cases f
    · exact Block000.certified
    · exact Block001.certified
    · exact Block002.certified
    · exact Block003.certified
    · exact Block004.certified
    · exact Block005.certified
  exact reduce C hB A P wheel (gates ⟨A.steps 0,by have := A.short 0; omega⟩)

end DiskCovering.N25.Lower.B16.Wheel.Dispatch
