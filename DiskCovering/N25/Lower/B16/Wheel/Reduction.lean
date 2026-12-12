module

public import DiskCovering.N25.Lower.B16.Wheel.Sparse
public import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Catalog
meta import DiskCovering.N25.Lower.B16.Wheel.Sparse
meta import DiskCovering.N25.Lower.B16.Wheel.EnergyBlocks.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase

def sparseSource (i : Fin 541) : Fin 600 := ⟨i.val,by have := i.isLt; omega⟩

/-- These first 541 diagrams require only the original OSS, wheel and
one-step fan faces. Each boundary word is checked in its one source frame. -/
theorem sparse_checked : Finset.univ.checkAll (fun i : Fin 541 =>
    Frame.sparse (EnergyBlocks.Energy.source (sparseSource i)))=true := by
  native_decide

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)

theorem rejected (i : Fin 600) (m : CyclicMap 16) (p : Fin 9 ≃ Fin 9)
    (occurs : DiskCovering.N25.Lower.B16.Wheel.Energy.FaceOccurs C hB (EnergyBlocks.Energy.source i) m p) : False := by
  let r := EnergyBlocks.Energy.Catalog.entries i
  have bind : EnergyBlocks.Energy.source i=r.header := EnergyBlocks.Energy.Catalog.sourceData_binding i
  rw [bind] at occurs
  obtain ⟨P⟩ := DiskCovering.N25.Lower.B16.Wheel.Energy.of_faces C hB r.header m p occurs
  exact DiskCovering.N25.Lower.B16.Wheel.Energy.impossible r (EnergyBlocks.Energy.Catalog.actual_check i) P C.cover.1 C.radius_lt

theorem sparse_rejected (T : CatalogPlacement C hB) (wheel : T.row=21) (A : Ordered C hB)
    (m : CyclicMap 8) (i : Fin 541)
    (word : Frame.word (EnergyBlocks.Energy.source (sparseSource i))=Frame.step m A.steps) : False := by
  apply rejected C hB (sparseSource i) (Frame.phase C hB A m) (Frame.core m)
  exact Frame.occurs C hB A m T wheel _ word ((Finset.checkAll_eq_true _ _).mp sparse_checked i (Finset.mem_univ _))

end DiskCovering.N25.Lower.B16.Wheel
