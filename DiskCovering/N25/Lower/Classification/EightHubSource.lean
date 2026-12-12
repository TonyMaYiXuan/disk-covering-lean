module

public import DiskCovering.N25.Lower.Classification.EightOneCoreActual
public import DiskCovering.N25.Lower.Classification.B16CoreActual

@[expose] public section

/-! Both frozen entrance theorems label the same kind of central disk, with
eight ordered shell vertices and one deep vertex. Keep the original labeling
of the entrance that supplied it, including its set of original faces. -/

namespace DiskCovering.N25.Lower.Classification.EightHub

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence

inductive Source {ρ : ℝ} (C : Prepared25 ρ) : Nat → Type where
  | fifteen (p : DiskCovering.N25.Lower.Classification.EightOneCoreActual.Parameters C) : Source C 15
  | sixteen (h : C.boundary.count=16) : Source C 16

namespace Source

variable {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} (s : Source C n)

include s in
theorem count_le : n≤16 := by cases s <;> decide

include s in
theorem shell_card : C.centralShell.card=8 := by
  cases s with
  | fifteen p => exact p.shell
  | sixteen h => exact DiskCovering.N25.Lower.Classification.B16CoreActual.central_shell_card C h

include s in
theorem size : C.centralBoundary.size=8 :=
  C.centralBoundary.size_eq_shell_card.trans s.shell_card

noncomputable def index (i : Fin 8) : Fin C.centralBoundary.size := Fin.cast s.size.symm i

noncomputable def label : Fin 9 ↪ Fin C.m :=
  match s with
  | .fifteen p => DiskCovering.N25.Lower.Classification.EightOneCoreActual.label C C.centralBoundary p
  | .sixteen h => DiskCovering.N25.Lower.Classification.B16CoreActual.label C C.centralBoundary h

noncomputable def faces : Finset (Finset Nat) :=
  match s with
  | .fifteen p => DiskCovering.N25.Lower.Classification.EightOneCoreActual.actualFaces C C.centralBoundary p
  | .sixteen h => DiskCovering.N25.Lower.Classification.B16CoreActual.actualFaces C C.centralBoundary h

theorem label_shell (i : Fin 8) :
    s.label (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex i)=C.centralBoundary.vertex (s.index i) := by
  cases s with
  | fifteen p => exact DiskCovering.N25.Lower.Classification.EightOneCoreActual.label_shell C C.centralBoundary p i
  | sixteen h => exact DiskCovering.N25.Lower.Classification.B16CoreActual.label_shell C C.centralBoundary h i

theorem label_hub : s.label 8=C.originSite.val := by
  cases s with
  | fifteen p => exact DiskCovering.N25.Lower.Classification.EightOneCoreActual.label_hub C C.centralBoundary p
  | sixteen h => exact DiskCovering.N25.Lower.Classification.B16CoreActual.label_hub C C.centralBoundary h

theorem label_mem (v : Fin 9) : s.label v∈C.centralBlock := by
  cases s with
  | fifteen p => exact DiskCovering.N25.Lower.Classification.EightOneCoreActual.label_mem C C.centralBoundary p v
  | sixteen h => exact DiskCovering.N25.Lower.Classification.B16CoreActual.label_mem C C.centralBoundary h v

theorem owner_out (i : Fin C.boundary.count) : C.boundary.owner i∉C.centralBlock := by
  intro hi
  exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (C.centralCutData.interior hi))
    ((C.boundary.owner_range _).2 ⟨i,rfl⟩)

theorem owner_ne (i : Fin C.boundary.count) (v : Fin 9) : C.boundary.owner i≠s.label v := by
  intro he
  apply owner_out (C:=C) i
  rw [he]
  exact s.label_mem v

theorem original {f : Finset Nat} (hf : f∈s.faces) :
    ∃ F : VoronoiFace C.center, F.val⊆C.centralBlock ∧
      ∀ v : Fin 9, v.val∈f → s.label v∈F.val := by
  classical
  cases s with
  | fifteen p =>
    have h := DiskCovering.N25.Lower.Classification.EightOneCoreActual.actual_face_transport C C.centralBoundary p hf
    exact ⟨⟨_,(Finset.mem_filter.mp h).1⟩,(Finset.mem_filter.mp h).2,
      fun v hv => (DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual.mem_transport C C.centralBoundary
        (DiskCovering.N25.Lower.Classification.EightOneCoreActual.coreParameters C p) v f).2 hv⟩
  | sixteen hb =>
    have h := DiskCovering.N25.Lower.Classification.B16CoreActual.actual_face_transport C C.centralBoundary hb hf
    exact ⟨⟨_,(Finset.mem_filter.mp h).1⟩,(Finset.mem_filter.mp h).2,
      fun v hv => (DiskCovering.N25.Lower.Classification.B16CoreActual.mem_transport C C.centralBoundary hb v f).2 hv⟩

theorem pullback_rim (a b : Fin 9) :
    ((s.label a,s.label b)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.center C.centralBlock ∨
     (s.label b,s.label a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.center C.centralBlock) ↔
      DiskCovering.N25.Lower.Classification.B16CoreModel.rimEdge a b := by
  cases s with
  | fifteen p =>
    exact DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual.pullback_rim C C.centralBoundary
      (DiskCovering.N25.Lower.Classification.EightOneCoreActual.coreParameters C p) a b
  | sixteen h => exact DiskCovering.N25.Lower.Classification.B16CoreActual.pullback_rim C C.centralBoundary h a b

theorem catalog : DiskCovering.N25.Lower.Classification.B16CoreModel.CatalogHit DiskCovering.N25.Lower.Classification.B16CoreData.actual s.faces := by
  cases s with
  | fifteen p => exact DiskCovering.N25.Lower.Classification.EightOneCoreActual.actual_core C C.centralBoundary p
  | sixteen h => exact DiskCovering.N25.Lower.Classification.B16CoreActual.actual_core C C.centralBoundary h

end Source
end DiskCovering.N25.Lower.Classification.EightHub
