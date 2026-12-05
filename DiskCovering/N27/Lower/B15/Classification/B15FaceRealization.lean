module

public import DiskCovering.N27.Lower.Residual.SourceIncidence

@[expose] public section

namespace DiskCovering.N27.Classification.B15SourceRealization

open Residual UnitDiskVoronoi

variable {R : ℝ} (C : ActualCompetitor R)

def FaceRealized (vertex : Fin 27 → Fin C.siteCount) (f : Finset ℕ) : Prop :=
  ∀ a b : Fin 27, a.val ∈ f → b.val ∈ f → SourceIncidence.Related C (vertex a) (vertex b)

def FacesRealized (vertex : Fin 27 → Fin C.siteCount) (F : Finset (Finset ℕ)) : Prop :=
  ∀ f ∈ F, FaceRealized C vertex f

theorem FaceRealized.actual_triangle {vertex : Fin 27 → Fin C.siteCount}
    (corners : Fin 3 → Fin 27)
    (h : FaceRealized C vertex (Finset.univ.image fun j => (corners j).val))
    (hinj : Function.Injective (vertex ∘ corners)) :
    ∃ f : C.Face, ∀ j, vertex (corners j) ∈ f.val := by
  have mem (j : Fin 3) : (corners j).val ∈ Finset.univ.image (fun j => (corners j).val) :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have adjacent (i j : Fin 3) (hne : i ≠ j) :
      VoronoiAdjacent C.centers (vertex (corners i)) (vertex (corners j)) :=
    (h _ _ (mem i) (mem j)).resolve_left fun he => hne (hinj he)
  obtain ⟨f, hf⟩ := C.clique_has_actual_face
    (adjacent 0 1 (by decide)) (adjacent 1 2 (by decide)) (adjacent 2 0 (by decide))
  refine ⟨f, ?_⟩
  intro j
  fin_cases j <;> rw [hf] <;> simp

end DiskCovering.N27.Classification.B15SourceRealization
