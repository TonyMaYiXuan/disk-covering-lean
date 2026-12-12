module

public import DiskCovering.N26.Lower.Classification.ActualCentral

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
open Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (A : Frame D.center D.rho D.boundary)

def innerIndex (i : Fin 8) : Fin 10 := ⟨i.val,by omega⟩

theorem labelsForRim (index : Fin 8 ≃ Fin A.rim.size) (ten : (originalBlock A.root).card=10) :
    ∃ (l : Fin 10 → Fin D.m), Function.Injective l ∧ Finset.univ.image l=originalBlock A.root ∧
      ∀ i : Fin 8, l (innerIndex i)=A.rim.vertex (index i) := by
  let r : Fin 8 → Fin D.m := fun i => A.rim.vertex (index i)
  have ir : Function.Injective r := A.rim.vertex.injective.comp index.injective
  let used := Finset.univ.image r
  have src (i : Fin 8) : r i ∈originalBlock A.root :=
    (Finset.mem_inter.mp (A.rim.vertex_mem (index i))).1
  have sub : used ⊆ originalBlock A.root := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact src i
  let rem := originalBlock A.root\used
  have cnt : rem.card=2 := by
    rw [Finset.card_sdiff_of_subset sub,ten,Finset.card_image_of_injective _ ir]
    decide
  let free := fun i : Fin 2 => rem.equivFin.symm (Fin.cast cnt.symm i)
  let assign := fun i : Fin 10 => if h : i.val<8 then r ⟨i.val,h⟩
    else (free ⟨i.val-8,by omega⟩).val
  have iu (i : Fin 8) : r i∈used := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have no (i : Fin 2) : (free i).val∉used := (Finset.mem_sdiff.mp (free i).property).2
  have fi : Function.Injective free := rem.equivFin.symm.injective.comp (finCongr cnt.symm).injective
  refine ⟨assign,?_,?_,fun i => by simp [assign,innerIndex,i.isLt,r]⟩
  · intro i j h
    dsimp only [assign] at h
    split_ifs at h with a b b
    · exact Fin.ext (congrArg (fun k : Fin 8 => k.val) (ir h))
    · exact (no _ (h ▸ iu _)).elim
    · exact (no _ (h.symm ▸ iu _)).elim
    · have v := congrArg Fin.val (fi (Subtype.ext h))
      apply Fin.ext
      dsimp at v
      omega
  · ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      dsimp [assign]; split
      · exact src _
      · exact (Finset.mem_sdiff.mp (free _).property).1
    · intro hv
      by_cases hu : v∈used
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_image.mpr ⟨innerIndex i,by simp,by simp [assign,innerIndex,i.isLt]⟩
      · let w : rem := ⟨v,Finset.mem_sdiff.mpr ⟨hv,hu⟩⟩
        let j := Fin.cast cnt (rem.equivFin w)
        let i : Fin 10 := ⟨8+j.val,by omega⟩
        refine Finset.mem_image.mpr ⟨i,by simp,?_⟩
        simp [assign,i,j,free,w]

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
