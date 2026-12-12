module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

@[expose] public section

/-! Exact transport of a computed oriented boundary through an injective
vertex labeling, and through an equivalent subtype indexing of faces. -/

namespace DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral (allEdges boundaryEdges)

open scoped Classical
noncomputable section

def pairMap {V W : Type*} (f : V → W) (e : V × V) : W × W := (f e.1,f e.2)

theorem pairMap_injective {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (pairMap f) := by
  intro a b hab
  exact Prod.ext (hf (congrArg Prod.fst hab)) (hf (congrArg Prod.snd hab))

@[simp] theorem pairMap_swap {V W : Type*} (f : V → W) (e : V × V) :
    pairMap f e.swap = (pairMap f e).swap := rfl

theorem allEdges_image {V W F : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq F]
    (f : V → W) (S : Finset F) (E : F → Finset (V × V)) :
    allEdges S (fun t => (E t).image (pairMap f)) = (allEdges S E).image (pairMap f) := by
  ext e
  constructor
  · intro he
    obtain ⟨t,ht,het⟩ := Finset.mem_biUnion.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp het
    exact Finset.mem_image.mpr ⟨d,Finset.mem_biUnion.mpr ⟨t,ht,hd⟩,rfl⟩
  · intro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨t,ht,hdt⟩ := Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨d,hdt,rfl⟩⟩

theorem boundaryEdges_image {V W F : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq F]
    (f : V → W) (hf : Function.Injective f) (S : Finset F) (E : F → Finset (V × V)) :
    boundaryEdges S (fun t => (E t).image (pairMap f)) =
      (boundaryEdges S E).image (pairMap f) := by
  have hp := pairMap_injective hf
  unfold boundaryEdges
  rw [allEdges_image]
  ext e
  constructor
  · intro he
    obtain ⟨he,hrev⟩ := Finset.mem_filter.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_image.mpr
    refine ⟨d,Finset.mem_filter.mpr ⟨hd,?_⟩,rfl⟩
    intro hdrev
    exact hrev (Finset.mem_image.mpr ⟨d.swap,hdrev,pairMap_swap f d⟩)
  · intro he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    have hh := Finset.mem_filter.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨d,hh.1,rfl⟩,?_⟩
    intro hrev
    obtain ⟨a,ha,had⟩ := Finset.mem_image.mp hrev
    have heq : a = d.swap := hp (had.trans (pairMap_swap f d).symm)
    exact hh.2 (heq ▸ ha)

theorem allEdges_subtype {V F : Type*} [DecidableEq V] [Fintype F] [DecidableEq F]
    (P : F → Prop) [DecidablePred P] (E : F → Finset (V × V)) :
    allEdges (Finset.univ : Finset {f // P f}) (fun f => E f.val) =
      allEdges (Finset.univ.filter P) E := by
  ext e
  constructor
  · intro he
    obtain ⟨f,_,hef⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩,hef⟩
  · intro he
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨⟨f,(Finset.mem_filter.mp hf).2⟩,Finset.mem_univ _,hef⟩

theorem boundaryEdges_subtype {V F : Type*} [DecidableEq V] [Fintype F] [DecidableEq F]
    (P : F → Prop) [DecidablePred P] (E : F → Finset (V × V)) :
    boundaryEdges (Finset.univ : Finset {f // P f}) (fun f => E f.val) =
      boundaryEdges (Finset.univ.filter P) E := by
  unfold boundaryEdges
  rw [allEdges_subtype]

theorem boundaryEdges_finset_subtype {V F : Type*} [DecidableEq V] [DecidableEq F]
    (faces : Finset F) (E : F → Finset (V × V)) :
    boundaryEdges (Finset.univ : Finset (↥faces)) (fun f => E f.val) =
      boundaryEdges faces E := by
  unfold boundaryEdges
  have hall : allEdges (Finset.univ : Finset (↥faces)) (fun f => E f.val) =
      allEdges faces E := by
    ext e
    simp only [allEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, he⟩
      exact ⟨f.val, f.property, he⟩
    · rintro ⟨f, hf, he⟩
      exact ⟨⟨f, hf⟩, he⟩
  rw [hall]

end
end DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral
