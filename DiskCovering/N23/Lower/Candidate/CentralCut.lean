module

public import DiskCovering.N23.Lower.Candidate.CentralCatalogue
public import DiskCovering.N23.Lower.Geometry.FinitePolygonTriangulation
public import DiskCovering.N23.Lower.Geometry.FinitePolygonRelabel
meta import DiskCovering.N23.Lower.Candidate.CentralCatalogue
meta import DiskCovering.N23.Lower.Geometry.FinitePolygonRelabel

@[expose] public section

/-! Remove one actual root face incident to the seven-cycle boundary.
The remaining six original faces form an eight-gon with boundary
`Sᵢ, Z, Sᵢ₊₁, ..., Sᵢ₊₆`. The free-edge condition, orientation, and full
computed boundary are transported, so the shared Catalan completeness
theorem applies to the original face family.
-/
namespace DiskCovering.N23.Lower.Candidate.CentralCut

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N23.Lower.Geometry.FinitePolygonRelabel DiskCovering.N23.Lower.Candidate.CentralCatalogue

def rimEdges : Finset (Vertex × Vertex) :=
  Finset.univ.image (fun i : Fin 7 => (rim i,rim (finRotate 7 i)))

def rootEdges (i : Fin 7) : Finset (Vertex × Vertex) :=
  {(rim i,rim (finRotate 7 i)),(rim (finRotate 7 i),root),(root,rim i)}

structure Data (F : Type*) [Fintype F] [DecidableEq F] where
  tri : F → Triangle Vertex
  distinct : ∀ f, (tri f).a≠(tri f).b ∧ (tri f).b≠(tri f).c ∧ (tri f).c≠(tri f).a
  face_injective : Function.Injective (fun f => (tri f).vertices)
  directed_unique : ∀ f g e, e∈directedEdges (tri f) → e∈directedEdges (tri g) → f=g
  free : ∀ S : Finset F, S.Nonempty →
    ∃ e∈S.biUnion (fun f => directedEdges (tri f)),
      (S.filter (fun f => e∈directedEdges (tri f) ∨ e.swap∈directedEdges (tri f))).card=1
  boundary : boundaryEdges (Finset.univ : Finset F) (fun f => directedEdges (tri f))=rimEdges
  face_count : Fintype.card F=7

private theorem allEdges_erase {V F : Type*} [DecidableEq V] [DecidableEq F]
    (S : Finset F) (E : F → Finset (V × V)) (f : F) (hf : f∈S)
    (hu : ∀ a∈S, ∀ b∈S, ∀ e, e∈E a → e∈E b → a=b) (e : V × V) :
    e∈allEdges (S.erase f) E ↔ e∈allEdges S E ∧ e∉E f := by
  constructor
  · intro he
    obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    refine ⟨Finset.mem_biUnion.mpr ⟨a,ha,he⟩,?_⟩
    intro hef
    exact hne (hu a ha f hf e he hef)
  · rintro ⟨he,hnot⟩
    obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_erase.mpr ⟨?_,ha⟩,he⟩
    rintro rfl
    exact hnot he

private theorem boundary_erase {V F : Type*} [DecidableEq V] [DecidableEq F]
    (S : Finset F) (E : F → Finset (V × V)) (f : F) (hf : f∈S)
    (hu : ∀ a∈S, ∀ b∈S, ∀ e, e∈E a → e∈E b → a=b)
    (hr : ∀ e∈E f, e.swap∉E f) :
    boundaryEdges (S.erase f) E =
      (boundaryEdges S E \ E f) ∪ ((E f \ boundaryEdges S E).image Prod.swap) := by
  ext e
  have hmem := allEdges_erase S E f hf hu
  have hsubset (d : V × V) (hd : d∈E f) : d∈allEdges S E :=
    Finset.mem_biUnion.mpr ⟨f,hf,hd⟩
  have himage : e∈((E f \ boundaryEdges S E).image Prod.swap) ↔
      e.swap∈E f ∧ e.swap∉boundaryEdges S E := by
    constructor
    · rintro he
      obtain ⟨d,hd,he⟩ := Finset.mem_image.mp he
      have hd' := Finset.mem_sdiff.mp hd
      subst e
      simpa only [Prod.swap_swap] using hd'
    · rintro ⟨he,hn⟩
      exact Finset.mem_image.mpr ⟨e.swap,Finset.mem_sdiff.mpr ⟨he,hn⟩,
        Prod.swap_swap e⟩
  rw [Finset.mem_union,Finset.mem_sdiff,himage]
  simp only [boundaryEdges,Finset.mem_filter,hmem,Prod.swap_swap]
  by_cases he : e∈E f
  · have hne := hr e he
    simp only [he,hne,not_true_eq_false,not_false_eq_true,and_false,false_and,
      or_false]
  · by_cases hs : e.swap∈E f
    · have hTs := hsubset e.swap hs
      simp only [he,hs,hTs,not_true_eq_false,not_false_eq_true,and_true,true_and,
        and_false,not_false_eq_true,false_or,not_not]
    · simp only [he,hs,not_false_eq_true,and_true,false_and,or_false]

private theorem finite_root_edges : ∀ (i : Fin 7) (a b c : Fin 8),
    ({a,b,c} : Finset (Fin 8))=rootFace i →
    (rim i,rim (finRotate 7 i))∈directedEdges (⟨a,b,c⟩ : Triangle (Fin 8)) →
    directedEdges (⟨a,b,c⟩ : Triangle (Fin 8))=rootEdges i := by native_decide

private theorem finite_root_no_reverse : ∀ (i : Fin 7) (e : Fin 8 × Fin 8),
    e∈rootEdges i → e.swap∉rootEdges i := by native_decide

private theorem finite_cut_ring : ∀ i : Fin 7,
    ((rimEdges \ rootEdges i) ∪ ((rootEdges i \ rimEdges).image Prod.swap)).image
        (edgeMap (cutEquiv i).symm false) = DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.ring 8 := by native_decide

open scoped Classical
noncomputable section

namespace Data
variable {F : Type*} [Fintype F] [DecidableEq F] (C : Data F)

def faces : Disk := Finset.univ.image (fun f => (C.tri f).vertices)

variable (i : Fin 7) (f₀ : F)
variable (hf : (C.tri f₀).vertices=rootFace i)
variable (he : (rim i,rim (finRotate 7 i))∈directedEdges (C.tri f₀))

include hf he in
theorem deleted_edges : directedEdges (C.tri f₀)=rootEdges i :=
  finite_root_edges i (C.tri f₀).a (C.tri f₀).b (C.tri f₀).c hf he

abbrev Remaining (_C : Data F) (f : F) := ↥((Finset.univ : Finset F).erase f)

theorem remaining_image :
    (Finset.univ : Finset (C.Remaining f₀)).image Subtype.val =
      (Finset.univ : Finset F).erase f₀ := by
  ext f
  simp

def cutTri (f : C.Remaining f₀) : Triangle (Fin 8) :=
  mappedTri (cutEquiv i).symm false (C.tri f.val)

include hf he in
theorem remaining_boundary :
    boundaryEdges (Finset.univ : Finset (C.Remaining f₀))
        (fun f => directedEdges (C.tri f.val)) =
      (rimEdges \ rootEdges i) ∪ ((rootEdges i \ rimEdges).image Prod.swap) := by
  have hE : ∀ e, e∈allEdges (Finset.univ : Finset (C.Remaining f₀))
      (fun f => directedEdges (C.tri f.val)) ↔
        e∈allEdges ((Finset.univ : Finset F).erase f₀)
          (fun f => directedEdges (C.tri f)) := by
    intro e
    simp only [allEdges,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨f.val,f.property,hf⟩
    · rintro ⟨f,hf,he⟩
      exact ⟨⟨f,hf⟩,he⟩
  have hb : boundaryEdges (Finset.univ : Finset (C.Remaining f₀))
      (fun f => directedEdges (C.tri f.val)) =
        boundaryEdges ((Finset.univ : Finset F).erase f₀)
          (fun f => directedEdges (C.tri f)) := by
    ext e
    simp only [boundaryEdges,Finset.mem_filter,hE]
  rw [hb,boundary_erase _ _ f₀ (Finset.mem_univ _)
    (by intro a _ b _ e ha hb; exact C.directed_unique a b e ha hb)]
  · rw [C.boundary,C.deleted_edges i f₀ hf he]
  · intro e hef
    rw [C.deleted_edges i f₀ hf he] at hef ⊢
    exact finite_root_no_reverse i e hef

def polygon : DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data 8 (C.Remaining f₀) where
  size_ge_three := by decide
  tri := C.cutTri i f₀
  distinct := by
    intro f
    have h := C.distinct f.val
    exact ⟨(cutEquiv i).symm.injective.ne h.1,
      (cutEquiv i).symm.injective.ne h.2.1,(cutEquiv i).symm.injective.ne h.2.2⟩
  face_injective := by
    intro f g h
    simp only [cutTri, mappedTri_vertices] at h
    apply Subtype.ext
    exact C.face_injective (vertex_image_injective (cutEquiv i).symm h)
  directed_unique := by
    intro f g e hef heg
    rw [cutTri,mappedTri_directed] at hef heg
    obtain ⟨a,ha,hae⟩ := Finset.mem_image.mp hef
    obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp heg
    have hab := edgeMap_injective (cutEquiv i).symm false (hae.trans hbe.symm)
    apply Subtype.ext
    exact C.directed_unique f.val g.val a ha (hab.symm ▸ hb)
  free := by
    intro S hS
    let T := S.image (Subtype.val : C.Remaining f₀ → F)
    have hT : T.Nonempty := hS.image _
    obtain ⟨e,he,hcount⟩ := C.free T hT
    refine ⟨edgeMap (cutEquiv i).symm false e,?_,?_⟩
    · obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_biUnion.mpr ⟨g,hg,?_⟩
      rw [cutTri,mappedTri_directed]
      exact Finset.mem_image_of_mem _ hef
    · have hm :
        (S.filter (fun f =>
          edgeMap (cutEquiv i).symm false e∈directedEdges (C.cutTri i f₀ f) ∨
          (edgeMap (cutEquiv i).symm false e).swap∈directedEdges (C.cutTri i f₀ f))).image
            Subtype.val =
          T.filter (fun f => e∈directedEdges (C.tri f) ∨ e.swap∈directedEdges (C.tri f)) := by
        ext f
        have hpreserve (g : C.Remaining f₀) :
            (edgeMap (cutEquiv i).symm false e ∈ directedEdges (C.cutTri i f₀ g) ∨
              (edgeMap (cutEquiv i).symm false e).swap ∈ directedEdges (C.cutTri i f₀ g)) ↔
            (e ∈ directedEdges (C.tri g.val) ∨ e.swap ∈ directedEdges (C.tri g.val)) := by
          simp only [cutTri, mappedTri_directed, ← edgeMap_swap, mem_edge_image]
        constructor
        · intro hf
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨hgS, hgE⟩ := Finset.mem_filter.mp hg
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hgS, (hpreserve g).mp hgE⟩
        · intro hf
          obtain ⟨hfT, hfE⟩ := Finset.mem_filter.mp hf
          obtain ⟨g, hgS, rfl⟩ := Finset.mem_image.mp hfT
          exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgS, (hpreserve g).mpr hfE⟩, rfl⟩
      have hc := congrArg Finset.card hm
      rw [Finset.card_image_of_injective _ Subtype.val_injective,hcount] at hc
      exact hc
  boundary := by
    simp_rw [cutTri,mappedTri_directed]
    rw [boundary_image,C.remaining_boundary i f₀ hf he]
    exact finite_cut_ring i
  face_count := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,C.face_count]

theorem close_sortedFaces :
    close i (DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.sortedFaces (C.polygon i f₀ hf he)) = C.faces := by
  have hmap (f : C.Remaining f₀) :
      polygonFace i ((DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.sortedFace (C.polygon i f₀ hf he)) f)=(C.tri f.val).vertices := by
    have hs := (DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.sortedFace_map (C.polygon i f₀ hf he))
      (fun n => cutLabel i ⟨n%8,Nat.mod_lt _ (by decide)⟩) f
    change polygonFace i ((DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.sortedFace (C.polygon i f₀ hf he)) f) = _ at hs
    rw [hs]
    have hcut : ((C.polygon i f₀ hf he).tri f).vertices =
        (C.tri f.val).vertices.image (cutEquiv i).symm := by
      exact mappedTri_vertices _ _ _
    rw [hcut,Finset.image_image]
    have hinv : (fun x : Fin 8 =>
        cutLabel i ⟨((cutEquiv i).symm x).val%8,Nat.mod_lt _ (by decide)⟩)=id := by
      funext x
      have hmod := Nat.mod_eq_of_lt ((cutEquiv i).symm x).isLt
      simp only [hmod]
      exact (cutEquiv i).apply_symm_apply x
    rw [Function.comp_def, hinv, Finset.image_id]
  unfold close DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.sortedFaces
  rw [Finset.image_image]
  simp only [Function.comp_def,hmap]
  ext t
  simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,faces]
  constructor
  · rintro (h | ⟨f,h⟩)
    · exact ⟨f₀,hf.trans h.symm⟩
    · exact ⟨f.val,h⟩
  · rintro ⟨f,h⟩
    by_cases hh : f=f₀
    · subst f
      exact Or.inl (h.symm.trans hf)
    · exact Or.inr ⟨⟨f,Finset.mem_erase.mpr ⟨hh,Finset.mem_univ _⟩⟩,h⟩

include i f₀ hf he in
theorem mem_catalogue (hd : 4≤DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree C.faces root) : C.faces∈catalogue :=
  mem_of_root_cut C.faces i (DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.sortedFaces (C.polygon i f₀ hf he))
    (DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data.triangulates (C.polygon i f₀ hf he)) (C.close_sortedFaces i f₀ hf he) hd

end Data

end
end DiskCovering.N23.Lower.Candidate.CentralCut
