module

public import DiskCovering.N23.Lower.Residual.DeepEdgeOrientation
public import DiskCovering.N23.Lower.Candidate.CentralCut
meta import DiskCovering.N23.Lower.Residual.DeepEdgeOrientation
meta import DiskCovering.N23.Lower.Candidate.CentralCut

@[expose] public section

/-! The oriented seven-face contraction of the actual double-deep block.
The computed boundary and free-edge properties are transported from the
original face family, using the chain contraction proved separately.
-/
namespace DiskCovering.N23.Lower.Residual.B14DoubleCore.Data

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N23.Lower.Residual.DeepEdgeOrientation
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.B14DoubleCore.Data D)

theorem triangle_vertex_mem (f : P.OriginalFace) :
    (positiveTriangle f.val).a∈D.centralBlock ∧
    (positiveTriangle f.val).b∈D.centralBlock ∧
    (positiveTriangle f.val).c∈D.centralBlock := by
  have hsub : (positiveTriangle f.val).vertices⊆D.centralBlock := by
    rw [positiveTriangle_vertices]
    exact (D.mem_centralFaces f.val).mp f.property
  exact ⟨hsub (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]),hsub (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]),
    hsub (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])⟩

def oldTri (f : P.OriginalFace) : Triangle (Fin 9):=
  ⟨P.index (positiveTriangle f.val).a (P.triangle_vertex_mem f).1,
   P.index (positiveTriangle f.val).b (P.triangle_vertex_mem f).2.1,
   P.index (positiveTriangle f.val).c (P.triangle_vertex_mem f).2.2⟩

theorem oldTri_image (f : P.OriginalFace) : (P.oldTri f).vertices.image P.vertex=f.val.val := by
  simp only [oldTri,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.image_insert,Finset.image_singleton,P.vertex_index]
  exact positiveTriangle_vertices f.val

theorem oldTri_vertices (f : P.OriginalFace) : (P.oldTri f).vertices=(P.slot f).val := by
  apply Finset.image_injective P.vertex_injective
  rw [P.oldTri_image,P.slot_image]

theorem oldTri_distinct (f : P.OriginalFace) :
    (P.oldTri f).a≠(P.oldTri f).b ∧ (P.oldTri f).b≠(P.oldTri f).c ∧
      (P.oldTri f).c≠(P.oldTri f).a := by
  have ht:=positiveTriangle_valid D.normalizedCover f.val
  refine ⟨?_,?_,?_⟩ <;> intro h
  · apply ht.1.1
    simpa only [oldTri,P.vertex_index] using congrArg P.vertex h
  · apply ht.2.1.1
    simpa only [oldTri,P.vertex_index] using congrArg P.vertex h
  · apply ht.2.2.1
    simpa only [oldTri,P.vertex_index] using congrArg P.vertex h

theorem oldTri_edges (f : P.OriginalFace) :
    (directedEdges (P.oldTri f)).image (pairMap P.vertex)=directedEdges (positiveTriangle f.val) := by
  simp only [oldTri,directedEdges,Finset.image_insert,Finset.image_singleton,pairMap,P.vertex_index]

theorem oldTri_directed_unique (f g : P.OriginalFace) (e : Fin 9×Fin 9)
    (hf : e∈directedEdges (P.oldTri f)) (hg : e∈directedEdges (P.oldTri g)) : f=g := by
  have hfm : pairMap P.vertex e∈directedEdges (positiveTriangle f.val) := by
    rw [←P.oldTri_edges]
    exact Finset.mem_image_of_mem _ hf
  have hgm : pairMap P.vertex e∈directedEdges (positiveTriangle g.val) := by
    rw [←P.oldTri_edges]
    exact Finset.mem_image_of_mem _ hg
  exact Subtype.ext (directed_edge_unique D.normalizedCover _ _ _ hfm hgm)

def rim9 : Finset (Fin 9×Fin 9):=Finset.univ.image (fun i : Fin 7=>
  (DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i,DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim (finRotate 7 i)))

theorem rimIndex_next (i : Fin 7) :
    P.rimIndex (finRotate 7 i)=finRotate D.centralBoundary.size (P.rimIndex i) := by
  apply Fin.ext
  simp only [rimIndex,Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,P.rim]

theorem oldTri_boundary : boundaryEdges (Finset.univ : Finset P.OriginalFace)
    (fun f=>directedEdges (P.oldTri f))=rim9 := by
  apply Finset.image_injective (pairMap_injective P.vertex_injective)
  rw [←boundaryEdges_image _ P.vertex_injective]
  simp_rw [P.oldTri_edges]
  rw [boundaryEdges_finset_subtype D.centralFaces (fun f => directedEdges (positiveTriangle f))]
  change DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim D.center D.centralBlock=_
  rw [D.centralBoundary.rim_complete]
  unfold rim9
  rw [Finset.image_image]
  ext e
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_def,pairMap,
    DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim,P.vertex_rim,P.rimIndex_next]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨Fin.cast P.rim i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨P.rimIndex i,hi⟩

def remainingOriginal : Finset P.OriginalFace:=Finset.univ.filter (fun f=>f.val∈P.retained)
abbrev ContractedFace (P : DiskCovering.N23.Lower.Residual.B14DoubleCore.Data D):=↥P.remainingOriginal

theorem remainingOriginal_image : P.remainingOriginal.image Subtype.val=P.retained := by
  ext f
  simp only [remainingOriginal,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨g,hg,rfl⟩;exact hg
  · intro hf
    exact ⟨⟨f,(Finset.mem_sdiff.mp hf).1⟩,hf,rfl⟩

theorem remainingOriginal_card : P.remainingOriginal.card=7 := by
  have h:=congrArg Finset.card P.remainingOriginal_image
  rwa [Finset.card_image_of_injective _ Subtype.val_injective,P.retained_card] at h

def contractedTri (f : P.ContractedFace) : Triangle (Fin 8):=mapped (P.oldTri f.val)

theorem contractedTri_vertices (f : P.ContractedFace) :
    (P.contractedTri f).vertices=(P.slot f.val).val.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse := by
  rw [←P.oldTri_vertices]
  simp only [contractedTri,mapped,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.image_insert,Finset.image_singleton]

theorem contractedTri_distinct (f : P.ContractedFace) :
    (P.contractedTri f).a≠(P.contractedTri f).b ∧
    (P.contractedTri f).b≠(P.contractedTri f).c ∧
    (P.contractedTri f).c≠(P.contractedTri f).a := by
  have hc : (P.contractedTri f).vertices.card=3 := by
    rw [P.contractedTri_vertices]
    exact P.contractedFace_card f.val.val (Finset.mem_filter.mp f.property).2
  have h : ∀ a b c : Fin 8,({a,b,c} : Finset (Fin 8)).card=3 → a≠b ∧ b≠c ∧ c≠a := by
    native_decide
  exact h _ _ _ hc

theorem contractedTri_injective : Function.Injective (fun f : P.ContractedFace=>(P.contractedTri f).vertices) := by
  intro f g h
  change (P.contractedTri f).vertices=(P.contractedTri g).vertices at h
  rw [P.contractedTri_vertices,P.contractedTri_vertices] at h
  have he:=P.contractedFace_injective (Finset.mem_filter.mp f.property).2
    (Finset.mem_filter.mp g.property).2 h
  exact Subtype.ext (Subtype.ext he)

private theorem rim_weight (e : Fin 8×Fin 8) :
    (∑ d∈rim9,weight e (pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d))=
      (if e∈Candidate.CentralCut.rimEdges then (1 : ℤ) else 0)-
        (if e.swap∈Candidate.CentralCut.rimEdges then 1 else 0) := by
  have h : ∀ e : Fin 8×Fin 8,
      (∑ d∈rim9,weight e (pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d))=
        (if e∈Candidate.CentralCut.rimEdges then (1 : ℤ) else 0)-
          (if e.swap∈Candidate.CentralCut.rimEdges then 1 else 0) := by native_decide
  exact h e

theorem old_signed_sum (e : Fin 8×Fin 8) :
    (∑ f : P.OriginalFace,∑ d∈directedEdges (mapped (P.oldTri f)),weight e d)=
      (if e∈Candidate.CentralCut.rimEdges then (1 : ℤ) else 0)-
        (if e.swap∈Candidate.CentralCut.rimEdges then 1 else 0) := by
  have h:=sum_faces_eq_boundary (Finset.univ : Finset P.OriginalFace)
    (fun f=>directedEdges (P.oldTri f))
    (fun d=>(weight e (pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d) : ℝ))
    (fun f _ g _ d hf hg=>P.oldTri_directed_unique f g d hf hg)
    (by
      intro d _
      let p := pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d
      have hswap (q : Fin 8×Fin 8) : p.swap=q ↔ p=q.swap := by
        constructor <;> intro h <;> simpa only [Prod.swap_swap] using congrArg Prod.swap h
      have hz : weight e p + weight e p.swap = 0 := by
        simp only [weight,hswap,Prod.swap_swap]
        ring
      have hp : pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d.swap = p.swap :=
        pairMap_swap _ _
      rw [hp]
      exact_mod_cast hz)
  rw [P.oldTri_boundary] at h
  have hz : (∑ f : P.OriginalFace,∑ d∈directedEdges (P.oldTri f),
      weight e (pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d))=
        ∑ d∈rim9,weight e (pairMap DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse d) := by exact_mod_cast h
  simp_rw [DiskCovering.N23.Lower.Residual.DeepEdgeOrientation.transport _ (P.oldTri_distinct _) e] at hz
  exact hz.trans (rim_weight e)

theorem contracted_signed_sum (e : Fin 8×Fin 8) :
    (∑ f : P.ContractedFace,∑ d∈directedEdges (P.contractedTri f),weight e d)=
      (if e∈Candidate.CentralCut.rimEdges then (1 : ℤ) else 0)-
        (if e.swap∈Candidate.CentralCut.rimEdges then 1 else 0) := by
  have hsub : (∑ f∈P.remainingOriginal,
      ∑ d∈directedEdges (mapped (P.oldTri f)),weight e d)=
      ∑ f : P.OriginalFace,∑ d∈directedEdges (mapped (P.oldTri f)),weight e d := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ hf
    have hnot : f.val∉P.retained:=by
      intro hh;exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have hboth : P.x∈f.val.val ∧ P.y∈f.val.val := by
      have hshared : f.val∈D.starFaces P.x∩D.starFaces P.y := by
        by_contra hh;exact hnot (Finset.mem_sdiff.mpr ⟨f.property,hh⟩)
      exact ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp (Finset.mem_inter.mp hshared).1,
        ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp (Finset.mem_inter.mp hshared).2⟩
    apply removed_sum_zero _ (P.oldTri_distinct f) ?_ ?_ e
    · rw [P.oldTri_vertices]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [P.vertex_x] using hboth.1⟩
    · rw [P.oldTri_vertices]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [P.vertex_y] using hboth.2⟩
  rw [←P.old_signed_sum e,←hsub]
  exact Finset.sum_coe_sort P.remainingOriginal
    (fun f=>∑ d∈directedEdges (mapped (P.oldTri f)),weight e d)

def contractedSlot (f : P.ContractedFace) : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.Triangle:=P.slot f.val

theorem contractedSlot_injective : Function.Injective P.contractedSlot := by
  intro f g h
  exact Subtype.ext (P.slot_injective h)

theorem contractedSlot_mem (f : P.ContractedFace) :
    P.contractedSlot f∈DiskCovering.N23.Lower.Residual.DeepEdgeContraction.retained P.slots := by
  refine Finset.mem_filter.mpr ⟨(P.mem_slots _).mpr ⟨f.val,rfl⟩,?_⟩
  have hf:=(Finset.mem_filter.mp f.property).2
  change ¬((7 : Fin 9)∈P.faceLabels f.val.val ∧ 8∈P.faceLabels f.val.val)
  simpa only [faceLabels,Finset.mem_filter,Finset.mem_univ,true_and,P.vertex_x,P.vertex_y]
    using P.retained_not_both f.val.val hf

theorem contracted_pair_count (e : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.SmallEdge) :
    ((Finset.univ : Finset P.ContractedFace).filter
      (fun f=>e.val⊆(P.contractedTri f).vertices)).card≤2 := by
  let S:=(Finset.univ : Finset P.ContractedFace).filter
    (fun f=>e.val⊆(P.contractedTri f).vertices)
  have hs : S.image P.contractedSlot⊆
      (DiskCovering.N23.Lower.Residual.DeepEdgeContraction.retained P.slots).filter
        (fun t=>e.val⊆t.val.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse) := by
    intro t ht
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
    refine Finset.mem_filter.mpr ⟨P.contractedSlot_mem f,?_⟩
    have hh:=(Finset.mem_filter.mp hf).2
    rwa [P.contractedTri_vertices] at hh
  have hc:=Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ P.contractedSlot_injective] at hc
  exact hc.trans (DiskCovering.N23.Lower.Residual.DeepEdgeContraction.contracted_pair_le_two P.slots
    P.slots_pair_le_two P.slots_clique e)

private theorem directed_pair (t : Triangle (Fin 8))
    (ht : t.a≠t.b ∧ t.b≠t.c ∧ t.c≠t.a) (a b : Fin 8) (hab : a≠b) :
    ((a,b)∈directedEdges t ∨ (b,a)∈directedEdges t) ↔ {a,b}⊆t.vertices := by
  rcases t with ⟨x,y,z⟩
  simp only [directedEdges,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  aesop

theorem contracted_touching_count (e : Fin 8×Fin 8) :
    ((Finset.univ : Finset P.ContractedFace).filter (fun f=>
      e∈directedEdges (P.contractedTri f) ∨ e.swap∈directedEdges (P.contractedTri f))).card≤2 := by
  rcases e with ⟨a,b⟩
  by_cases hab : a=b
  · subst b
    have hempty : ((Finset.univ : Finset P.ContractedFace).filter (fun f=>
        (a,a)∈directedEdges (P.contractedTri f) ∨ (a,a)∈directedEdges (P.contractedTri f)))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hh:=(Finset.mem_filter.mp hf).2
      have hm:=hh.elim id id
      exact no_reverse P.contractedTri P.contractedTri_distinct f (a,a) hm hm
    simpa only [Prod.swap_prod_mk,hempty,Finset.card_empty] using (show (0 : ℕ)≤2 by omega)
  · let d : DiskCovering.N23.Lower.Residual.DeepEdgeContraction.SmallEdge:=⟨{a,b},Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,by simp [hab]⟩⟩
    have hh : ((Finset.univ : Finset P.ContractedFace).filter (fun f=>
        (a,b)∈directedEdges (P.contractedTri f) ∨ (b,a)∈directedEdges (P.contractedTri f)))=
        (Finset.univ.filter (fun f=>d.val⊆(P.contractedTri f).vertices)) := by
      ext f
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,d,
        directed_pair _ (P.contractedTri_distinct f) a b hab]
    simpa only [Prod.swap_prod_mk,hh] using P.contracted_pair_count d

theorem contracted_directed_unique :
    ∀ f g e,e∈directedEdges (P.contractedTri f) →
      e∈directedEdges (P.contractedTri g) → f=g :=
  directed_unique_of_balance P.contractedTri P.contractedTri_distinct
    Candidate.CentralCut.rimEdges P.contracted_touching_count P.contracted_signed_sum

theorem contracted_boundary : boundaryEdges (Finset.univ : Finset P.ContractedFace)
    (fun f=>directedEdges (P.contractedTri f))=Candidate.CentralCut.rimEdges := by
  apply boundary_of_balance P.contractedTri P.contractedTri_distinct
    Candidate.CentralCut.rimEdges ?_ P.contracted_touching_count P.contracted_signed_sum
  have h : ∀ e : Fin 8×Fin 8,e∈Candidate.CentralCut.rimEdges →
      e.swap∉Candidate.CentralCut.rimEdges := by native_decide
  exact h

theorem contracted_free_edges (S : Finset P.ContractedFace) (hne : S.Nonempty) :
    ∃ e∈S.biUnion (fun f=>directedEdges (P.contractedTri f)),
      (S.filter (fun f=>e∈directedEdges (P.contractedTri f) ∨
        e.swap∈directedEdges (P.contractedTri f))).card=1 := by
  let T:=S.image (Subtype.val : P.ContractedFace→P.OriginalFace)
  have hT : ∀ f∈T,f.val∈P.retained := by
    intro f hf
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
    exact (Finset.mem_filter.mp g.property).2
  obtain ⟨d,hd⟩:=P.actual_contracted_free T hT (hne.image _)
  have himage :
      (S.filter (fun f=>d.val⊆(P.contractedTri f).vertices)).image Subtype.val=
        T.filter (fun f=>d.val⊆(P.slot f).val.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse) := by
    ext f
    simp only [Finset.mem_image,Finset.mem_filter,T,P.contractedTri_vertices]
    aesop
  have hc:=congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ Subtype.val_injective,hd] at hc
  obtain ⟨a,b,hab,hpair⟩:=Finset.card_eq_two.mp (Finset.mem_powersetCard.mp d.property).2
  obtain ⟨f,hf⟩:=Finset.card_pos.mp
    (show 0<(S.filter (fun f=>d.val⊆(P.contractedTri f).vertices)).card by omega)
  obtain ⟨hfS,hft⟩:=Finset.mem_filter.mp hf
  rw [hpair] at hft
  have hor:=(directed_pair _ (P.contractedTri_distinct f) a b hab).mpr hft
  have hcount : (S.filter (fun f=>(a,b)∈directedEdges (P.contractedTri f) ∨
      (b,a)∈directedEdges (P.contractedTri f))).card=1 := by
    have heq : S.filter (fun f=>(a,b)∈directedEdges (P.contractedTri f) ∨
        (b,a)∈directedEdges (P.contractedTri f))=
        S.filter (fun f=>d.val⊆(P.contractedTri f).vertices) := by
      ext f
      simp only [Finset.mem_filter,hpair,directed_pair _ (P.contractedTri_distinct f) a b hab]
    rwa [heq]
  rcases hor with hor | hor
  · exact ⟨(a,b),Finset.mem_biUnion.mpr ⟨f,hfS,hor⟩,hcount⟩
  · refine ⟨(b,a),Finset.mem_biUnion.mpr ⟨f,hfS,hor⟩,?_⟩
    simpa only [Prod.swap_prod_mk,or_comm] using hcount

/-- Every field required by the shared one-root cut is now a proved
property of the contracted original face family. -/
def cutData : Candidate.CentralCut.Data P.ContractedFace where
  tri:=P.contractedTri
  distinct:=P.contractedTri_distinct
  face_injective:=P.contractedTri_injective
  directed_unique:=P.contracted_directed_unique
  free:=P.contracted_free_edges
  boundary:=P.contracted_boundary
  face_count:=by rw [Fintype.card_coe,P.remainingOriginal_card]

end
end DiskCovering.N23.Lower.Residual.B14DoubleCore.Data
