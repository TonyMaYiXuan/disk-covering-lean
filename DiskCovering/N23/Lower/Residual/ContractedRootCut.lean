module

public import DiskCovering.N23.Lower.Residual.B14ContractedDisk
meta import DiskCovering.N23.Lower.Residual.B14ContractedDisk

@[expose] public section

/-! A seven-face, seven-rim, one-root disk with at least four root faces
has a genuine root/rim face. The proof counts the seven original boundary
edges: a pure-shallow triangle contains at most two of them, while at most
three pure-shallow faces remain. No choice of a new triangulation enters.
-/
namespace DiskCovering.N23.Lower.Residual.ContractedRootCut

open Candidate.CentralCatalogue Candidate.CentralCut
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Fintype F] [DecidableEq F] (C : Candidate.CentralCut.Data F)

def rootFaces : Finset F:=Finset.univ.filter (fun f=>root∈(C.tri f).vertices)
def rimSlots (f : F) : Finset (Fin 7):=Finset.univ.filter
  (fun i=>(rim i,rim (finRotate 7 i))∈directedEdges (C.tri f))

private theorem rimSlots_bound : ∀ a b c : Fin 8,
    ((Finset.univ : Finset (Fin 7)).filter (fun i=>
      (rim i,rim (finRotate 7 i))∈directedEdges (⟨a,b,c⟩ : Triangle (Fin 8)))).card≤2 := by
  native_decide

theorem boundary_face_count (i : Fin 7) :
    ((Finset.univ : Finset F).filter (fun f=>
      (rim i,rim (finRotate 7 i))∈directedEdges (C.tri f))).card=1 := by
  have he : (rim i,rim (finRotate 7 i))∈
      boundaryEdges (Finset.univ : Finset F) (fun f=>directedEdges (C.tri f)) := by
    rw [C.boundary]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨f,_,hf⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  apply Finset.card_eq_one.mpr
  refine ⟨f,Finset.ext ?_⟩
  intro g
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro hg;exact C.directed_unique g f _ hg hf
  · rintro rfl;exact hf

theorem sum_rimSlots : (∑ f,(rimSlots C f).card)=7 := by
  calc
    _ = ∑ f : F,∑ i : Fin 7,
        if (rim i,rim (finRotate 7 i))∈directedEdges (C.tri f) then 1 else 0 := by
      simp only [rimSlots,Finset.card_filter]
    _ = ∑ i : Fin 7,∑ f : F,
        if (rim i,rim (finRotate 7 i))∈directedEdges (C.tri f) then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin 7,((Finset.univ : Finset F).filter (fun f=>
        (rim i,rim (finRotate 7 i))∈directedEdges (C.tri f))).card := by
      simp only [Finset.card_filter]
    _ = 7 := by
      simp only [boundary_face_count C,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
      rfl

private theorem root_rim_vertices : ∀ (a b c : Fin 8) (i : Fin 7),
    root∈({a,b,c} : Finset (Fin 8)) →
    (rim i,rim (finRotate 7 i))∈directedEdges (⟨a,b,c⟩ : Triangle (Fin 8)) →
      ({a,b,c} : Finset (Fin 8))=rootFace i := by native_decide

theorem exists_root_face (hroot : 4≤(rootFaces C).card) :
    ∃ i : Fin 7,∃ f : F,(C.tri f).vertices=rootFace i ∧
      (rim i,rim (finRotate 7 i))∈directedEdges (C.tri f) := by
  by_contra hn
  have hrimZero (f : F) (hf : f∈rootFaces C) : (rimSlots C f).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hd:=(Finset.mem_filter.mp hi).2
    have hv:=root_rim_vertices (C.tri f).a (C.tri f).b (C.tri f).c i
      (Finset.mem_filter.mp hf).2 hd
    exact hn ⟨i,f,hv,hd⟩
  have hsmall : ((Finset.univ : Finset F)\rootFaces C).card≤3 := by
    have hc:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (rootFaces C))
    rw [Finset.card_univ,C.face_count] at hc
    omega
  have hsum : (∑ f,(rimSlots C f).card)≤2*((Finset.univ : Finset F)\rootFaces C).card := by
    have hsplit : (∑ f∈(Finset.univ : Finset F)\rootFaces C,(rimSlots C f).card)=
        ∑ f : F,(rimSlots C f).card := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hf
      apply hrimZero
      by_contra hnot
      exact hf (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnot⟩)
    have hb:=Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset F)\rootFaces C)=>
      rimSlots_bound (C.tri f).a (C.tri f).b (C.tri f).c)
    simp only [Finset.sum_const,nsmul_eq_mul] at hb
    rw [←hsplit]
    change (∑ f ∈ Finset.univ \ rootFaces C,(rimSlots C f).card) ≤ _ at hb
    exact (Nat.mul_comm _ _) ▸ hb
  rw [sum_rimSlots C] at hsum
  omega

private theorem outgoing_one : ∀ a b c : Fin 8,a≠b → b≠c → c≠a →
    ((Finset.univ : Finset (Fin 8)).filter
      (fun v=>(root,v)∈directedEdges (⟨a,b,c⟩ : Triangle (Fin 8)))).card=
        if root∈({a,b,c} : Finset (Fin 8)) then 1 else 0 := by native_decide

private theorem outgoing_pair : ∀ (a b c v : Fin 8),
    a≠b → b≠c → c≠a → root≠v →
    ((root∈({a,b,c} : Finset (Fin 8)) ∧ v∈({a,b,c} : Finset (Fin 8))) ↔
      ((root,v)∈directedEdges (⟨a,b,c⟩ : Triangle (Fin 8)) ∨
       (v,root)∈directedEdges (⟨a,b,c⟩ : Triangle (Fin 8)))) := by native_decide

theorem outgoing_iff_neighbor (v : Fin 8) :
    (∃ f,(root,v)∈directedEdges (C.tri f)) ↔ adjacent C.faces root v := by
  constructor
  · rintro ⟨f,hf⟩
    have hd:=C.distinct f
    have hv : root≠v ∧ root∈(C.tri f).vertices ∧ v∈(C.tri f).vertices := by
      simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hf
      rcases hf with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
        simp_all [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    exact ⟨hv.1,(C.tri f).vertices,Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,hv.2⟩
  · rintro ⟨hne,t,ht,hr,hv⟩
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp ht
    rcases (outgoing_pair (C.tri f).a (C.tri f).b (C.tri f).c v
      (C.distinct f).1 (C.distinct f).2.1 (C.distinct f).2.2 hne).mp ⟨hr,hv⟩ with h | h
    · exact ⟨f,h⟩
    · by_contra hn
      have he : (v,root)∈boundaryEdges (Finset.univ : Finset F)
          (fun f=>directedEdges (C.tri f)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,h⟩,?_⟩
        intro hh
        obtain ⟨g,_,hg⟩:=Finset.mem_biUnion.mp hh
        exact hn ⟨g,hg⟩
      rw [C.boundary] at he
      have hnone : ∀ v : Fin 8,(v,root)∉Candidate.CentralCut.rimEdges := by native_decide
      exact hnone v he

theorem root_degree_eq_faces : degree C.faces root=(rootFaces C).card := by
  have hout (v : Fin 8) : ((Finset.univ : Finset F).filter
      (fun f=>(root,v)∈directedEdges (C.tri f))).card=if adjacent C.faces root v then 1 else 0 := by
    by_cases hv : adjacent C.faces root v
    · rw [ite_eq_left hv]
      obtain ⟨f,hf⟩:=(outgoing_iff_neighbor C v).mpr hv
      apply Finset.card_eq_one.mpr
      refine ⟨f,Finset.ext ?_⟩
      intro g
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · exact fun hg=>C.directed_unique g f _ hg hf
      · rintro rfl;exact hf
    · rw [ite_eq_right hv]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact hv ((outgoing_iff_neighbor C v).mp ⟨f,(Finset.mem_filter.mp hf).2⟩)
  calc
    _ = ∑ v : Fin 8,if adjacent C.faces root v then 1 else 0:=by
      simp only [degree,neighbors,Finset.card_filter]
    _ = ∑ v : Fin 8,∑ f : F,if (root,v)∈directedEdges (C.tri f) then 1 else 0 := by
      simp_rw [←hout,Finset.card_filter]
    _ = ∑ f : F,∑ v : Fin 8,if (root,v)∈directedEdges (C.tri f) then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ f : F,if root∈(C.tri f).vertices then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [←Finset.card_filter]
      exact outgoing_one (C.tri f).a (C.tri f).b (C.tri f).c
        (C.distinct f).1 (C.distinct f).2.1 (C.distinct f).2.2
    _ = _:=by simp only [rootFaces,Finset.card_filter]

theorem mem_catalogue (hroot : 4≤(rootFaces C).card) : C.faces∈Candidate.CentralCatalogue.catalogue := by
  obtain ⟨i,f,hf,he⟩:=exists_root_face C hroot
  exact C.mem_catalogue i f hf he (by rw [root_degree_eq_faces C];exact hroot)

end
end DiskCovering.N23.Lower.Residual.ContractedRootCut
